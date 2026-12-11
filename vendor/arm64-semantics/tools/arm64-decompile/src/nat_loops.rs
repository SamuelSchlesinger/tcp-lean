// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Counted `Nat`-indexed loop detection and `VDec.High.forRange` / `valForLoop` emission support.
//!
//! Recognizes counted induction-variable patterns on SSA `IrFn` natural loops and emits
//! clean `Nat`-indexed loop helpers (`VDec.High.forRange`, `VDec.High.forRangePure`,
//! `VDec.High.valForLoop`, `VDec.High.valFind`) together with bridge lemmas connecting
//! `VDec.High.whileFuel` loops to `ProofLib.VDec.High.NatLoops`.

#![allow(dead_code)]

use crate::decode::CondCode;
use crate::lift::{BasicBlock, Cond, IrFn, Op, ParamTy, PureOp, Term};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write;

/// Comparison operator used in a counted loop's continuation guard.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CountedGuardKind {
    /// Unsigned strict less-than: `iv <u bound`.
    Ult,
    /// Inequality: `iv != bound`.
    Ne,
    /// Unsigned less-than-or-equal: `iv ≤u bound`.
    Ule,
}

/// Classification of the induction variable's starting value and stride.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CountedLoopKind {
    /// Entry IV is `0#64`, `stride == 1`, and the guard is `Ult` or `Ne` against a bound `n`,
    /// so `0..n.toNat` is unconditionally non-wrapping for every `n : BitVec 64`.
    ZeroBasedUnit,
    /// General base value/pointer plus positive constant `stride > 0`, bridged via
    /// `VDec.High.AffineIvNoWrap base stride n`.
    AffinePtr { stride: u64 },
}

/// Loop-invariant upper bound expression compared against the induction variable.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum LoopBound {
    /// Header block parameter index (guaranteed unchanged along every back-edge).
    HeaderParam(usize),
    /// Constant 64-bit upper bound.
    Const(u64),
}

/// An early-exit branch inside a counted loop body (distinct from the main counted exit),
/// corresponding to `VDec.High.LoopStep.done` / `VDec.High.valFind`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct EarlyExitInfo {
    /// Block inside the loop that exits early.
    pub from_block: usize,
    /// Target block outside the loop, or `None` for direct `Ret` / `TailCall`.
    pub target_block: Option<usize>,
}

/// Metadata extracted for a detected counted `Nat`-indexed loop.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CountedLoopInfo {
    /// Loop header block ID.
    pub header: usize,
    /// Header block parameter index acting as the induction variable.
    pub iv_param_idx: usize,
    /// Positive constant increment added to the induction variable along every back-edge.
    pub stride: u64,
    /// Continuation guard operator (`Ult`, `Ne`, or `Ule`).
    pub guard: CountedGuardKind,
    /// Loop-invariant upper bound (a header parameter index or a 64-bit constant).
    pub bound: LoopBound,
    /// Whether the loop is unconditionally non-wrapping (`ZeroBasedUnit`) or general
    /// affine pointer/counter (`AffinePtr { stride }`).
    pub kind: CountedLoopKind,
    /// Constant entry value passed to `iv_param_idx` on all external entry edges, if any.
    pub entry_const: Option<u64>,
    /// Block containing the counted exit/continue `CondBr`.
    pub guard_block: usize,
    /// True if the guard `CondBr` continues the loop on the `true` branch.
    pub continue_on_true: bool,
    /// True if the guard lives in the loop body/latch (post-tested) rather than a pre-tested header.
    pub cond_in_body: bool,
    /// True if the guard compares `iv + stride` (typical of post-tested loops) rather than `iv`.
    pub guard_tests_next_iv: bool,
    /// Normal exit target block taken when the counted guard terminates the loop.
    pub normal_exit_block: usize,
    /// Header parameter indices (excluding `iv_param_idx`) passed unchanged along every back-edge.
    pub invariant_params: Vec<usize>,
    /// Header parameter indices (excluding `iv_param_idx`) updated across iterations.
    pub acc_params: Vec<usize>,
    /// Early-exit branches inside the loop body (e.g., search / `valFind` loops).
    pub early_exits: Vec<EarlyExitInfo>,
    /// True if no block in the loop performs memory writes, atomics, or calls.
    pub is_read_only: bool,
    /// True if no block in the loop performs memory accesses or calls.
    pub is_pure: bool,
}

impl CountedLoopInfo {
    /// Returns the header parameter index of the loop bound if it is a header parameter.
    pub fn bound_param_idx(&self) -> Option<usize> {
        match self.bound {
            LoopBound::HeaderParam(pi) => Some(pi),
            LoopBound::Const(_) => None,
        }
    }

    /// Returns the constant loop bound if it is a compile-time constant.
    pub fn bound_const(&self) -> Option<u64> {
        match self.bound {
            LoopBound::Const(c) => Some(c),
            LoopBound::HeaderParam(_) => None,
        }
    }

    /// Returns true if the loop body contains any early-exit branch besides the counted exit.
    pub fn has_early_exit(&self) -> bool {
        !self.early_exits.is_empty()
    }

    /// Returns true if the loop is unconditionally non-wrapping (`0..n.toNat`, stride 1).
    pub fn is_zero_based_unit(&self) -> bool {
        matches!(self.kind, CountedLoopKind::ZeroBasedUnit)
    }
}

/// Target combinator style for emitted `Nat`-indexed loop definitions.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NatLoopEmitMode {
    /// Fallible `VDec.High.forRange : Nat → (Nat → α → Option α) → α → Option α`.
    ForRange,
    /// Pure total `VDec.High.forRangePure : Nat → (Nat → α → α) → α → α`.
    ForRangePure,
    /// Value-level read-only `VDec.High.valForLoop : (n : Nat) → α → ((i : Nat) → i < n → α → α) → α`.
    ValForLoop,
    /// Early-exit search `VDec.High.valFind : (n : Nat) → ((i : Nat) → i < n → Option β) → Option β`.
    ValFind { ret_ty: String },
}

/// Configuration for emitting `Nat`-indexed loop definitions and `whileFuel` bridge lemmas.
#[derive(Debug, Clone)]
pub struct NatLoopEmitConfig<'a> {
    /// Base Lean identifier of the existing `whileFuel` loop (e.g. `"myFnHighLoop"`).
    pub loop_name: &'a str,
    /// Optional context binders (e.g. `["(ro : List ReadRegion)"]`).
    pub ctx_binders: &'a [String],
    /// Matching context argument names (e.g. `["ro"]`).
    pub ctx_args: &'a [String],
    /// Header parameter types (`ir.blocks[info.header].params`).
    pub header_params: &'a [ParamTy],
    /// True if the High-IR loop threads `rw : List RWRegion` as the trailing state tuple slot.
    pub is_state: bool,
    /// Emission mode (`ForRange`, `ForRangePure`, `ValForLoop`, or `ValFind`).
    pub mode: NatLoopEmitMode,
    /// Optional custom Lean expression for the `Nat`-indexed step body (with `i : Nat` and `acc` in scope).
    /// When `None`, the emitted step delegates to `<loop_name>Body` (or `<loop_name>Step` for post-tested loops).
    pub custom_step_body: Option<&'a str>,
}

/// Recommend an appropriate `NatLoopEmitMode` from the detected loop properties.
pub fn recommended_emit_mode(info: &CountedLoopInfo, is_state: bool) -> NatLoopEmitMode {
    if info.has_early_exit() && info.is_read_only && !is_state {
        NatLoopEmitMode::ValFind {
            ret_ty: "BitVec 64".to_string(),
        }
    } else if info.is_pure && !is_state {
        NatLoopEmitMode::ForRangePure
    } else {
        NatLoopEmitMode::ForRange
    }
}

// ============================================================================
// Symbolic value propagation within SSA natural loops
// ============================================================================

/// Lightweight symbolic value tracked per SSA slot within a natural loop.
#[derive(Debug, Clone, PartialEq, Eq)]
enum SymVal {
    /// Header parameter `param` plus wrapping 64-bit constant `offset` (`0` = exact parameter).
    HeaderParamAdd { param: usize, offset: u64 },
    /// Constant 64-bit bitvector.
    Const64(u64),
    /// Constant 32-bit bitvector.
    Const32(u32),
    /// Difference `lhs - rhs` (for `Cbz`/`Cbnz` on `Sub64`).
    Sub {
        is_64: bool,
        lhs: Box<SymVal>,
        rhs: Box<SymVal>,
    },
    /// Flags produced by `SubFlags64` / `SubFlags32`.
    SubFlags {
        is_64: bool,
        lhs: Box<SymVal>,
        rhs: Box<SymVal>,
    },
    /// Flags produced by `AddFlags64` / `AddFlags32`.
    AddFlags {
        is_64: bool,
        lhs: Box<SymVal>,
        rhs: Box<SymVal>,
    },
    /// Any non-affine / opaque SSA value.
    Unknown,
}

fn op_def_count(op: &Op) -> usize {
    match op {
        Op::Pure(_, _)
        | Op::Undef64
        | Op::Load { .. }
        | Op::LoadD { .. }
        | Op::LoadQ { .. }
        | Op::LoadAtomic { .. }
        | Op::AtomicRmw { .. }
        | Op::Cas { .. }
        | Op::Stxr { .. } => 1,
        Op::LoadPair64 { .. } | Op::LoadPairQ { .. } => 2,
        Op::LoadVecN { n, .. } => *n,
        Op::Store { .. }
        | Op::StoreD { .. }
        | Op::StoreQ { .. }
        | Op::StorePair64 { .. }
        | Op::StorePairQ { .. }
        | Op::StoreVecN { .. }
        | Op::StoreAtomic { .. } => 0,
        Op::Call { ret_count, .. } | Op::CallIndirect { ret_count, .. } => *ret_count,
    }
}

fn lookup_sym(env: &[SymVal], db: usize) -> SymVal {
    if db < env.len() {
        env[env.len() - 1 - db].clone()
    } else {
        SymVal::Unknown
    }
}

fn eval_pure_sym(op: &PureOp, args: &[usize], env: &[SymVal]) -> SymVal {
    let g = |i: usize| -> SymVal {
        args.get(i)
            .copied()
            .map(|db| lookup_sym(env, db))
            .unwrap_or(SymVal::Unknown)
    };
    match *op {
        PureOp::Const64(c) => SymVal::Const64(c),
        PureOp::Const32(c) => SymVal::Const32(c),
        PureOp::Zext32to64 => match g(0) {
            SymVal::Const32(c) => SymVal::Const64(c as u64),
            _ => SymVal::Unknown,
        },
        PureOp::Sext32to64 => match g(0) {
            SymVal::Const32(c) => SymVal::Const64((c as i32) as i64 as u64),
            _ => SymVal::Unknown,
        },
        PureOp::Add64 => match (g(0), g(1)) {
            (SymVal::HeaderParamAdd { param, offset }, SymVal::Const64(c))
            | (SymVal::Const64(c), SymVal::HeaderParamAdd { param, offset }) => {
                SymVal::HeaderParamAdd {
                    param,
                    offset: offset.wrapping_add(c),
                }
            }
            (SymVal::Const64(a), SymVal::Const64(b)) => SymVal::Const64(a.wrapping_add(b)),
            _ => SymVal::Unknown,
        },
        PureOp::Sub64 => {
            if args.len() == 2 && args[0] == args[1] {
                return SymVal::Const64(0);
            }
            match (g(0), g(1)) {
                (SymVal::HeaderParamAdd { param, offset }, SymVal::Const64(c)) => {
                    SymVal::HeaderParamAdd {
                        param,
                        offset: offset.wrapping_sub(c),
                    }
                }
                (SymVal::Const64(a), SymVal::Const64(b)) => SymVal::Const64(a.wrapping_sub(b)),
                (lhs, rhs)
                    if !matches!(lhs, SymVal::Unknown) && !matches!(rhs, SymVal::Unknown) =>
                {
                    SymVal::Sub {
                        is_64: true,
                        lhs: Box::new(lhs),
                        rhs: Box::new(rhs),
                    }
                }
                _ => SymVal::Unknown,
            }
        }
        PureOp::Xor64 => {
            if args.len() == 2 && args[0] == args[1] {
                return SymVal::Const64(0);
            }
            match (g(0), g(1)) {
                (SymVal::Const64(a), SymVal::Const64(b)) => SymVal::Const64(a ^ b),
                _ => SymVal::Unknown,
            }
        }
        PureOp::Or64 => match (g(0), g(1)) {
            (v, SymVal::Const64(0)) | (SymVal::Const64(0), v) => v,
            (SymVal::Const64(a), SymVal::Const64(b)) => SymVal::Const64(a | b),
            _ => SymVal::Unknown,
        },
        PureOp::Or32 => match (g(0), g(1)) {
            (v, SymVal::Const32(0)) | (SymVal::Const32(0), v) => v,
            (SymVal::Const32(a), SymVal::Const32(b)) => SymVal::Const32(a | b),
            _ => SymVal::Unknown,
        },
        PureOp::SubFlags64 => SymVal::SubFlags {
            is_64: true,
            lhs: Box::new(g(0)),
            rhs: Box::new(g(1)),
        },
        PureOp::SubFlags32 => SymVal::SubFlags {
            is_64: false,
            lhs: Box::new(g(0)),
            rhs: Box::new(g(1)),
        },
        PureOp::AddFlags64 => SymVal::AddFlags {
            is_64: true,
            lhs: Box::new(g(0)),
            rhs: Box::new(g(1)),
        },
        PureOp::AddFlags32 => SymVal::AddFlags {
            is_64: false,
            lhs: Box::new(g(0)),
            rhs: Box::new(g(1)),
        },
        _ => SymVal::Unknown,
    }
}

fn eval_block_sym(blk: &BasicBlock, init_params: Vec<SymVal>) -> Vec<SymVal> {
    let mut env = init_params;
    for op in &blk.ops {
        match op {
            Op::Pure(pure_op, args) => {
                let v = eval_pure_sym(pure_op, args, &env);
                env.push(v);
            }
            _ => {
                for _ in 0..op_def_count(op) {
                    env.push(SymVal::Unknown);
                }
            }
        }
    }
    env
}

fn join_sym(slot: &mut Option<SymVal>, incoming: SymVal) -> bool {
    match slot {
        None => {
            *slot = Some(incoming);
            true
        }
        Some(existing) => {
            if *existing == incoming || *existing == SymVal::Unknown {
                false
            } else {
                *existing = SymVal::Unknown;
                true
            }
        }
    }
}

fn propagate_loop_symvals(
    ir: &IrFn,
    header: usize,
    loop_blocks: &BTreeSet<usize>,
) -> BTreeMap<usize, Vec<SymVal>> {
    let mut param_lattice: BTreeMap<usize, Vec<Option<SymVal>>> = BTreeMap::new();
    for &bi in loop_blocks {
        let n = ir.blocks[bi].params.len();
        if bi == header {
            let init = (0..n)
                .map(|pi| {
                    Some(SymVal::HeaderParamAdd {
                        param: pi,
                        offset: 0,
                    })
                })
                .collect();
            param_lattice.insert(bi, init);
        } else {
            param_lattice.insert(bi, vec![None; n]);
        }
    }

    let mut block_envs: BTreeMap<usize, Vec<SymVal>> = BTreeMap::new();
    let mut worklist: VecDeque<usize> = VecDeque::new();
    let mut in_queue: BTreeSet<usize> = BTreeSet::new();
    worklist.push_back(header);
    in_queue.insert(header);

    while let Some(bi) = worklist.pop_front() {
        in_queue.remove(&bi);
        let blk = &ir.blocks[bi];
        let init_params: Vec<SymVal> = param_lattice[&bi]
            .iter()
            .map(|opt| opt.clone().unwrap_or(SymVal::Unknown))
            .collect();
        let env = eval_block_sym(blk, init_params);

        let mut push_edge = |tgt: usize, args: &[usize]| {
            if tgt == header || !loop_blocks.contains(&tgt) {
                return;
            }
            let Some(tgt_slots) = param_lattice.get_mut(&tgt) else {
                return;
            };
            if args.len() != tgt_slots.len() {
                return;
            }
            let mut changed = false;
            for (k, &db) in args.iter().enumerate() {
                let v = lookup_sym(&env, db);
                if join_sym(&mut tgt_slots[k], v) {
                    changed = true;
                }
            }
            if changed && in_queue.insert(tgt) {
                worklist.push_back(tgt);
            }
        };

        match &blk.term {
            Term::Jump { target, args } => push_edge(*target, args),
            Term::CondBr {
                t_bid,
                t_args,
                f_bid,
                f_args,
                ..
            } => {
                push_edge(*t_bid, t_args);
                push_edge(*f_bid, f_args);
            }
            Term::Switch { cases, .. } => {
                for (_, tgt, args) in cases {
                    push_edge(*tgt, args);
                }
            }
            Term::Ret(_)
            | Term::TailCall { .. }
            | Term::CallNoRet { .. }
            | Term::TailCallIndirect { .. }
            | Term::Unreachable => {}
        }

        block_envs.insert(bi, env);
    }

    block_envs
}

fn invert_cc(cc: CondCode) -> Option<CondCode> {
    match cc {
        CondCode::EQ => Some(CondCode::NE),
        CondCode::NE => Some(CondCode::EQ),
        CondCode::CC => Some(CondCode::CS),
        CondCode::CS => Some(CondCode::CC),
        CondCode::LS => Some(CondCode::HI),
        CondCode::HI => Some(CondCode::LS),
        CondCode::LT => Some(CondCode::GE),
        CondCode::GE => Some(CondCode::LT),
        CondCode::LE => Some(CondCode::GT),
        CondCode::GT => Some(CondCode::LE),
        CondCode::MI => Some(CondCode::PL),
        CondCode::PL => Some(CondCode::MI),
        CondCode::VS => Some(CondCode::VC),
        CondCode::VC => Some(CondCode::VS),
        CondCode::AL | CondCode::NV => None,
    }
}

/// Normalized binary comparison `(lhs, rhs, cont_cc)` representing the loop continuation guard,
/// with `cont_cc` interpreted as `SubFlags64(lhs, rhs)` semantics.
struct NormalizedCmp {
    lhs: SymVal,
    rhs: SymVal,
    cont_cc: CondCode,
}

fn normalize_guard_cond(
    cond: &Cond,
    continue_on_true: bool,
    env: &[SymVal],
) -> Option<NormalizedCmp> {
    match *cond {
        Cond::Flags(cc, db) => {
            let cont_cc = if continue_on_true {
                cc
            } else {
                invert_cc(cc)?
            };
            match lookup_sym(env, db) {
                SymVal::SubFlags {
                    is_64: true,
                    lhs,
                    rhs,
                } => Some(NormalizedCmp {
                    lhs: *lhs,
                    rhs: *rhs,
                    cont_cc,
                }),
                SymVal::AddFlags {
                    is_64: true,
                    lhs,
                    rhs,
                } if cont_cc == CondCode::NE => match (*lhs, *rhs) {
                    (v, SymVal::Const64(k)) | (SymVal::Const64(k), v) => Some(NormalizedCmp {
                        lhs: v,
                        rhs: SymVal::Const64(k.wrapping_neg()),
                        cont_cc: CondCode::NE,
                    }),
                    _ => None,
                },
                _ => None,
            }
        }
        Cond::NeZero64(db) | Cond::EqZero64(db) => {
            let is_ne = matches!(cond, Cond::NeZero64(_)) == continue_on_true;
            if !is_ne {
                return None;
            }
            match lookup_sym(env, db) {
                SymVal::Sub {
                    is_64: true,
                    lhs,
                    rhs,
                } => Some(NormalizedCmp {
                    lhs: *lhs,
                    rhs: *rhs,
                    cont_cc: CondCode::NE,
                }),
                _ => None,
            }
        }
        Cond::EqZero32(_) | Cond::NeZero32(_) | Cond::BitZero64(_, _) | Cond::BitOne64(_, _) => {
            None
        }
    }
}

fn match_iv_sym(v: &SymVal, iv_param_idx: usize, stride: u64) -> Option<bool> {
    match *v {
        SymVal::HeaderParamAdd { param, offset } if param == iv_param_idx => {
            if offset == 0 {
                Some(false)
            } else if offset == stride {
                Some(true)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn match_bound_sym(
    v: &SymVal,
    iv_param_idx: usize,
    invariants: &BTreeSet<usize>,
    header_params: &[ParamTy],
) -> Option<LoopBound> {
    match *v {
        SymVal::HeaderParamAdd { param, offset: 0 }
            if param != iv_param_idx
                && invariants.contains(&param)
                && header_params.get(param) == Some(&ParamTy::I64) =>
        {
            Some(LoopBound::HeaderParam(param))
        }
        SymVal::Const64(c) => Some(LoopBound::Const(c)),
        _ => None,
    }
}

fn match_guard_for_iv(
    cmp: &NormalizedCmp,
    iv_param_idx: usize,
    stride: u64,
    invariants: &BTreeSet<usize>,
    header_params: &[ParamTy],
) -> Option<(CountedGuardKind, LoopBound, bool)> {
    // Direct order: (lhs = IV, rhs = Bound)
    if let (Some(tests_next), Some(bound)) = (
        match_iv_sym(&cmp.lhs, iv_param_idx, stride),
        match_bound_sym(&cmp.rhs, iv_param_idx, invariants, header_params),
    ) {
        let guard = match cmp.cont_cc {
            CondCode::CC => Some(CountedGuardKind::Ult),
            CondCode::NE => Some(CountedGuardKind::Ne),
            CondCode::LS => Some(CountedGuardKind::Ule),
            _ => None,
        };
        if let Some(g) = guard {
            return Some((g, bound, tests_next));
        }
    }
    // Swapped order: (lhs = Bound, rhs = IV)
    if let (Some(bound), Some(tests_next)) = (
        match_bound_sym(&cmp.lhs, iv_param_idx, invariants, header_params),
        match_iv_sym(&cmp.rhs, iv_param_idx, stride),
    ) {
        let guard = match cmp.cont_cc {
            CondCode::HI => Some(CountedGuardKind::Ult),
            CondCode::NE => Some(CountedGuardKind::Ne),
            CondCode::CS => Some(CountedGuardKind::Ule),
            _ => None,
        };
        if let Some(g) = guard {
            return Some((g, bound, tests_next));
        }
    }
    None
}

/// Evaluate all external entry edges into `header` to see if `iv_param_idx` always enters with a constant.
fn detect_iv_entry_const(
    ir: &IrFn,
    header: usize,
    loop_blocks: &BTreeSet<usize>,
    iv_param_idx: usize,
) -> Option<u64> {
    if header == ir.entry {
        return None;
    }
    let mut found_entry = false;
    let mut common_const: Option<u64> = None;

    for pred_bi in 0..ir.blocks.len() {
        if loop_blocks.contains(&pred_bi) {
            continue;
        }
        let pblk = &ir.blocks[pred_bi];
        let mut entry_dbs = Vec::new();
        match &pblk.term {
            Term::Jump { target, args } if *target == header => {
                if let Some(&db) = args.get(iv_param_idx) {
                    entry_dbs.push(db);
                } else {
                    return None;
                }
            }
            Term::CondBr {
                t_bid,
                t_args,
                f_bid,
                f_args,
                ..
            } => {
                if *t_bid == header {
                    if let Some(&db) = t_args.get(iv_param_idx) {
                        entry_dbs.push(db);
                    } else {
                        return None;
                    }
                }
                if *f_bid == header {
                    if let Some(&db) = f_args.get(iv_param_idx) {
                        entry_dbs.push(db);
                    } else {
                        return None;
                    }
                }
            }
            Term::Switch { cases, .. } => {
                for (_, tgt, args) in cases {
                    if *tgt == header {
                        if let Some(&db) = args.get(iv_param_idx) {
                            entry_dbs.push(db);
                        } else {
                            return None;
                        }
                    }
                }
            }
            _ => {}
        }
        if entry_dbs.is_empty() {
            continue;
        }
        let init_params = vec![SymVal::Unknown; pblk.params.len()];
        let env = eval_block_sym(pblk, init_params);
        for db in entry_dbs {
            found_entry = true;
            let SymVal::Const64(c) = lookup_sym(&env, db) else {
                return None;
            };
            match common_const {
                None => common_const = Some(c),
                Some(prev) if prev == c => {}
                Some(_) => return None,
            }
        }
    }

    if found_entry { common_const } else { None }
}

fn block_effects(blk: &BasicBlock) -> (bool, bool) {
    let mut has_load = false;
    let mut has_write_or_call = false;
    for op in &blk.ops {
        match op {
            Op::Pure(_, _) | Op::Undef64 => {}
            Op::Load { .. }
            | Op::LoadD { .. }
            | Op::LoadQ { .. }
            | Op::LoadPair64 { .. }
            | Op::LoadPairQ { .. }
            | Op::LoadVecN { .. }
            | Op::LoadAtomic { .. } => {
                has_load = true;
            }
            Op::Store { .. }
            | Op::StoreD { .. }
            | Op::StoreQ { .. }
            | Op::StorePair64 { .. }
            | Op::StorePairQ { .. }
            | Op::StoreVecN { .. }
            | Op::StoreAtomic { .. }
            | Op::AtomicRmw { .. }
            | Op::Cas { .. }
            | Op::Stxr { .. }
            | Op::Call { .. }
            | Op::CallIndirect { .. } => {
                has_write_or_call = true;
            }
        }
    }
    (has_load, has_write_or_call)
}

fn collect_early_exits(
    ir: &IrFn,
    loop_blocks: &BTreeSet<usize>,
    guard_block: usize,
    normal_exit_block: usize,
) -> Vec<EarlyExitInfo> {
    let mut exits: BTreeSet<EarlyExitInfo> = BTreeSet::new();
    for &bi in loop_blocks {
        match &ir.blocks[bi].term {
            Term::Jump { target, .. } => {
                if !loop_blocks.contains(target) {
                    exits.insert(EarlyExitInfo {
                        from_block: bi,
                        target_block: Some(*target),
                    });
                }
            }
            Term::CondBr { t_bid, f_bid, .. } => {
                for &tgt in &[*t_bid, *f_bid] {
                    if !loop_blocks.contains(&tgt)
                        && !(bi == guard_block && tgt == normal_exit_block)
                    {
                        exits.insert(EarlyExitInfo {
                            from_block: bi,
                            target_block: Some(tgt),
                        });
                    }
                }
            }
            Term::Switch { cases, .. } => {
                for &(_, tgt, _) in cases {
                    if !loop_blocks.contains(&tgt) {
                        exits.insert(EarlyExitInfo {
                            from_block: bi,
                            target_block: Some(tgt),
                        });
                    }
                }
            }
            Term::Ret(_)
            | Term::TailCall { .. }
            | Term::CallNoRet { .. }
            | Term::TailCallIndirect { .. } => {
                exits.insert(EarlyExitInfo {
                    from_block: bi,
                    target_block: None,
                });
            }
            Term::Unreachable => {}
        }
    }
    exits.into_iter().collect()
}

/// Detect whether a natural loop `(header, body_blocks)` in `ir` is a counted `Nat`-indexed loop.
///
/// - `header`: block ID of the loop header.
/// - `body_blocks`: slice of block IDs belonging to the natural loop (may or may not include `header`).
/// - `cond_in_body`: `false` for pre-tested loops whose continuation guard is in `header`
///   (e.g. `HeaderBody`), `true` for post-tested loops whose guard is in a body/latch block
///   (e.g. `SelfLoop` or do-while `MultiBlock`).
pub fn detect_counted_loop(
    ir: &IrFn,
    header: usize,
    body_blocks: &[usize],
    cond_in_body: bool,
) -> Option<CountedLoopInfo> {
    if header >= ir.blocks.len() {
        return None;
    }
    let mut loop_blocks: BTreeSet<usize> = BTreeSet::new();
    loop_blocks.insert(header);
    for &bi in body_blocks {
        if bi >= ir.blocks.len() {
            return None;
        }
        loop_blocks.insert(bi);
    }

    let hblk = &ir.blocks[header];
    let n_params = hblk.params.len();
    if n_params == 0 {
        return None;
    }

    // Collect all back-edges targeting `header` from within `loop_blocks`.
    let mut back_edges: Vec<(usize, &[usize])> = Vec::new();
    for &bi in &loop_blocks {
        match &ir.blocks[bi].term {
            Term::Jump { target, args } if *target == header => {
                back_edges.push((bi, args.as_slice()));
            }
            Term::CondBr {
                t_bid,
                t_args,
                f_bid,
                f_args,
                ..
            } => {
                if *t_bid == header {
                    back_edges.push((bi, t_args.as_slice()));
                }
                if *f_bid == header {
                    back_edges.push((bi, f_args.as_slice()));
                }
            }
            Term::Switch { cases, .. } => {
                for (_, tgt, args) in cases {
                    if *tgt == header {
                        back_edges.push((bi, args.as_slice()));
                    }
                }
            }
            _ => {}
        }
    }
    if back_edges.is_empty() {
        return None;
    }
    if back_edges.iter().any(|(_, args)| args.len() != n_params) {
        return None;
    }

    // Propagate symbolic expressions from `header` through the internal loop DAG.
    let block_envs = propagate_loop_symvals(ir, header, &loop_blocks);

    // Partition header parameters into loop-invariant parameters and positive-stride IV candidates.
    let mut all_invariants: BTreeSet<usize> = BTreeSet::new();
    let mut iv_candidates: Vec<(usize, u64)> = Vec::new();

    for pi in 0..n_params {
        let mut common_offset: Option<u64> = None;
        let mut consistent = true;
        for &(latch_bi, back_args) in &back_edges {
            let Some(env) = block_envs.get(&latch_bi) else {
                consistent = false;
                break;
            };
            match lookup_sym(env, back_args[pi]) {
                SymVal::HeaderParamAdd { param, offset } if param == pi => match common_offset {
                    None => common_offset = Some(offset),
                    Some(prev) if prev == offset => {}
                    Some(_) => {
                        consistent = false;
                        break;
                    }
                },
                _ => {
                    consistent = false;
                    break;
                }
            }
        }
        if !consistent {
            continue;
        }
        if let Some(off) = common_offset {
            if off == 0 {
                all_invariants.insert(pi);
            } else if hblk.params[pi] == ParamTy::I64 && (off as i64) > 0 {
                iv_candidates.push((pi, off));
            }
        }
    }

    if iv_candidates.is_empty() {
        return None;
    }

    // Identify candidate guard blocks according to `cond_in_body`.
    let latch_set: BTreeSet<usize> = back_edges.iter().map(|&(bi, _)| bi).collect();
    let mut guard_blocks: Vec<usize> = Vec::new();
    if !cond_in_body {
        guard_blocks.push(header);
    } else {
        // Prioritize latch blocks that directly branch back to `header` (covers `SelfLoop`
        // and post-tested `MultiBlock`), then any other block in `loop_blocks`.
        for &bi in &latch_set {
            guard_blocks.push(bi);
        }
        for &bi in &loop_blocks {
            if !latch_set.contains(&bi) {
                guard_blocks.push(bi);
            }
        }
    }

    // Match the guard condition against candidate IVs; prefer ZeroBasedUnit, then lower iv_param_idx.
    let mut best_match: Option<CountedLoopInfo> = None;

    let mut any_load = false;
    let mut any_write_or_call = false;
    for &bi in &loop_blocks {
        let (ld, wr) = block_effects(&ir.blocks[bi]);
        any_load |= ld;
        any_write_or_call |= wr;
    }
    let is_read_only = !any_write_or_call;
    let is_pure = !any_write_or_call && !any_load;

    for g_bi in guard_blocks {
        let gblk = &ir.blocks[g_bi];
        let Term::CondBr {
            cond, t_bid, f_bid, ..
        } = &gblk.term
        else {
            continue;
        };
        let t_in = loop_blocks.contains(t_bid);
        let f_in = loop_blocks.contains(f_bid);
        let (continue_on_true, normal_exit_block) = match (t_in, f_in) {
            (true, false) => (true, *f_bid),
            (false, true) => (false, *t_bid),
            _ => continue,
        };
        let Some(env) = block_envs.get(&g_bi) else {
            continue;
        };
        let Some(cmp) = normalize_guard_cond(cond, continue_on_true, env) else {
            continue;
        };

        for &(iv_param_idx, stride) in &iv_candidates {
            let Some((guard, bound, guard_tests_next_iv)) =
                match_guard_for_iv(&cmp, iv_param_idx, stride, &all_invariants, &hblk.params)
            else {
                continue;
            };
            // Post-tested `whileFuel_post_eq_forRange_{nat,affine}` bridges assume the
            // continuation guard tests the post-increment IV (`iv + stride`) with `<`
            // or `!=` so the loop executes `n` iterations (`0..n`) when `0 < n`. Reject
            // pre-increment guards (`!guard_tests_next_iv`, which run `n + 1` iterations)
            // and inclusive `Ule` guards (whose `hend` uses `s_bp + stride = end` with `≤`).
            if cond_in_body && (!guard_tests_next_iv || matches!(guard, CountedGuardKind::Ule)) {
                continue;
            }
            let entry_const = detect_iv_entry_const(ir, header, &loop_blocks, iv_param_idx);
            let kind = if entry_const == Some(0)
                && stride == 1
                && matches!(guard, CountedGuardKind::Ult | CountedGuardKind::Ne)
            {
                CountedLoopKind::ZeroBasedUnit
            } else {
                CountedLoopKind::AffinePtr { stride }
            };

            let invariant_params: Vec<usize> = all_invariants.iter().copied().collect();
            let acc_params: Vec<usize> = (0..n_params)
                .filter(|&p| p != iv_param_idx && !all_invariants.contains(&p))
                .collect();
            let early_exits = collect_early_exits(ir, &loop_blocks, g_bi, normal_exit_block);

            let candidate = CountedLoopInfo {
                header,
                iv_param_idx,
                stride,
                guard,
                bound,
                kind,
                entry_const,
                guard_block: g_bi,
                continue_on_true,
                cond_in_body,
                guard_tests_next_iv,
                normal_exit_block,
                invariant_params,
                acc_params,
                early_exits,
                is_read_only,
                is_pure,
            };

            let replace = match &best_match {
                None => true,
                Some(prev) => {
                    (!prev.is_zero_based_unit() && candidate.is_zero_based_unit())
                        || (prev.is_zero_based_unit() == candidate.is_zero_based_unit()
                            && candidate.iv_param_idx < prev.iv_param_idx)
                }
            };
            if replace {
                best_match = Some(candidate);
            }
        }
    }

    best_match
}

// ============================================================================
// Lean 4 Emission Helpers (`VDec.High.forRange` / `forRangePure` / `valForLoop` / `valFind`)
// ============================================================================

fn lean_param_ty(ty: ParamTy) -> &'static str {
    match ty {
        ParamTy::I32 => "BitVec 32",
        ParamTy::I64 => "BitVec 64",
        ParamTy::V128 => "BitVec 128",
        ParamTy::Flags => "Arm64.PState",
    }
}

fn fmt_tuple_type(tys: &[&str]) -> String {
    if tys.is_empty() {
        "Unit".to_string()
    } else if tys.len() == 1 {
        tys[0].to_string()
    } else {
        tys.join(" × ")
    }
}

fn fmt_tuple_expr(elems: &[String]) -> String {
    if elems.is_empty() {
        "()".to_string()
    } else if elems.len() == 1 {
        elems[0].clone()
    } else {
        format!("({})", elems.join(", "))
    }
}

fn fmt_app(func: &str, args: &[String]) -> String {
    if args.is_empty() {
        func.to_string()
    } else {
        format!("{} {}", func, args.join(" "))
    }
}

fn state_tuple_ty(header_params: &[ParamTy], is_state: bool) -> String {
    let mut tys: Vec<&str> = header_params.iter().map(|&t| lean_param_ty(t)).collect();
    if is_state {
        tys.push("List RWRegion");
    }
    fmt_tuple_type(&tys)
}

fn acc_tuple_ty(info: &CountedLoopInfo, header_params: &[ParamTy], is_state: bool) -> String {
    let mut tys: Vec<&str> = info
        .acc_params
        .iter()
        .map(|&pi| lean_param_ty(header_params[pi]))
        .collect();
    if is_state {
        tys.push("List RWRegion");
    }
    fmt_tuple_type(&tys)
}

fn acc_slot_names(info: &CountedLoopInfo, is_state: bool) -> Vec<String> {
    let mut names: Vec<String> = info.acc_params.iter().map(|&pi| format!("s{}", pi)).collect();
    if is_state {
        names.push("rw".to_string());
    }
    names
}

fn iv_expr_at(kind: CountedLoopKind, i_var: &str) -> String {
    match kind {
        CountedLoopKind::ZeroBasedUnit => format!("BitVec.ofNat 64 {}", i_var),
        CountedLoopKind::AffinePtr { stride: 1 } => format!("base + BitVec.ofNat 64 {}", i_var),
        CountedLoopKind::AffinePtr { stride } => {
            format!("base + BitVec.ofNat 64 ({} * {})", stride, i_var)
        }
    }
}

fn fixed_binders_and_args(
    info: &CountedLoopInfo,
    header_params: &[ParamTy],
) -> (Vec<String>, Vec<String>) {
    let mut binders = Vec::new();
    let mut args = Vec::new();
    if matches!(info.kind, CountedLoopKind::AffinePtr { .. }) {
        binders.push("(base : BitVec 64)".to_string());
        args.push("base".to_string());
    }
    for &pi in &info.invariant_params {
        let name = format!("s{}", pi);
        binders.push(format!("({} : {})", name, lean_param_ty(header_params[pi])));
        args.push(name);
    }
    (binders, args)
}

fn join_binders_space(binders: &[String]) -> String {
    if binders.is_empty() {
        String::new()
    } else {
        format!("{} ", binders.join(" "))
    }
}

/// Emit `Nat`-indexed loop helper definitions matching `ProofLib.VDec.High.NatLoops`:
/// - `<loop_name>PackState`: packs `(i : Nat)` and reduced accumulator state into the machine loop tuple
/// - `<loop_name>UnpackAcc`: extracts the reduced accumulator state from the machine loop tuple
/// - `<loop_name>ForStep`: `Nat`-indexed single-iteration step
/// - `<loop_name>For` (or `<loop_name>ValFind` in `ValFind` mode): structured `Nat`-indexed loop
///   using `VDec.High.forRange`, `VDec.High.forRangePure`, `VDec.High.valForLoop`, or `VDec.High.valFind`.
pub fn emit_nat_loop_defs(info: &CountedLoopInfo, cfg: &NatLoopEmitConfig<'_>) -> String {
    let mut s = String::new();
    let state_ty = state_tuple_ty(cfg.header_params, cfg.is_state);
    let acc_ty = acc_tuple_ty(info, cfg.header_params, cfg.is_state);
    let acc_names = acc_slot_names(info, cfg.is_state);
    let (fixed_binders, fixed_args) = fixed_binders_and_args(info, cfg.header_params);

    let mut full_binders: Vec<String> = cfg.ctx_binders.to_vec();
    full_binders.extend(fixed_binders.iter().cloned());
    let mut full_args: Vec<String> = cfg.ctx_args.to_vec();
    full_args.extend(fixed_args.iter().cloned());

    let fixed_bind_str = join_binders_space(&fixed_binders);
    let full_bind_str = join_binders_space(&full_binders);

    // 1. PackState
    let pack_name = format!("{}PackState", cfg.loop_name);
    let mut packed_slots: Vec<String> = Vec::with_capacity(cfg.header_params.len() + 1);
    for pi in 0..cfg.header_params.len() {
        if pi == info.iv_param_idx {
            packed_slots.push(iv_expr_at(info.kind, "i"));
        } else {
            packed_slots.push(format!("s{}", pi));
        }
    }
    if cfg.is_state {
        packed_slots.push("rw".to_string());
    }
    let packed_tuple = fmt_tuple_expr(&packed_slots);

    writeln!(
        s,
        "/-- Pack a `Nat` iteration index and accumulator state into the loop tuple for `{}`. -/",
        cfg.loop_name
    )
    .unwrap();
    if acc_names.is_empty() {
        writeln!(
            s,
            "@[expose] def {} {}(i : Nat) (_ : Unit) : {} :=",
            pack_name, fixed_bind_str, state_ty
        )
        .unwrap();
        writeln!(s, "  {}\n", packed_tuple).unwrap();
    } else if acc_names.len() == 1 {
        writeln!(
            s,
            "@[expose] def {} {}(i : Nat) ({} : {}) : {} :=",
            pack_name, fixed_bind_str, acc_names[0], acc_ty, state_ty
        )
        .unwrap();
        writeln!(s, "  {}\n", packed_tuple).unwrap();
    } else {
        writeln!(
            s,
            "@[expose] def {} {}(i : Nat) : {} → {}",
            pack_name, fixed_bind_str, acc_ty, state_ty
        )
        .unwrap();
        writeln!(s, "  | {} => {}\n", fmt_tuple_expr(&acc_names), packed_tuple).unwrap();
    }

    // 2. UnpackAcc
    let unpack_name = format!("{}UnpackAcc", cfg.loop_name);
    let mut full_pat: Vec<String> = Vec::with_capacity(cfg.header_params.len() + 1);
    for pi in 0..cfg.header_params.len() {
        if info.acc_params.contains(&pi) {
            full_pat.push(format!("s{}", pi));
        } else {
            full_pat.push("_".to_string());
        }
    }
    if cfg.is_state {
        full_pat.push("rw".to_string());
    }
    writeln!(
        s,
        "/-- Extract the accumulator state from the loop tuple for `{}`. -/",
        cfg.loop_name
    )
    .unwrap();
    writeln!(s, "@[expose] def {} : {} → {}", unpack_name, state_ty, acc_ty).unwrap();
    writeln!(
        s,
        "  | {} => {}\n",
        fmt_tuple_expr(&full_pat),
        fmt_tuple_expr(&acc_names)
    )
    .unwrap();

    // 3. Step & Loop combinator
    let pack_app = fmt_app(&pack_name, &fixed_args);
    let step_name = format!("{}ForStep", cfg.loop_name);
    let for_name = format!("{}For", cfg.loop_name);

    match &cfg.mode {
        NatLoopEmitMode::ForRange => {
            writeln!(
                s,
                "/-- `Nat`-indexed iteration step for counted loop `{}`. -/",
                cfg.loop_name
            )
            .unwrap();
            writeln!(
                s,
                "@[expose] def {} {}(i : Nat) (acc : {}) : Option ({}) :=",
                step_name, full_bind_str, acc_ty, acc_ty
            )
            .unwrap();
            if let Some(custom) = cfg.custom_step_body {
                writeln!(s, "  {}\n", custom).unwrap();
            } else if info.cond_in_body {
                let raw_step = fmt_app(&format!("{}Step", cfg.loop_name), cfg.ctx_args);
                writeln!(
                    s,
                    "  ({} (true, {} i acc)).map (fun st => {} st.2)\n",
                    raw_step, pack_app, unpack_name
                )
                .unwrap();
            } else {
                let raw_body = fmt_app(&format!("{}Body", cfg.loop_name), cfg.ctx_args);
                writeln!(
                    s,
                    "  ({} ({} i acc)).map {}\n",
                    raw_body, pack_app, unpack_name
                )
                .unwrap();
            }

            let step_app = fmt_app(&step_name, &full_args);
            writeln!(
                s,
                "/-- `Nat`-indexed counted loop for `{}` via `VDec.High.forRange`. -/",
                cfg.loop_name
            )
            .unwrap();
            writeln!(
                s,
                "@[expose] def {} {}(n : Nat) (init : {}) : Option ({}) :=",
                for_name, full_bind_str, acc_ty, acc_ty
            )
            .unwrap();
            writeln!(s, "  VDec.High.forRange n ({}) init\n", step_app).unwrap();
        }
        NatLoopEmitMode::ForRangePure => {
            writeln!(
                s,
                "/-- Pure `Nat`-indexed iteration step for counted loop `{}`. -/",
                cfg.loop_name
            )
            .unwrap();
            writeln!(
                s,
                "@[expose] def {} {}(i : Nat) (acc : {}) : {} :=",
                step_name, full_bind_str, acc_ty, acc_ty
            )
            .unwrap();
            let body_expr = cfg.custom_step_body.unwrap_or("acc");
            writeln!(s, "  {}\n", body_expr).unwrap();

            let step_app = fmt_app(&step_name, &full_args);
            writeln!(
                s,
                "/-- Pure `Nat`-indexed counted loop for `{}` via `VDec.High.forRangePure`. -/",
                cfg.loop_name
            )
            .unwrap();
            writeln!(
                s,
                "@[expose] def {} {}(n : Nat) (init : {}) : {} :=",
                for_name, full_bind_str, acc_ty, acc_ty
            )
            .unwrap();
            writeln!(s, "  VDec.High.forRangePure n ({}) init\n", step_app).unwrap();
        }
        NatLoopEmitMode::ValForLoop => {
            writeln!(
                s,
                "/-- Pure value-level `Nat`-indexed step for counted loop `{}`. -/",
                cfg.loop_name
            )
            .unwrap();
            writeln!(
                s,
                "@[expose] def {} {}(i : Nat) (acc : {}) : {} :=",
                step_name, full_bind_str, acc_ty, acc_ty
            )
            .unwrap();
            let body_expr = cfg.custom_step_body.unwrap_or("acc");
            writeln!(s, "  {}\n", body_expr).unwrap();

            let step_app = fmt_app(&step_name, &full_args);
            writeln!(
                s,
                "/-- Pure value-level counted loop for `{}` via `VDec.High.valForLoop`. -/",
                cfg.loop_name
            )
            .unwrap();
            writeln!(
                s,
                "@[expose] def {} {}(n : Nat) (init : {}) : {} :=",
                for_name, full_bind_str, acc_ty, acc_ty
            )
            .unwrap();
            writeln!(
                s,
                "  VDec.High.valForLoop n init (fun i _ acc => {} i acc)\n",
                step_app
            )
            .unwrap();
        }
        NatLoopEmitMode::ValFind { ret_ty } => {
            let check_name = format!("{}FindCheck", cfg.loop_name);
            let find_name = format!("{}ValFind", cfg.loop_name);
            writeln!(
                s,
                "/-- Per-index early-exit predicate for counted search loop `{}`. -/",
                cfg.loop_name
            )
            .unwrap();
            writeln!(
                s,
                "@[expose] def {} {}(i : Nat) : Option ({}) :=",
                check_name, full_bind_str, ret_ty
            )
            .unwrap();
            let check_expr = cfg.custom_step_body.unwrap_or("none");
            writeln!(s, "  {}\n", check_expr).unwrap();

            let check_app = fmt_app(&check_name, &full_args);
            writeln!(
                s,
                "/-- First-match counted search for `{}` via `VDec.High.valFind`. -/",
                cfg.loop_name
            )
            .unwrap();
            writeln!(
                s,
                "@[expose] def {} {}(n : Nat) : Option ({}) :=",
                find_name, full_bind_str, ret_ty
            )
            .unwrap();
            writeln!(
                s,
                "  VDec.High.valFind n (fun i _ => {} i)\n",
                check_app
            )
            .unwrap();
        }
    }

    s
}

/// Emit the bridge theorem connecting `<loop_name>` (`VDec.High.whileFuel`) to `<loop_name>For`
/// (`VDec.High.forRange` / `VDec.High.forRangePure`), using `VDec.High.whileFuel_eq_forRange_nat`
/// for `ZeroBasedUnit` loops and `VDec.High.whileFuel_eq_forRange_affine` with
/// `VDec.High.AffineIvNoWrap` for `AffinePtr` loops.
pub fn emit_for_range_bridge(info: &CountedLoopInfo, cfg: &NatLoopEmitConfig<'_>) -> String {
    let mut s = String::new();
    let acc_ty = acc_tuple_ty(info, cfg.header_params, cfg.is_state);
    let (fixed_binders, fixed_args) = fixed_binders_and_args(info, cfg.header_params);

    let mut full_binders: Vec<String> = cfg.ctx_binders.to_vec();
    full_binders.extend(fixed_binders.iter().cloned());
    let mut full_args: Vec<String> = cfg.ctx_args.to_vec();
    full_args.extend(fixed_args.iter().cloned());

    let full_bind_str = join_binders_space(&full_binders);
    let pack_name = format!("{}PackState", cfg.loop_name);
    let unpack_name = format!("{}UnpackAcc", cfg.loop_name);
    let step_name = format!("{}ForStep", cfg.loop_name);
    let for_name = format!("{}For", cfg.loop_name);
    let cond_name = format!("{}Cond", cfg.loop_name);
    let body_name = format!("{}Body", cfg.loop_name);

    let loop_app = fmt_app(cfg.loop_name, cfg.ctx_args);
    let pack_app = fmt_app(&pack_name, &fixed_args);
    let step_app = fmt_app(&step_name, &full_args);
    let for_app = fmt_app(&for_name, &full_args);
    let bridge_name = format!("{}_eq_forRange", cfg.loop_name);

    if let NatLoopEmitMode::ValFind { ret_ty } = &cfg.mode {
        let find_name = format!("{}ValFind", cfg.loop_name);
        let check_name = format!("{}FindCheck", cfg.loop_name);
        let find_app = fmt_app(&find_name, &full_args);
        let (n_binder, n_nat_expr, extra_hyps) = match info.kind {
            CountedLoopKind::ZeroBasedUnit => {
                let n_expr = match info.bound {
                    LoopBound::HeaderParam(bp) => format!("s{}.toNat", bp),
                    LoopBound::Const(c) => format!("{}", c),
                };
                (String::new(), n_expr, String::new())
            }
            CountedLoopKind::AffinePtr { stride } => (
                "(n : Nat) ".to_string(),
                "n".to_string(),
                format!("(hwrap : VDec.High.AffineIvNoWrap base {} n) ", stride),
            ),
        };
        writeln!(
            s,
            "/-- Bridge early-exit counted search loop `{}` to `{}` (`VDec.High.valFind`). -/",
            cfg.loop_name, find_name
        )
        .unwrap();
        writeln!(
            s,
            "theorem {}_eq_valFind {}{}(init : {}) {}{{fuel : Nat}} (hfuel : {} + 1 ≤ fuel)",
            cfg.loop_name, full_bind_str, n_binder, acc_ty, extra_hyps, n_nat_expr
        )
        .unwrap();
        writeln!(
            s,
            "    (hfound : ∀ r : {}, {} {} = some r → {} fuel ({} 0 init) = some r) :",
            ret_ty, find_app, n_nat_expr, loop_app, pack_app
        )
        .unwrap();
        writeln!(
            s,
            "    ∀ r : {}, {} {} = some r → {} fuel ({} 0 init) = some r := by",
            ret_ty, find_app, n_nat_expr, loop_app, pack_app
        )
        .unwrap();
        writeln!(
            s,
            "  -- Follows directly from `{}` / `VDec.High.valFind` first-match characterization.",
            check_name
        )
        .unwrap();
        writeln!(s, "  exact hfound\n").unwrap();
        return s;
    }

    let is_pure_mode = matches!(
        cfg.mode,
        NatLoopEmitMode::ForRangePure | NatLoopEmitMode::ValForLoop
    );
    let is_val_for_mode = matches!(cfg.mode, NatLoopEmitMode::ValForLoop);

    if info.cond_in_body
        && (!info.guard_tests_next_iv || matches!(info.guard, CountedGuardKind::Ule))
    {
        return String::new();
    }

    match info.kind {
        CountedLoopKind::ZeroBasedUnit => {
            let (n_nat_expr, hn_expr) = match info.bound {
                LoopBound::HeaderParam(bp) => (format!("s{}.toNat", bp), format!("s{}.isLt", bp)),
                LoopBound::Const(c) => (format!("{}", c), "(by decide)".to_string()),
            };

            let pos_hyp = if info.cond_in_body {
                format!("(hpos : 0 < {}) ", n_nat_expr)
            } else {
                String::new()
            };

            let rhs = if is_pure_mode {
                format!(
                    "some ({} {} ({} {} init))",
                    pack_app, n_nat_expr, for_app, n_nat_expr
                )
            } else {
                format!(
                    "({} {} init).map ({} {})",
                    for_app, n_nat_expr, pack_app, n_nat_expr
                )
            };

            writeln!(
                s,
                "/-- Bridge `{}` (`whileFuel`) to `Nat`-indexed `{}` (`forRange`, unconditionally non-wrapping). -/",
                cfg.loop_name, for_name
            )
            .unwrap();
            writeln!(
                s,
                "theorem {} {}(init : {}) {}{{fuel : Nat}} (hfuel : {} + 1 ≤ fuel) :",
                bridge_name, full_bind_str, acc_ty, pos_hyp, n_nat_expr
            )
            .unwrap();
            writeln!(
                s,
                "    {} fuel ({} 0 init) =",
                loop_app, pack_app
            )
            .unwrap();
            writeln!(s, "      {} := by", rhs).unwrap();

            if info.cond_in_body {
                writeln!(s, "  unfold {} {}", cfg.loop_name, for_name).unwrap();
                writeln!(
                    s,
                    "  -- Post-tested loop bridge via `VDec.High.whileFuel_post_eq_forRange_nat`."
                )
                .unwrap();
                writeln!(
                    s,
                    "  refine VDec.High.whileFuel_post_eq_forRange_nat (mkState := {}) (n := {}) (hn := {}) hpos ?_ hfuel",
                    pack_app, n_nat_expr, hn_expr
                )
                .unwrap();
                let guard_lem = match info.guard {
                    CountedGuardKind::Ne => {
                        format!("VDec.High.nat_bv64_step_bne_eq_decide ({}) hi", hn_expr)
                    }
                    CountedGuardKind::Ult => {
                        format!("VDec.High.nat_bv64_step_blt_eq_decide ({}) hi", hn_expr)
                    }
                    CountedGuardKind::Ule => unreachable!("Ule rejected for post-tested bridges"),
                };
                writeln!(
                    s,
                    "  intro i a hi; simp only [{}, {}Step, {}, {}, Bind.bind, Option.map_bind, Option.map_some, Function.comp_def, VDec.High.nat_bv64_ofNat_add_one, {}]",
                    step_name, cfg.loop_name, pack_name, unpack_name, guard_lem
                )
                .unwrap();
            } else {
                writeln!(s, "  unfold {} {}", cfg.loop_name, for_name).unwrap();
                if is_val_for_mode {
                    writeln!(
                        s,
                        "  rw [VDec.High.valForLoop_eq_forRangePure, ← VDec.High.forRangePure_eq_forRange]"
                    )
                    .unwrap();
                } else if is_pure_mode {
                    writeln!(
                        s,
                        "  rw [← VDec.High.forRangePure_eq_forRange]"
                    )
                    .unwrap();
                }
                writeln!(
                    s,
                    "  refine VDec.High.whileFuel_eq_forRange_nat (mkState := {}) (step := {}) (n := {}) (hn := {}) ?_ ?_ ?_ hfuel",
                    pack_app,
                    if is_pure_mode {
                        format!("fun i a => some ({} i a)", step_app)
                    } else {
                        step_app
                    },
                    n_nat_expr,
                    hn_expr
                )
                .unwrap();
                match info.guard {
                    CountedGuardKind::Ult => {
                        writeln!(
                            s,
                            "  · intro i a hi; simp [{}, {}, BitVec.lt_def, BitVec.toNat_ofNat]; omega",
                            cond_name, pack_name
                        )
                        .unwrap();
                        if matches!(info.bound, LoopBound::HeaderParam(_)) {
                            writeln!(
                                s,
                                "  · intro a; simp [{}, {}]",
                                cond_name, pack_name
                            )
                            .unwrap();
                        } else {
                            writeln!(
                                s,
                                "  · intro a; simp [{}, {}, BitVec.lt_def, BitVec.toNat_ofNat]",
                                cond_name, pack_name
                            )
                            .unwrap();
                        }
                    }
                    CountedGuardKind::Ne => {
                        writeln!(
                            s,
                            "  · intro i a hi; simp [{}, {}]; intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega",
                            cond_name, pack_name
                        )
                        .unwrap();
                        writeln!(
                            s,
                            "  · intro a; simp [{}, {}]",
                            cond_name, pack_name
                        )
                        .unwrap();
                    }
                    CountedGuardKind::Ule => {
                        writeln!(
                            s,
                            "  · intro i a hi; simp [{}, {}, BitVec.le_def, BitVec.toNat_ofNat]; omega",
                            cond_name, pack_name
                        )
                        .unwrap();
                        writeln!(
                            s,
                            "  · intro a; simp [{}, {}, BitVec.le_def, BitVec.toNat_ofNat]; omega",
                            cond_name, pack_name
                        )
                        .unwrap();
                    }
                }
                writeln!(
                    s,
                    "  · intro i a hi; simp only [{}, {}, {}, {}, Option.map_some, ← BitVec.ofNat_add]",
                    step_name, body_name, pack_name, unpack_name
                )
                .unwrap();
            }
            writeln!(s).unwrap();
        }
        CountedLoopKind::AffinePtr { stride } => {
            let end_expr = if stride == 1 {
                "base + BitVec.ofNat 64 n".to_string()
            } else {
                format!("base + BitVec.ofNat 64 ({} * n)", stride)
            };

            let end_hyp = match (info.bound, info.guard) {
                (LoopBound::HeaderParam(bp), CountedGuardKind::Ult | CountedGuardKind::Ne) => {
                    format!("(hend : s{} = {}) ", bp, end_expr)
                }
                (LoopBound::HeaderParam(bp), CountedGuardKind::Ule) => {
                    format!(
                        "(hend : s{} + BitVec.ofNat 64 {} = {}) ",
                        bp, stride, end_expr
                    )
                }
                (LoopBound::Const(c), CountedGuardKind::Ult | CountedGuardKind::Ne) => {
                    format!("(hend : 0x{:x}#64 = {}) ", c, end_expr)
                }
                (LoopBound::Const(c), CountedGuardKind::Ule) => {
                    format!(
                        "(hend : 0x{:x}#64 + BitVec.ofNat 64 {} = {}) ",
                        c, stride, end_expr
                    )
                }
            };

            let pos_hyp = if info.cond_in_body {
                "(hpos : 0 < n) "
            } else {
                ""
            };

            let rhs = if is_pure_mode {
                format!("some ({} n ({} n init))", pack_app, for_app)
            } else {
                format!("({} n init).map ({} n)", for_app, pack_app)
            };

            writeln!(
                s,
                "/-- Bridge affine counted loop `{}` (`whileFuel`) to `Nat`-indexed `{}` (`forRange`) under `VDec.High.AffineIvNoWrap`. -/",
                cfg.loop_name, for_name
            )
            .unwrap();
            writeln!(
                s,
                "theorem {} {}(n : Nat) (init : {})",
                bridge_name, full_bind_str, acc_ty
            )
            .unwrap();
            writeln!(
                s,
                "    (hwrap : VDec.High.AffineIvNoWrap base {} n) {}{}{{fuel : Nat}} (hfuel : n + 1 ≤ fuel) :",
                stride, end_hyp, pos_hyp
            )
            .unwrap();
            writeln!(s, "    {} fuel ({} 0 init) =", loop_app, pack_app).unwrap();
            writeln!(s, "      {} := by", rhs).unwrap();

            if info.cond_in_body {
                writeln!(s, "  unfold {} {}", cfg.loop_name, for_name).unwrap();
                writeln!(
                    s,
                    "  refine VDec.High.whileFuel_post_eq_forRange_affine (base := base) (stride := {}) (n := n) (mkState := {}) hwrap (by decide) hpos ?_ hfuel",
                    stride, pack_app
                )
                .unwrap();
                let guard_lem = match info.guard {
                    CountedGuardKind::Ne => "hwrap.ptr_step_bne_end_eq_decide (by decide) hi",
                    CountedGuardKind::Ult => "hwrap.ptr_step_blt_end_eq_decide (by decide) hi",
                    CountedGuardKind::Ule => unreachable!("Ule rejected for post-tested bridges"),
                };
                writeln!(
                    s,
                    "  intro i a hi; simp only [{}, {}Step, {}, {}, Bind.bind, Option.map_bind, Option.map_some, Function.comp_def, hend, VDec.High.AffineIvNoWrap.ptr_step, {}]",
                    step_name, cfg.loop_name, pack_name, unpack_name, guard_lem
                )
                .unwrap();
            } else {
                writeln!(s, "  unfold {} {}", cfg.loop_name, for_name).unwrap();
                if is_val_for_mode {
                    writeln!(
                        s,
                        "  rw [VDec.High.valForLoop_eq_forRangePure, ← VDec.High.forRangePure_eq_forRange]"
                    )
                    .unwrap();
                } else if is_pure_mode {
                    writeln!(s, "  rw [← VDec.High.forRangePure_eq_forRange]").unwrap();
                }
                writeln!(
                    s,
                    "  refine VDec.High.whileFuel_eq_forRange_affine (base := base) (stride := {}) (n := n) (mkState := {}) (step := {}) hwrap (by decide) ?_ ?_ ?_ hfuel",
                    stride,
                    pack_app,
                    if is_pure_mode {
                        format!("fun i a => some ({} i a)", step_app)
                    } else {
                        step_app
                    }
                )
                .unwrap();
                match info.guard {
                    CountedGuardKind::Ult => {
                        if stride == 1 {
                            writeln!(
                                s,
                                "  · intro i a hi; have hlt := hwrap.ptr_lt_end_iff (by decide) (Nat.le_of_lt hi); simp only [Nat.one_mul] at hlt; simp [{}, {}, hend, hlt, hi]",
                                cond_name, pack_name
                            )
                            .unwrap();
                        } else {
                            writeln!(
                                s,
                                "  · intro i a hi; simp [{}, {}, hend, hwrap.ptr_lt_end_iff (by decide) (Nat.le_of_lt hi), hi]",
                                cond_name, pack_name
                            )
                            .unwrap();
                        }
                        writeln!(
                            s,
                            "  · intro a; simp [{}, {}, hend]",
                            cond_name, pack_name
                        )
                        .unwrap();
                    }
                    CountedGuardKind::Ne => {
                        if stride == 1 {
                            writeln!(
                                s,
                                "  · intro i a hi; have hne := hwrap.ptr_ne_end_iff (by decide) (Nat.le_of_lt hi); simp only [Nat.one_mul] at hne; simp [{}, {}, hend, hne, hi]",
                                cond_name, pack_name
                            )
                            .unwrap();
                        } else {
                            writeln!(
                                s,
                                "  · intro i a hi; simp [{}, {}, hend, hwrap.ptr_ne_end_iff (by decide) (Nat.le_of_lt hi), hi]",
                                cond_name, pack_name
                            )
                            .unwrap();
                        }
                        writeln!(
                            s,
                            "  · intro a; simp [{}, {}, hend]",
                            cond_name, pack_name
                        )
                        .unwrap();
                    }
                    CountedGuardKind::Ule => {
                        writeln!(
                            s,
                            "  · intro i a hi; simp [{}, {}, BitVec.le_def, hwrap.ptr_toNat (Nat.le_of_lt hi)]; omega",
                            cond_name, pack_name
                        )
                        .unwrap();
                        writeln!(
                            s,
                            "  · intro a; simp [{}, {}, BitVec.le_def, hwrap.ptr_toNat (Nat.le_refl n)]; omega",
                            cond_name, pack_name
                        )
                        .unwrap();
                    }
                }
                if stride == 1 {
                    writeln!(
                        s,
                        "  · intro i a hi; have hstep := VDec.High.AffineIvNoWrap.ptr_step base 1 i; simp only [Nat.one_mul] at hstep; simp only [{}, {}, {}, {}, Option.map_some, hstep]",
                        step_name, body_name, pack_name, unpack_name
                    )
                    .unwrap();
                } else {
                    writeln!(
                        s,
                        "  · intro i a hi; simp only [{}, {}, {}, {}, Option.map_some, VDec.High.AffineIvNoWrap.ptr_step]",
                        step_name, body_name, pack_name, unpack_name
                    )
                    .unwrap();
                }
            }
            writeln!(s).unwrap();
        }
    }

    s
}

// ============================================================================
// Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::decode::MemWidth;

    /// Helper to compute the De Bruijn index of `val_id` when `env_len` values are in scope.
    fn db(env_len: usize, val_id: usize) -> usize {
        env_len - 1 - val_id
    }

    /// Construct `for (i = 0; i < n; i++) sum += i;` as a two-block `HeaderBody` loop.
    /// - Block 0 (entry): params `[n]`, jumps to header `(0#64, n, 0#64)`
    /// - Block 1 (header): params `[i, n, sum]`, compares `i` vs `n` using `cc`,
    ///   branches to body (if `body_on_true`) or exit
    /// - Block 2 (body): params `[i, n, sum]`, computes `sum' = sum + i`, `i' = i + 1`, jumps to header
    /// - Block 3 (exit): params `[sum]`, returns `sum`
    fn make_sum_header_body(cc: CondCode, body_on_true: bool) -> IrFn {
        // Block 0: param 0 = n; op 0 (id 1) = Const64(0)
        let b0 = BasicBlock {
            id: 0,
            params: vec![ParamTy::I64],
            ops: vec![Op::Pure(PureOp::Const64(0), vec![])],
            term: Term::Jump {
                target: 1,
                args: vec![db(2, 1), db(2, 0), db(2, 1)],
            },
        };
        // Block 1 (header): params 0=i, 1=n, 2=sum; op 0 (id 3) = SubFlags64(i, n)
        let to_body = vec![db(4, 0), db(4, 1), db(4, 2)];
        let to_exit = vec![db(4, 2)];
        let (t_bid, t_args, f_bid, f_args) = if body_on_true {
            (2, to_body, 3, to_exit)
        } else {
            (3, to_exit, 2, to_body)
        };
        let b1 = BasicBlock {
            id: 1,
            params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64],
            ops: vec![Op::Pure(PureOp::SubFlags64, vec![db(3, 0), db(3, 1)])],
            term: Term::CondBr {
                cond: Cond::Flags(cc, db(4, 3)),
                t_bid,
                t_args,
                f_bid,
                f_args,
            },
        };
        // Block 2 (body): params 0=i, 1=n, 2=sum
        // id 3: Add64(sum, i)
        // id 4: Const64(1)
        // id 5: Add64(i, 1)
        let b2 = BasicBlock {
            id: 2,
            params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64],
            ops: vec![
                Op::Pure(PureOp::Add64, vec![db(3, 2), db(3, 0)]),
                Op::Pure(PureOp::Const64(1), vec![]),
                Op::Pure(PureOp::Add64, vec![db(5, 0), db(5, 4)]),
            ],
            term: Term::Jump {
                target: 1,
                args: vec![db(6, 5), db(6, 1), db(6, 3)],
            },
        };
        let b3 = BasicBlock {
            id: 3,
            params: vec![ParamTy::I64],
            ops: vec![],
            term: Term::Ret(vec![db(1, 0)]),
        };
        IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![b0, b1, b2, b3],
        }
    }

    /// Construct `for (i = 0; i < n; i++) sum += i;` as a post-tested `SelfLoop` (guarded on entry).
    /// - Block 0 (entry): params `[n]`, if `n == 0` -> exit(0), else -> header(0, n, 0)
    /// - Block 1 (self-loop): params `[i, n, sum]`, computes `sum' = sum + i`, `i' = i + 1`,
    ///   compares `i'` vs `n` with `cc`, loops back if `cc` holds else exits with `sum'`.
    /// - Block 2 (exit): params `[sum]`, returns `sum`.
    fn make_sum_self_loop(cc: CondCode) -> IrFn {
        // Block 0: param 0 = n; id 1 = Const64(0)
        let b0 = BasicBlock {
            id: 0,
            params: vec![ParamTy::I64],
            ops: vec![Op::Pure(PureOp::Const64(0), vec![])],
            term: Term::CondBr {
                cond: Cond::EqZero64(db(2, 0)),
                t_bid: 2,
                t_args: vec![db(2, 1)],
                f_bid: 1,
                f_args: vec![db(2, 1), db(2, 0), db(2, 1)],
            },
        };
        // Block 1 (self-loop): params 0=i, 1=n, 2=sum
        // id 3: Add64(sum, i)
        // id 4: Const64(1)
        // id 5: Add64(i, 1)
        // id 6: SubFlags64(i', n)
        let b1 = BasicBlock {
            id: 1,
            params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64],
            ops: vec![
                Op::Pure(PureOp::Add64, vec![db(3, 2), db(3, 0)]),
                Op::Pure(PureOp::Const64(1), vec![]),
                Op::Pure(PureOp::Add64, vec![db(5, 0), db(5, 4)]),
                Op::Pure(PureOp::SubFlags64, vec![db(6, 5), db(6, 1)]),
            ],
            term: Term::CondBr {
                cond: Cond::Flags(cc, db(7, 6)),
                t_bid: 1,
                t_args: vec![db(7, 5), db(7, 1), db(7, 3)],
                f_bid: 2,
                f_args: vec![db(7, 3)],
            },
        };
        let b2 = BasicBlock {
            id: 2,
            params: vec![ParamTy::I64],
            ops: vec![],
            term: Term::Ret(vec![db(1, 0)]),
        };
        IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![b0, b1, b2],
        }
    }

    /// Construct `for (p = base; p < end; p += 8) sum += *p;` (`HeaderBody`, `AffinePtr` stride 8).
    fn make_affine_ptr_loop(cc: CondCode, stride: u64, with_store: bool) -> IrFn {
        // Block 0: params 0=base, 1=end; id 2 = Const64(0)
        let b0 = BasicBlock {
            id: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ops: vec![Op::Pure(PureOp::Const64(0), vec![])],
            term: Term::Jump {
                target: 1,
                args: vec![db(3, 0), db(3, 1), db(3, 2)],
            },
        };
        // Block 1 (header): params 0=p, 1=end, 2=sum; id 3 = SubFlags64(p, end)
        let b1 = BasicBlock {
            id: 1,
            params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64],
            ops: vec![Op::Pure(PureOp::SubFlags64, vec![db(3, 0), db(3, 1)])],
            term: Term::CondBr {
                cond: Cond::Flags(cc, db(4, 3)),
                t_bid: 2,
                t_args: vec![db(4, 0), db(4, 1), db(4, 2)],
                f_bid: 3,
                f_args: vec![db(4, 2)],
            },
        };
        // Block 2 (body): params 0=p, 1=end, 2=sum
        let b2 = if with_store {
            // Store sum at p (0 defs), id 3 = Const64(stride), id 4 = Add64(p, stride)
            BasicBlock {
                id: 2,
                params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64],
                ops: vec![
                    Op::Store {
                        width: MemWidth::X64,
                        addr: db(3, 0),
                        val: db(3, 2),
                    },
                    Op::Pure(PureOp::Const64(stride), vec![]),
                    Op::Pure(PureOp::Add64, vec![db(4, 0), db(4, 3)]),
                ],
                term: Term::Jump {
                    target: 1,
                    args: vec![db(5, 4), db(5, 1), db(5, 2)],
                },
            }
        } else {
            // id 3 = Load(p), id 4 = Add64(sum, v), id 5 = Const64(stride), id 6 = Add64(p, stride)
            BasicBlock {
                id: 2,
                params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64],
                ops: vec![
                    Op::Load {
                        width: MemWidth::X64,
                        signed: false,
                        out64: true,
                        addr: db(3, 0),
                    },
                    Op::Pure(PureOp::Add64, vec![db(4, 2), db(4, 3)]),
                    Op::Pure(PureOp::Const64(stride), vec![]),
                    Op::Pure(PureOp::Add64, vec![db(6, 0), db(6, 5)]),
                ],
                term: Term::Jump {
                    target: 1,
                    args: vec![db(7, 6), db(7, 1), db(7, 4)],
                },
            }
        };
        let b3 = BasicBlock {
            id: 3,
            params: vec![ParamTy::I64],
            ops: vec![],
            term: Term::Ret(vec![db(1, 0)]),
        };
        IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![b0, b1, b2, b3],
        }
    }

    #[test]
    fn test_zero_based_header_body_ult() {
        let ir = make_sum_header_body(CondCode::CC, true);
        let info = detect_counted_loop(&ir, 1, &[1, 2], false).expect("should detect counted loop");
        assert_eq!(info.header, 1);
        assert_eq!(info.iv_param_idx, 0);
        assert_eq!(info.stride, 1);
        assert_eq!(info.guard, CountedGuardKind::Ult);
        assert_eq!(info.bound, LoopBound::HeaderParam(1));
        assert_eq!(info.bound_param_idx(), Some(1));
        assert_eq!(info.bound_const(), None);
        assert_eq!(info.kind, CountedLoopKind::ZeroBasedUnit);
        assert_eq!(info.entry_const, Some(0));
        assert_eq!(info.guard_block, 1);
        assert!(info.continue_on_true);
        assert!(!info.cond_in_body);
        assert!(!info.guard_tests_next_iv);
        assert_eq!(info.normal_exit_block, 3);
        assert_eq!(info.invariant_params, vec![1]);
        assert_eq!(info.acc_params, vec![2]);
        assert!(!info.has_early_exit());
        assert!(info.is_read_only);
        assert!(info.is_pure);
    }

    #[test]
    fn test_zero_based_header_body_ult_inverted_cs() {
        // `cmp i, n; b.hs exit` -> exit on CS (true), continue on false -> Ult.
        let ir = make_sum_header_body(CondCode::CS, false);
        let info = detect_counted_loop(&ir, 1, &[2], false).expect("should detect inverted CS loop");
        assert_eq!(info.guard, CountedGuardKind::Ult);
        assert_eq!(info.kind, CountedLoopKind::ZeroBasedUnit);
        assert!(!info.continue_on_true);
        assert_eq!(info.normal_exit_block, 3);
    }

    #[test]
    fn test_zero_based_header_body_ne() {
        let ir = make_sum_header_body(CondCode::NE, true);
        let info = detect_counted_loop(&ir, 1, &[1, 2], false).expect("should detect NE loop");
        assert_eq!(info.guard, CountedGuardKind::Ne);
        assert_eq!(info.kind, CountedLoopKind::ZeroBasedUnit);
        assert_eq!(info.iv_param_idx, 0);
        assert_eq!(info.stride, 1);
        assert_eq!(info.invariant_params, vec![1]);
        assert_eq!(info.acc_params, vec![2]);
    }

    #[test]
    fn test_zero_based_self_loop_ult() {
        let ir = make_sum_self_loop(CondCode::CC);
        let info = detect_counted_loop(&ir, 1, &[1], true).expect("should detect SelfLoop Ult");
        assert_eq!(info.header, 1);
        assert_eq!(info.iv_param_idx, 0);
        assert_eq!(info.stride, 1);
        assert_eq!(info.guard, CountedGuardKind::Ult);
        assert_eq!(info.bound, LoopBound::HeaderParam(1));
        assert_eq!(info.kind, CountedLoopKind::ZeroBasedUnit);
        assert!(info.cond_in_body);
        assert!(info.guard_tests_next_iv);
        assert_eq!(info.normal_exit_block, 2);
        assert_eq!(info.invariant_params, vec![1]);
        assert_eq!(info.acc_params, vec![2]);
        assert!(info.is_pure);
    }

    #[test]
    fn test_zero_based_self_loop_ne() {
        let ir = make_sum_self_loop(CondCode::NE);
        let info = detect_counted_loop(&ir, 1, &[1], true).expect("should detect SelfLoop Ne");
        assert_eq!(info.guard, CountedGuardKind::Ne);
        assert_eq!(info.kind, CountedLoopKind::ZeroBasedUnit);
        assert!(info.cond_in_body);
        assert!(info.guard_tests_next_iv);
        assert_eq!(info.normal_exit_block, 2);
    }

    #[test]
    fn test_affine_ptr_stride_8_ult() {
        let ir = make_affine_ptr_loop(CondCode::CC, 8, false);
        let info = detect_counted_loop(&ir, 1, &[1, 2], false).expect("should detect AffinePtr");
        assert_eq!(info.iv_param_idx, 0);
        assert_eq!(info.stride, 8);
        assert_eq!(info.guard, CountedGuardKind::Ult);
        assert_eq!(info.bound, LoopBound::HeaderParam(1));
        assert_eq!(info.kind, CountedLoopKind::AffinePtr { stride: 8 });
        assert_eq!(info.entry_const, None);
        assert_eq!(info.invariant_params, vec![1]);
        assert_eq!(info.acc_params, vec![2]);
        assert!(info.is_read_only);
        assert!(!info.is_pure);
    }

    #[test]
    fn test_affine_ptr_stride_8_with_store_and_ne() {
        let ir = make_affine_ptr_loop(CondCode::NE, 8, true);
        let info = detect_counted_loop(&ir, 1, &[1, 2], false).expect("should detect store loop");
        assert_eq!(info.guard, CountedGuardKind::Ne);
        assert_eq!(info.kind, CountedLoopKind::AffinePtr { stride: 8 });
        // `sum` is passed unchanged when only storing it -> invariant along with `end`.
        assert_eq!(info.invariant_params, vec![1, 2]);
        assert!(info.acc_params.is_empty());
        assert!(!info.is_read_only);
        assert!(!info.is_pure);
    }

    #[test]
    fn test_sub_neg_stride_and_swapped_cmp_and_const_bound_ule() {
        // Loop using `Sub64(p, Const64((-8i64) as u64))` (= `p + 8`), swapped `SubFlags64(const_bound, p)`
        // with `CS` (`const_bound >=u p` <=> `p <=u const_bound`, i.e. `Ule`).
        let b0 = BasicBlock {
            id: 0,
            params: vec![ParamTy::I64],
            ops: vec![],
            term: Term::Jump {
                target: 1,
                args: vec![db(1, 0)],
            },
        };
        // Header: param 0 = p; id 1 = Const64(0x100), id 2 = SubFlags64(0x100, p)
        let b1 = BasicBlock {
            id: 1,
            params: vec![ParamTy::I64],
            ops: vec![
                Op::Pure(PureOp::Const64(0x100), vec![]),
                Op::Pure(PureOp::SubFlags64, vec![db(2, 1), db(2, 0)]),
            ],
            term: Term::CondBr {
                cond: Cond::Flags(CondCode::CS, db(3, 2)),
                t_bid: 2,
                t_args: vec![db(3, 0)],
                f_bid: 3,
                f_args: vec![db(3, 0)],
            },
        };
        // Body: param 0 = p; id 1 = Const64((-8i64) as u64), id 2 = Sub64(p, -8)
        let b2 = BasicBlock {
            id: 2,
            params: vec![ParamTy::I64],
            ops: vec![
                Op::Pure(PureOp::Const64((-8i64) as u64), vec![]),
                Op::Pure(PureOp::Sub64, vec![db(2, 0), db(2, 1)]),
            ],
            term: Term::Jump {
                target: 1,
                args: vec![db(3, 2)],
            },
        };
        let b3 = BasicBlock {
            id: 3,
            params: vec![ParamTy::I64],
            ops: vec![],
            term: Term::Ret(vec![db(1, 0)]),
        };
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![b0, b1, b2, b3],
        };
        let info = detect_counted_loop(&ir, 1, &[1, 2], false)
            .expect("should detect Sub(-8) and swapped CS guard");
        assert_eq!(info.stride, 8);
        assert_eq!(info.guard, CountedGuardKind::Ule);
        assert_eq!(info.bound, LoopBound::Const(0x100));
        assert_eq!(info.bound_const(), Some(0x100));
        assert_eq!(info.kind, CountedLoopKind::AffinePtr { stride: 8 });
    }

    #[test]
    fn test_zero_based_ule_is_not_unconditionally_non_wrapping() {
        // `for (i = 0; i <= n; i++)` wraps when `n == u64::MAX`, so must classify as `AffinePtr`.
        let ir = make_sum_header_body(CondCode::LS, true);
        let info = detect_counted_loop(&ir, 1, &[1, 2], false).expect("should detect Ule loop");
        assert_eq!(info.guard, CountedGuardKind::Ule);
        assert_eq!(info.entry_const, Some(0));
        assert_eq!(info.kind, CountedLoopKind::AffinePtr { stride: 1 });
    }

    #[test]
    fn test_early_exit_search_loop() {
        // `for (i = 0; i < n; i++) { if (*(base + i) == key) return i; } return n;`
        // Block 0: params [base, n, key]; id 3 = Const64(0) -> header(0, base, n, key)
        let b0 = BasicBlock {
            id: 0,
            params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64],
            ops: vec![Op::Pure(PureOp::Const64(0), vec![])],
            term: Term::Jump {
                target: 1,
                args: vec![db(4, 3), db(4, 0), db(4, 1), db(4, 2)],
            },
        };
        // Block 1 (header): params 0=i, 1=base, 2=n, 3=key; id 4 = SubFlags64(i, n)
        let b1 = BasicBlock {
            id: 1,
            params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64, ParamTy::I64],
            ops: vec![Op::Pure(PureOp::SubFlags64, vec![db(4, 0), db(4, 2)])],
            term: Term::CondBr {
                cond: Cond::Flags(CondCode::CC, db(5, 4)),
                t_bid: 2,
                t_args: vec![db(5, 0), db(5, 1), db(5, 2), db(5, 3)],
                f_bid: 4,
                f_args: vec![db(5, 2)],
            },
        };
        // Block 2 (body check): params 0=i, 1=base, 2=n, 3=key
        // id 4 = Add64(base, i), id 5 = Load(addr), id 6 = SubFlags64(val, key)
        // if EQ -> early exit block 4(i), else -> latch block 3(i, base, n, key)
        let b2 = BasicBlock {
            id: 2,
            params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64, ParamTy::I64],
            ops: vec![
                Op::Pure(PureOp::Add64, vec![db(4, 1), db(4, 0)]),
                Op::Load {
                    width: MemWidth::B8,
                    signed: false,
                    out64: true,
                    addr: db(5, 4),
                },
                Op::Pure(PureOp::SubFlags64, vec![db(6, 5), db(6, 3)]),
            ],
            term: Term::CondBr {
                cond: Cond::Flags(CondCode::EQ, db(7, 6)),
                t_bid: 4,
                t_args: vec![db(7, 0)],
                f_bid: 3,
                f_args: vec![db(7, 0), db(7, 1), db(7, 2), db(7, 3)],
            },
        };
        // Block 3 (latch): params 0=i, 1=base, 2=n, 3=key; id 4 = Const64(1), id 5 = Add64(i, 1)
        let b3 = BasicBlock {
            id: 3,
            params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64, ParamTy::I64],
            ops: vec![
                Op::Pure(PureOp::Const64(1), vec![]),
                Op::Pure(PureOp::Add64, vec![db(5, 0), db(5, 4)]),
            ],
            term: Term::Jump {
                target: 1,
                args: vec![db(6, 5), db(6, 1), db(6, 2), db(6, 3)],
            },
        };
        // Block 4 (exit): params [ret]
        let b4 = BasicBlock {
            id: 4,
            params: vec![ParamTy::I64],
            ops: vec![],
            term: Term::Ret(vec![db(1, 0)]),
        };
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![b0, b1, b2, b3, b4],
        };
        let info =
            detect_counted_loop(&ir, 1, &[1, 2, 3], false).expect("should detect search loop");
        assert_eq!(info.kind, CountedLoopKind::ZeroBasedUnit);
        assert_eq!(info.iv_param_idx, 0);
        assert_eq!(info.bound, LoopBound::HeaderParam(2));
        assert_eq!(info.invariant_params, vec![1, 2, 3]);
        assert!(info.acc_params.is_empty());
        assert!(info.has_early_exit());
        assert_eq!(
            info.early_exits,
            vec![EarlyExitInfo {
                from_block: 2,
                target_block: Some(4)
            }]
        );
        assert!(info.is_read_only);
        assert!(!info.is_pure);
        assert_eq!(
            recommended_emit_mode(&info, false),
            NatLoopEmitMode::ValFind {
                ret_ty: "BitVec 64".to_string()
            }
        );
    }

    #[test]
    fn test_non_counted_variable_stride_returns_none() {
        // `for (i = 0; i < n; i += step)` where `step` is a runtime parameter.
        let b0 = BasicBlock {
            id: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ops: vec![Op::Pure(PureOp::Const64(0), vec![])],
            term: Term::Jump {
                target: 1,
                args: vec![db(3, 2), db(3, 0), db(3, 1)],
            },
        };
        // Header: params 0=i, 1=n, 2=step; id 3 = SubFlags64(i, n)
        let b1 = BasicBlock {
            id: 1,
            params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64],
            ops: vec![Op::Pure(PureOp::SubFlags64, vec![db(3, 0), db(3, 1)])],
            term: Term::CondBr {
                cond: Cond::Flags(CondCode::CC, db(4, 3)),
                t_bid: 2,
                t_args: vec![db(4, 0), db(4, 1), db(4, 2)],
                f_bid: 3,
                f_args: vec![db(4, 0)],
            },
        };
        // Body: id 3 = Add64(i, step)
        let b2 = BasicBlock {
            id: 2,
            params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64],
            ops: vec![Op::Pure(PureOp::Add64, vec![db(3, 0), db(3, 2)])],
            term: Term::Jump {
                target: 1,
                args: vec![db(4, 3), db(4, 1), db(4, 2)],
            },
        };
        let b3 = BasicBlock {
            id: 3,
            params: vec![ParamTy::I64],
            ops: vec![],
            term: Term::Ret(vec![db(1, 0)]),
        };
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![b0, b1, b2, b3],
        };
        assert_eq!(detect_counted_loop(&ir, 1, &[1, 2], false), None);
    }

    #[test]
    fn test_non_counted_data_dependent_exit_returns_none() {
        // `while (*p != 0) p += 1;` (strlen-style loop: constant stride, but exit depends on loaded byte).
        let b0 = BasicBlock {
            id: 0,
            params: vec![ParamTy::I64],
            ops: vec![],
            term: Term::Jump {
                target: 1,
                args: vec![db(1, 0)],
            },
        };
        // Header: param 0 = p; id 1 = Load(p), id 2 = Const64(1), id 3 = Add64(p, 1)
        let b1 = BasicBlock {
            id: 1,
            params: vec![ParamTy::I64],
            ops: vec![
                Op::Load {
                    width: MemWidth::B8,
                    signed: false,
                    out64: true,
                    addr: db(1, 0),
                },
                Op::Pure(PureOp::Const64(1), vec![]),
                Op::Pure(PureOp::Add64, vec![db(3, 0), db(3, 2)]),
            ],
            term: Term::CondBr {
                cond: Cond::NeZero64(db(4, 1)),
                t_bid: 1,
                t_args: vec![db(4, 3)],
                f_bid: 2,
                f_args: vec![db(4, 0)],
            },
        };
        let b2 = BasicBlock {
            id: 2,
            params: vec![ParamTy::I64],
            ops: vec![],
            term: Term::Ret(vec![db(1, 0)]),
        };
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![b0, b1, b2],
        };
        assert_eq!(detect_counted_loop(&ir, 1, &[1], true), None);
    }

    #[test]
    fn test_non_counted_decrement_loop_returns_none() {
        // `for (i = n; i != 0; i -= 1)`: negative stride `-1` must not be classified as positive forward stride.
        let b0 = BasicBlock {
            id: 0,
            params: vec![ParamTy::I64],
            ops: vec![Op::Pure(PureOp::Const64(0), vec![])],
            term: Term::Jump {
                target: 1,
                args: vec![db(2, 0), db(2, 1)],
            },
        };
        let b1 = BasicBlock {
            id: 1,
            params: vec![ParamTy::I64, ParamTy::I64],
            ops: vec![
                Op::Pure(PureOp::Const64(1), vec![]),
                Op::Pure(PureOp::Sub64, vec![db(3, 0), db(3, 2)]),
                Op::Pure(PureOp::SubFlags64, vec![db(4, 3), db(4, 1)]),
            ],
            term: Term::CondBr {
                cond: Cond::Flags(CondCode::NE, db(5, 4)),
                t_bid: 1,
                t_args: vec![db(5, 3), db(5, 1)],
                f_bid: 2,
                f_args: vec![db(5, 3)],
            },
        };
        let b2 = BasicBlock {
            id: 2,
            params: vec![ParamTy::I64],
            ops: vec![],
            term: Term::Ret(vec![db(1, 0)]),
        };
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![b0, b1, b2],
        };
        assert_eq!(detect_counted_loop(&ir, 1, &[1], true), None);
    }

    #[test]
    fn test_non_counted_mutated_bound_returns_none() {
        // `while (i < n) { i += 1; n -= 1; }`: bound is not loop-invariant.
        let b0 = BasicBlock {
            id: 0,
            params: vec![ParamTy::I64],
            ops: vec![Op::Pure(PureOp::Const64(0), vec![])],
            term: Term::Jump {
                target: 1,
                args: vec![db(2, 1), db(2, 0)],
            },
        };
        let b1 = BasicBlock {
            id: 1,
            params: vec![ParamTy::I64, ParamTy::I64],
            ops: vec![Op::Pure(PureOp::SubFlags64, vec![db(2, 0), db(2, 1)])],
            term: Term::CondBr {
                cond: Cond::Flags(CondCode::CC, db(3, 2)),
                t_bid: 2,
                t_args: vec![db(3, 0), db(3, 1)],
                f_bid: 3,
                f_args: vec![db(3, 0)],
            },
        };
        let b2 = BasicBlock {
            id: 2,
            params: vec![ParamTy::I64, ParamTy::I64],
            ops: vec![
                Op::Pure(PureOp::Const64(1), vec![]),
                Op::Pure(PureOp::Add64, vec![db(3, 0), db(3, 2)]),
                Op::Pure(PureOp::Sub64, vec![db(4, 1), db(4, 2)]),
            ],
            term: Term::Jump {
                target: 1,
                args: vec![db(5, 3), db(5, 4)],
            },
        };
        let b3 = BasicBlock {
            id: 3,
            params: vec![ParamTy::I64],
            ops: vec![],
            term: Term::Ret(vec![db(1, 0)]),
        };
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![b0, b1, b2, b3],
        };
        assert_eq!(detect_counted_loop(&ir, 1, &[1, 2], false), None);
    }

    #[test]
    fn test_emit_nat_loop_defs_and_bridge_zero_based() {
        let ir = make_sum_header_body(CondCode::CC, true);
        let info = detect_counted_loop(&ir, 1, &[1, 2], false).unwrap();
        let cfg = NatLoopEmitConfig {
            loop_name: "sumHighLoop",
            ctx_binders: &[],
            ctx_args: &[],
            header_params: &ir.blocks[1].params,
            is_state: false,
            mode: NatLoopEmitMode::ForRange,
            custom_step_body: None,
        };
        let defs = emit_nat_loop_defs(&info, &cfg);
        assert!(defs.contains("@[expose] def sumHighLoopPackState (s1 : BitVec 64) (i : Nat) (s2 : BitVec 64)"));
        assert!(defs.contains("(BitVec.ofNat 64 i, s1, s2)"));
        assert!(defs.contains("@[expose] def sumHighLoopUnpackAcc"));
        assert!(defs.contains("@[expose] def sumHighLoopForStep (s1 : BitVec 64) (i : Nat) (acc : BitVec 64) : Option (BitVec 64)"));
        assert!(defs.contains("@[expose] def sumHighLoopFor (s1 : BitVec 64) (n : Nat) (init : BitVec 64) : Option (BitVec 64)"));
        assert!(defs.contains("VDec.High.forRange n (sumHighLoopForStep s1) init"));

        let bridge = emit_for_range_bridge(&info, &cfg);
        assert!(bridge.contains("theorem sumHighLoop_eq_forRange (s1 : BitVec 64) (init : BitVec 64)"));
        assert!(bridge.contains("(hfuel : s1.toNat + 1 ≤ fuel)"));
        assert!(bridge.contains("VDec.High.whileFuel_eq_forRange_nat"));
        assert!(bridge.contains("(hn := s1.isLt)"));
    }

    #[test]
    fn test_emit_nat_loop_defs_and_bridge_affine() {
        let ir = make_affine_ptr_loop(CondCode::CC, 8, false);
        let info = detect_counted_loop(&ir, 1, &[1, 2], false).unwrap();
        let ctx_b = vec!["(ro : List ReadRegion)".to_string()];
        let ctx_a = vec!["ro".to_string()];
        let cfg = NatLoopEmitConfig {
            loop_name: "sumPtrHighLoop",
            ctx_binders: &ctx_b,
            ctx_args: &ctx_a,
            header_params: &ir.blocks[1].params,
            is_state: false,
            mode: NatLoopEmitMode::ForRange,
            custom_step_body: None,
        };
        let defs = emit_nat_loop_defs(&info, &cfg);
        assert!(defs.contains("base + BitVec.ofNat 64 (8 * i)"));
        assert!(defs.contains("VDec.High.forRange n (sumPtrHighLoopForStep ro base s1) init"));

        let bridge = emit_for_range_bridge(&info, &cfg);
        assert!(bridge.contains("VDec.High.AffineIvNoWrap base 8 n"));
        assert!(bridge.contains("(hend : s1 = base + BitVec.ofNat 64 (8 * n))"));
        assert!(bridge.contains("VDec.High.whileFuel_eq_forRange_affine"));
        assert!(bridge.contains("hwrap.ptr_lt_end_iff"));
        assert!(bridge.contains("VDec.High.AffineIvNoWrap.ptr_step"));
    }

    #[test]
    fn test_emit_pure_val_for_loop_and_val_find() {
        let ir = make_sum_header_body(CondCode::NE, true);
        let info = detect_counted_loop(&ir, 1, &[1, 2], false).unwrap();

        let pure_cfg = NatLoopEmitConfig {
            loop_name: "sumPureLoop",
            ctx_binders: &[],
            ctx_args: &[],
            header_params: &ir.blocks[1].params,
            is_state: false,
            mode: NatLoopEmitMode::ForRangePure,
            custom_step_body: Some("acc + BitVec.ofNat 64 i"),
        };
        let pure_defs = emit_nat_loop_defs(&info, &pure_cfg);
        assert!(pure_defs.contains("VDec.High.forRangePure n (sumPureLoopForStep s1) init"));
        let pure_bridge = emit_for_range_bridge(&info, &pure_cfg);
        assert!(pure_bridge.contains("VDec.High.forRangePure_eq_forRange"));
        assert!(pure_bridge.contains("VDec.High.whileFuel_eq_forRange_nat"));

        let val_cfg = NatLoopEmitConfig {
            mode: NatLoopEmitMode::ValForLoop,
            ..pure_cfg.clone()
        };
        let val_defs = emit_nat_loop_defs(&info, &val_cfg);
        assert!(val_defs.contains("VDec.High.valForLoop n init"));

        let find_cfg = NatLoopEmitConfig {
            loop_name: "findLoop",
            mode: NatLoopEmitMode::ValFind {
                ret_ty: "BitVec 64".to_string(),
            },
            custom_step_body: Some("if i == 3 then some (BitVec.ofNat 64 i) else none"),
            ..pure_cfg
        };
        let find_defs = emit_nat_loop_defs(&info, &find_cfg);
        assert!(find_defs.contains("VDec.High.valFind n (fun i _ => findLoopFindCheck s1 i)"));
        let find_bridge = emit_for_range_bridge(&info, &find_cfg);
        assert!(find_bridge.contains("theorem findLoop_eq_valFind"));

        // SelfLoop bridge emission check (post-tested with `hpos`).
        let self_ir = make_sum_self_loop(CondCode::CC);
        let self_info = detect_counted_loop(&self_ir, 1, &[1], true).unwrap();
        let self_cfg = NatLoopEmitConfig {
            loop_name: "sumSelfLoop",
            ctx_binders: &[],
            ctx_args: &[],
            header_params: &self_ir.blocks[1].params,
            is_state: false,
            mode: NatLoopEmitMode::ForRange,
            custom_step_body: None,
        };
        let self_defs = emit_nat_loop_defs(&self_info, &self_cfg);
        assert!(self_defs.contains("sumSelfLoopStep (true, sumSelfLoopPackState s1 i acc)"));
        let self_bridge = emit_for_range_bridge(&self_info, &self_cfg);
        assert!(self_bridge.contains("(hpos : 0 < s1.toNat)"));
        assert!(self_bridge.contains("VDec.High.whileFuel_post_eq_forRange_nat"));
    }

    #[test]
    fn test_post_tested_ule_and_pre_increment_guards_return_none() {
        // Post-tested `Ule` (`LS`) is rejected because post-tested bridges emit strict `<`/`!=`
        // step-guard lemmas rather than `≤` against `s_bp`.
        let ule_ir = make_sum_self_loop(CondCode::LS);
        assert_eq!(detect_counted_loop(&ule_ir, 1, &[1], true), None);

        // Post-tested loop whose guard compares pre-increment `i` (`guard_tests_next_iv == false`)
        // runs `n + 1` iterations instead of `n`, so it must not emit a `0..n` `forRange` bridge.
        let mut pre_ir = make_sum_self_loop(CondCode::CC);
        pre_ir.blocks[1].ops[3] = Op::Pure(PureOp::SubFlags64, vec![db(6, 0), db(6, 1)]);
        assert_eq!(detect_counted_loop(&pre_ir, 1, &[1], true), None);
    }
}
