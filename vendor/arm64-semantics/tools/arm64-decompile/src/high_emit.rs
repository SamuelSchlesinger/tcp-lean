// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! High-level readable Lean 4 emitter (`--emit-high`) layered above `--emit-pure`.
//!
//! Produces `<fn>High` (acyclic) or `<fn>HighFuel` + structured `VDec.High.whileFuel`
//! helpers `<fn>HighLoop` (natural single-header cyclic SCCs), with:
//! - DWARF / CLI-named parameters,
//! - fused flag comparisons (`==`, `!=`, `<`, `≤`, `BitVec.slt`, `BitVec.sle`),
//! - width-cast & constant cleanup (`(x.zeroExtend 64).truncate 32` → `x`, inlined literals),
//! - optional `VDec.High.readFieldRW` / `writeFieldRW` rewrites when `--emit-lenses` and
//!   struct pointer parameter hints are provided,
//! - automatic `<fn>High_eq_pure` equivalence theorems bridging directly to `<fn>Pure` /
//!   `<fn>PureFuel` via `vdec_fuse` and `VDec.High.Control`.

use crate::atoms::RodataStore;
use crate::coalesce::{
    self, CoalesceConfig, CoalesceMode, CoalesceStep, CoalescedWrite, PendingStore, StoreBase,
    StoreVal,
};
use crate::decode::{CondCode, MemWidth};
use crate::dwarf_hints::DwarfHints;
use crate::emit::{fmt_atomic_op, fmt_cond, fmt_int, fmt_mem_width};
use crate::fn_lift::CallSig;
use crate::lens_emit::{self, FieldMatch};
use crate::lift::{BasicBlock, Cond, IrFn, Op, ParamTy, PureOp, Term};
use crate::nat_loops::{self, NatLoopEmitConfig, NatLoopEmitMode};
use crate::norm;
use crate::pure_emit::switch_unique_targets;
use crate::rodata_inline::{
    self, ResolvedRodataLoad, RodataAddrOrigin, RodataContext, RodataPlan, ScaledIndex,
};
use anyhow::{Result, bail};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write;

/// Options controlling `--emit-high` code generation.
#[derive(Debug, Clone)]
pub struct HighEmitOptions<'a> {
    pub hints: &'a DwarfHints,
    pub emit_lenses: bool,
    pub rodata: Option<(&'a RodataStore, &'a [CallSig])>,
    /// When true, emit clean typed `VDec.Extract.doCall{0,1,2}` calls without `ops.drop`
    /// fallback arms on all `MonadicHigh` blocks and prove `<fn>MonadicHigh_eval_refines`
    /// (`VDec.Extract.MProgTypedRefines`) instead of `<fn>MonadicHigh_eval_eq`.
    pub typed_calls: bool,
}

/// Return any optional `ProofLib.VDec.High.*` modules required by the features that actually
/// fired in `emitted_high` (`Rodata`, `NatLoops`, `StoreCoalesce`).
pub fn required_high_imports(emitted_high: &str) -> Vec<&'static str> {
    let mut imps = Vec::new();
    if emitted_high.contains("VDec.High.RodataTablesOk")
        || emitted_high.contains("VDec.High.roTableLookup")
        || emitted_high.contains("vdec_rodata")
    {
        imps.push("ProofLib.VDec.High.Rodata");
    }
    if emitted_high.contains("VDec.High.forRange")
        || emitted_high.contains("VDec.High.valForLoop")
        || emitted_high.contains("VDec.High.valFind")
        || emitted_high.contains("VDec.High.whileFuel_eq_forRange")
    {
        imps.push("ProofLib.VDec.High.NatLoops");
    }
    if emitted_high.contains("VDec.High.SingleRegionRw")
        || emitted_high.contains("vdec_coalesce")
        || emitted_high.contains("VDec.High.writeRWRegions_coalesce_")
    {
        imps.push("ProofLib.VDec.High.StoreCoalesce");
    }
    if emitted_high.contains("MProgTypedRefines")
        || emitted_high.contains("VDec.Extract.doCall0")
        || emitted_high.contains("VDec.Extract.doCall1")
        || emitted_high.contains("VDec.Extract.doCall2")
    {
        imps.push("ProofLib.VDec.Extract.MonadicRefines");
    }
    if emitted_high.contains("VDec.High.whileFuelCtx")
        || emitted_high.contains("VDec.High.whileStepFuelCtx")
    {
        imps.push("ProofLib.VDec.High.LoopCtx");
    }
    if emitted_high.contains("VDec.Transfer.whileStepMCtx") {
        imps.push("ProofLib.VDec.Transfer.CallLoop");
    }
    imps
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum RetShape {
    Void,
    SingleI64,
    PairI64,
}

struct HighPlan {
    rev_topo: Vec<usize>,
    is_cyclic: bool,
    uses_mem: bool,
    uses_sym: bool,
    has_store: bool,
    has_unreachable: bool,
    ret_shape: RetShape,
}

fn validate_high_ir(ir: &IrFn) -> Result<HighPlan> {
    if !ir.allocas.is_empty() {
        bail!("--emit-high requires empty allocas (got {:?})", ir.allocas);
    }
    let ret_shape = match ir.ret_tys.as_slice() {
        [] => RetShape::Void,
        [ParamTy::I64] => RetShape::SingleI64,
        [ParamTy::I64, ParamTy::I64] => RetShape::PairI64,
        _ => bail!(
            "--emit-high requires void, single i64, or pair (i64, i64) return value (got {:?})",
            ir.ret_tys
        ),
    };
    let n = ir.blocks.len();
    if n == 0 || ir.entry >= n {
        bail!("--emit-high: invalid entry block {} for {} blocks", ir.entry, n);
    }

    let mut uses_mem = false;
    let mut uses_sym = false;
    let mut has_store = false;
    let mut has_unreachable = false;
    let mut out_deg = vec![0usize; n];
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); n];

    for (bi, blk) in ir.blocks.iter().enumerate() {
        for op in &blk.ops {
            match op {
                Op::Pure(PureOp::AllocaAddr(_, _), _) => {
                    bail!("--emit-high: block {} contains unsupported AllocaAddr", bi);
                }
                Op::Pure(PureOp::SymAddr(_, _), _) => uses_sym = true,
                Op::Pure(_, _) => {}
                Op::Undef64 => bail!("--emit-high: block {} contains unsupported Undef64", bi),
                Op::Load { .. } | Op::LoadD { .. } | Op::LoadPair64 { .. } => uses_mem = true,
                Op::Store { .. } | Op::StorePair64 { .. } => has_store = true,
                Op::LoadQ { .. }
                | Op::LoadPairQ { .. }
                | Op::LoadVecN { .. }
                | Op::StoreD { .. }
                | Op::StoreQ { .. }
                | Op::StorePairQ { .. }
                | Op::StoreVecN { .. }
                | Op::LoadAtomic { .. }
                | Op::StoreAtomic { .. }
                | Op::AtomicRmw { .. }
                | Op::Cas { .. }
                | Op::Stxr { .. } => {
                    bail!("--emit-high: block {} contains unsupported SIMD Q128/StoreD/atomic mem op", bi);
                }
                Op::Call { .. } | Op::CallIndirect { .. } => {
                    bail!("--emit-high: block {} contains unsupported call op", bi);
                }
            }
        }
        match &blk.term {
            Term::Jump { target, .. } => {
                out_deg[bi] = 1;
                preds[*target].push(bi);
            }
            Term::CondBr { t_bid, f_bid, .. } => {
                if t_bid == f_bid {
                    out_deg[bi] = 1;
                    preds[*t_bid].push(bi);
                } else {
                    out_deg[bi] = 2;
                    preds[*t_bid].push(bi);
                    preds[*f_bid].push(bi);
                }
            }
            Term::Switch { cases, .. } => {
                let mut seen = BTreeSet::new();
                for &(_, tgt, _) in cases {
                    if seen.insert(tgt) {
                        out_deg[bi] += 1;
                        preds[tgt].push(bi);
                    }
                }
                has_unreachable = true;
            }
            Term::Ret(_) => {}
            Term::Unreachable => has_unreachable = true,
            Term::TailCall { .. }
            | Term::CallNoRet { .. }
            | Term::TailCallIndirect { .. } => {
                bail!("--emit-high: block {} contains unsupported tail call", bi);
            }
        }
    }

    let mut q: VecDeque<usize> = (0..n).filter(|&i| out_deg[i] == 0).collect();
    let mut rev_topo = Vec::with_capacity(n);
    while let Some(u) = q.pop_front() {
        rev_topo.push(u);
        for &p in &preds[u] {
            out_deg[p] -= 1;
            if out_deg[p] == 0 {
                q.push_back(p);
            }
        }
    }
    let is_cyclic = rev_topo.len() != n;
    if is_cyclic {
        rev_topo = (0..n).collect();
    }

    Ok(HighPlan {
        rev_topo,
        is_cyclic,
        uses_mem,
        uses_sym,
        has_store,
        has_unreachable,
        ret_shape,
    })
}

fn lean_ty(ty: ParamTy) -> &'static str {
    match ty {
        ParamTy::I32 => "BitVec 32",
        ParamTy::I64 => "BitVec 64",
        ParamTy::V128 => "BitVec 128",
        ParamTy::Flags => "PState",
    }
}

fn compute_sccs_rev_topo(ir: &IrFn) -> Vec<(Vec<usize>, bool)> {
    let n = ir.blocks.len();
    let mut succs: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (bi, blk) in ir.blocks.iter().enumerate() {
        match &blk.term {
            Term::Jump { target, .. } => succs[bi].push(*target),
            Term::CondBr { t_bid, f_bid, .. } => {
                succs[bi].push(*t_bid);
                if f_bid != t_bid {
                    succs[bi].push(*f_bid);
                }
            }
            Term::Switch { cases, .. } => {
                for tgt in switch_unique_targets(cases) {
                    succs[bi].push(tgt);
                }
            }
            Term::Ret(_) | Term::Unreachable => {}
            _ => {}
        }
    }

    struct Tarjan<'a> {
        succs: &'a [Vec<usize>],
        index: usize,
        indices: Vec<Option<usize>>,
        lowlink: Vec<usize>,
        on_stack: Vec<bool>,
        stack: Vec<usize>,
        sccs: Vec<Vec<usize>>,
    }

    impl<'a> Tarjan<'a> {
        fn strongconnect(&mut self, v: usize) {
            self.indices[v] = Some(self.index);
            self.lowlink[v] = self.index;
            self.index += 1;
            self.stack.push(v);
            self.on_stack[v] = true;

            for &w in &self.succs[v] {
                if self.indices[w].is_none() {
                    self.strongconnect(w);
                    self.lowlink[v] = self.lowlink[v].min(self.lowlink[w]);
                } else if self.on_stack[w] {
                    self.lowlink[v] = self.lowlink[v].min(self.indices[w].unwrap());
                }
            }

            if self.lowlink[v] == self.indices[v].unwrap() {
                let mut scc = Vec::new();
                while let Some(w) = self.stack.pop() {
                    self.on_stack[w] = false;
                    scc.push(w);
                    if w == v {
                        break;
                    }
                }
                scc.sort_unstable();
                self.sccs.push(scc);
            }
        }
    }

    let mut t = Tarjan {
        succs: &succs,
        index: 0,
        indices: vec![None; n],
        lowlink: vec![0; n],
        on_stack: vec![false; n],
        stack: Vec::new(),
        sccs: Vec::new(),
    };
    for v in 0..n {
        if t.indices[v].is_none() {
            t.strongconnect(v);
        }
    }
    t.sccs
        .into_iter()
        .map(|scc| {
            let cyclic = scc.len() > 1 || succs[scc[0]].contains(&scc[0]);
            (scc, cyclic)
        })
        .collect()
}

// ---------------------------------------------------------------------------
// Per-block HighIR expression analysis: flag fusion, cast/const cleanup, lenses
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
enum FlagProducer {
    Sub {
        width: u8,
        lhs: String,
        rhs: String,
        lhs_origin: Box<ValOrigin>,
        rhs_origin: Box<ValOrigin>,
        lhs_const: Option<u64>,
        rhs_const: Option<u64>,
    },
    Add {
        width: u8,
        lhs: String,
        rhs: String,
        lhs_const: Option<u64>,
        rhs_const: Option<u64>,
    },
    And {
        width: u8,
        lhs: String,
        rhs: String,
    },
}

#[derive(Debug, Clone)]
enum ValOrigin {
    Param(usize),
    ParamPlusConst(usize, usize),
    Const(u128),
    ZeroExtend {
        inner: String,
        from_bits: u8,
        to_bits: u8,
    },
    SubConst {
        base: String,
        width: u32,
        c: u64,
    },
    AddConst {
        base: String,
        width: u32,
        c: u64,
    },
    AllocaAddr {
        slot: usize,
        off: u64,
    },
    IteBool {
        cond_prop: String,
        cond_bool: String,
        width: u32,
        then_val: u64,
        else_val: u64,
    },
    Other,
}

#[derive(Debug, Clone)]
enum RodataIdxBound {
    Param(usize),
    AndRight { upper: u64 },
    AndLeft { upper: u64 },
    ZeroExtend { upper: u64 },
    Ushr { upper: u64 },
}

#[derive(Debug, Clone)]
struct TrackedScaledIndex {
    scaled: ScaledIndex,
    pure_idx_expr: Option<String>,
    idx_bound: Option<RodataIdxBound>,
    direct_shift: bool,
}

#[derive(Debug, Clone)]
struct TrackedRodataOrigin {
    origin: RodataAddrOrigin,
    direct_form: bool,
    pure_addr_expr: Option<String>,
    pure_idx_expr: Option<String>,
    idx_bound: Option<RodataIdxBound>,
}

#[derive(Debug, Clone)]
struct HighVal {
    expr: String,
    ty: ParamTy,
    is_atom: bool,
    origin: ValOrigin,
    flag_def: Option<FlagProducer>,
    rodata_origin: Option<TrackedRodataOrigin>,
    scaled_index: Option<TrackedScaledIndex>,
}

impl HighVal {
    fn plain(
        expr: String,
        ty: ParamTy,
        is_atom: bool,
        origin: ValOrigin,
        flag_def: Option<FlagProducer>,
    ) -> Self {
        Self {
            expr,
            ty,
            is_atom,
            origin,
            flag_def,
            rodata_origin: None,
            scaled_index: None,
        }
    }

    fn as_arg(&self) -> String {
        if self.is_atom {
            self.expr.clone()
        } else {
            format!("({})", self.expr)
        }
    }

    fn pure_val_expr_64(&self) -> Option<String> {
        if let Some(ref si) = self.scaled_index
            && si.scaled.elem_stride == 1
            && si.pure_idx_expr.is_some()
        {
            return si.pure_idx_expr.clone();
        }
        match &self.origin {
            ValOrigin::Param(pi) => Some(format!("p{}", pi)),
            ValOrigin::Const(c) => Some(format!("0x{:x}#64", *c as u64)),
            _ => None,
        }
    }

    fn effective_idx_bound(&self) -> Option<RodataIdxBound> {
        if let Some(ref si) = self.scaled_index
            && si.idx_bound.is_some()
        {
            return si.idx_bound.clone();
        }
        match &self.origin {
            ValOrigin::Param(pi) => Some(RodataIdxBound::Param(*pi)),
            ValOrigin::ZeroExtend {
                from_bits,
                to_bits: 64,
                ..
            } if *from_bits <= 16 => Some(RodataIdxBound::ZeroExtend {
                upper: 1u64 << (*from_bits as u32),
            }),
            _ => None,
        }
    }
}

struct PureEvalResult {
    ty: ParamTy,
    expr: String,
    is_atom: bool,
    origin: ValOrigin,
    flag_def: Option<FlagProducer>,
    rodata_origin: Option<TrackedRodataOrigin>,
    scaled_index: Option<TrackedScaledIndex>,
}

impl PureEvalResult {
    fn new(
        ty: ParamTy,
        expr: String,
        is_atom: bool,
        origin: ValOrigin,
        flag_def: Option<FlagProducer>,
    ) -> Self {
        Self {
            ty,
            expr,
            is_atom,
            origin,
            flag_def,
            rodata_origin: None,
            scaled_index: None,
        }
    }
}

fn dot_recv(s: &str) -> String {
    if !s.starts_with('(') && s.bytes().next().is_some_and(|b| b.is_ascii_digit()) {
        format!("({})", s)
    } else {
        s.to_string()
    }
}

fn coerce_as64(v: &HighVal) -> String {
    match v.ty {
        ParamTy::I64 => v.as_arg(),
        ParamTy::I32 => format!("({}.zeroExtend 64)", dot_recv(&v.as_arg())),
        ParamTy::V128 | ParamTy::Flags => "0#64".to_string(),
    }
}

fn coerce_as32(v: &HighVal) -> String {
    match v.ty {
        ParamTy::I32 => v.as_arg(),
        ParamTy::I64 => {
            if let ValOrigin::ZeroExtend {
                inner,
                from_bits: 32,
                to_bits: 64,
            } = &v.origin
            {
                return inner.clone();
            }
            format!("({}.truncate 32)", dot_recv(&v.as_arg()))
        }
        ParamTy::V128 | ParamTy::Flags => "0#32".to_string(),
    }
}

fn coerce_as128(v: &HighVal) -> String {
    match v.ty {
        ParamTy::V128 => v.as_arg(),
        _ => "0#128".to_string(),
    }
}

fn coerce_as_flags(v: &HighVal) -> String {
    match v.ty {
        ParamTy::Flags => v.as_arg(),
        _ => "PState.ofBits4 0#4".to_string(),
    }
}

fn coerce_to(v: &HighVal, to: ParamTy) -> String {
    match to {
        ParamTy::I64 => coerce_as64(v),
        ParamTy::I32 => coerce_as32(v),
        ParamTy::V128 => coerce_as128(v),
        ParamTy::Flags => coerce_as_flags(v),
    }
}

fn can_fuse_flag(fp: &FlagProducer, cc: CondCode) -> bool {
    match fp {
        FlagProducer::Sub { .. } => matches!(
            cc,
            CondCode::EQ
                | CondCode::NE
                | CondCode::CS
                | CondCode::CC
                | CondCode::HI
                | CondCode::LS
                | CondCode::GE
                | CondCode::LT
                | CondCode::GT
                | CondCode::LE
                | CondCode::MI
                | CondCode::PL
                | CondCode::AL
                | CondCode::NV
        ),
        FlagProducer::Add { .. } | FlagProducer::And { .. } => matches!(
            cc,
            CondCode::EQ
                | CondCode::NE
                | CondCode::MI
                | CondCode::PL
                | CondCode::AL
                | CondCode::NV
        ),
    }
}

fn try_simplify_shifted_origin_range(
    origin: &ValOrigin,
    sub_width: u32,
    bound: u64,
    inclusive: bool,
    bool_ctx: bool,
) -> Option<String> {
    match origin {
        ValOrigin::SubConst { base, width, c } if *width == sub_width => {
            norm::try_simplify_range_shift_ctx(base, *width, *c, bound, inclusive, bool_ctx)
        }
        ValOrigin::AddConst { base, width, c } if *width == sub_width => {
            norm::try_simplify_add_range_shift_ctx(base, *width, *c, bound, inclusive, bool_ctx)
        }
        _ => None,
    }
}

/// Render a fused flag comparison. When `bool_ctx` is true (e.g. inside `whileFuel` `cond : σ → Bool`),
/// inequality comparisons are wrapped in `decide (...)` so the result has type `Bool`.
/// When `bool_ctx` is false (inside `if ... then ... else ...`), native Lean `a < b` / `b ≤ a` syntax is emitted.
fn fmt_fused_flag(fp: &FlagProducer, cc: CondCode, bool_ctx: bool) -> Option<String> {
    if !can_fuse_flag(fp, cc) {
        return None;
    }
    match fp {
        FlagProducer::Sub {
            width,
            lhs,
            rhs,
            lhs_origin,
            rhs_origin,
            lhs_const,
            rhs_const,
        } => {
            let w32 = *width as u32;
            Some(match cc {
                CondCode::EQ | CondCode::NE => {
                    let is_eq = matches!(cc, CondCode::EQ);
                    if let (
                        ValOrigin::IteBool {
                            cond_prop,
                            cond_bool,
                            width: iw,
                            then_val,
                            else_val,
                        },
                        Some(k),
                    ) = (lhs_origin.as_ref(), *rhs_const)
                    {
                        if *iw == w32 {
                            let c = if bool_ctx { cond_bool } else { cond_prop };
                            if let Some(s) =
                                norm::simplify_ite_bool_cmp(c, *iw, *then_val, *else_val, k, is_eq)
                            {
                                return Some(s);
                            }
                        }
                    }
                    if let (
                        Some(k),
                        ValOrigin::IteBool {
                            cond_prop,
                            cond_bool,
                            width: iw,
                            then_val,
                            else_val,
                        },
                    ) = (*lhs_const, rhs_origin.as_ref())
                    {
                        if *iw == w32 {
                            let c = if bool_ctx { cond_bool } else { cond_prop };
                            if let Some(s) =
                                norm::simplify_ite_bool_cmp(c, *iw, *then_val, *else_val, k, is_eq)
                            {
                                return Some(s);
                            }
                        }
                    }
                    if *rhs_const == Some(0) {
                        if let ValOrigin::AddConst {
                            base,
                            width: aw,
                            c,
                        } = lhs_origin.as_ref()
                        {
                            if *aw == w32 {
                                if let Some(s) =
                                    norm::try_simplify_add_zero_cmp(base, *aw, *c, is_eq)
                                {
                                    return Some(s);
                                }
                            }
                        }
                    }
                    if *lhs_const == Some(0) {
                        if let ValOrigin::AddConst {
                            base,
                            width: aw,
                            c,
                        } = rhs_origin.as_ref()
                        {
                            if *aw == w32 {
                                if let Some(s) =
                                    norm::try_simplify_add_zero_cmp(base, *aw, *c, is_eq)
                                {
                                    return Some(s);
                                }
                            }
                        }
                    }
                    if is_eq {
                        format!("{} == {}", lhs, rhs)
                    } else {
                        format!("{} != {}", lhs, rhs)
                    }
                }
                CondCode::CS => {
                    if let Some(bound) = *rhs_const {
                        if let Some(range) = try_simplify_shifted_origin_range(
                            lhs_origin, w32, bound, false, bool_ctx,
                        ) {
                            return Some(norm::negate_lean_guard(&range));
                        }
                    }
                    if let Some(bound) = *lhs_const {
                        if let Some(range) = try_simplify_shifted_origin_range(
                            rhs_origin, w32, bound, true, bool_ctx,
                        ) {
                            return Some(range);
                        }
                    }
                    if bool_ctx {
                        format!("decide ({} ≤ {})", rhs, lhs)
                    } else {
                        format!("{} ≤ {}", rhs, lhs)
                    }
                }
                CondCode::CC => {
                    if let Some(bound) = *rhs_const {
                        if let Some(range) = try_simplify_shifted_origin_range(
                            lhs_origin, w32, bound, false, bool_ctx,
                        ) {
                            return Some(range);
                        }
                    }
                    if bool_ctx {
                        format!("decide ({} < {})", lhs, rhs)
                    } else {
                        format!("{} < {}", lhs, rhs)
                    }
                }
                CondCode::HI => {
                    if let Some(bound) = *rhs_const {
                        if let Some(range) = try_simplify_shifted_origin_range(
                            lhs_origin, w32, bound, true, bool_ctx,
                        ) {
                            return Some(norm::negate_lean_guard(&range));
                        }
                    }
                    if let Some(bound) = *lhs_const {
                        if let Some(range) = try_simplify_shifted_origin_range(
                            rhs_origin, w32, bound, false, bool_ctx,
                        ) {
                            return Some(range);
                        }
                    }
                    if bool_ctx {
                        format!("decide ({} < {})", rhs, lhs)
                    } else {
                        format!("{} < {}", rhs, lhs)
                    }
                }
                CondCode::LS => {
                    if let Some(bound) = *rhs_const {
                        if let Some(range) = try_simplify_shifted_origin_range(
                            lhs_origin, w32, bound, true, bool_ctx,
                        ) {
                            return Some(range);
                        }
                    }
                    if bool_ctx {
                        format!("decide ({} ≤ {})", lhs, rhs)
                    } else {
                        format!("{} ≤ {}", lhs, rhs)
                    }
                }
                CondCode::GE => format!("BitVec.sle {} {}", rhs, lhs),
                CondCode::LT => format!("BitVec.slt {} {}", lhs, rhs),
                CondCode::GT => format!("BitVec.slt {} {}", rhs, lhs),
                CondCode::LE => format!("BitVec.sle {} {}", lhs, rhs),
                CondCode::MI => format!("({} - {}).msb", lhs, rhs),
                CondCode::PL => format!("!({} - {}).msb", lhs, rhs),
                CondCode::AL | CondCode::NV => "true".to_string(),
                _ => return None,
            })
        }
        FlagProducer::And { width, lhs, rhs } => Some(match cc {
            CondCode::EQ => format!("({} &&& {}) == 0#{}", lhs, rhs, width),
            CondCode::NE => format!("({} &&& {}) != 0#{}", lhs, rhs, width),
            CondCode::MI => format!("({} &&& {}).msb", lhs, rhs),
            CondCode::PL => format!("!({} &&& {}).msb", lhs, rhs),
            CondCode::AL | CondCode::NV => "true".to_string(),
            _ => return None,
        }),
        FlagProducer::Add {
            width,
            lhs,
            rhs,
            lhs_const,
            rhs_const,
        } => Some(match cc {
            CondCode::EQ | CondCode::NE => {
                let is_eq = matches!(cc, CondCode::EQ);
                if let Some(c) = *rhs_const {
                    if lhs_const.is_none() {
                        if let Some(s) =
                            norm::try_simplify_add_zero_cmp(lhs, *width as u32, c, is_eq)
                        {
                            return Some(s);
                        }
                    }
                }
                if let Some(c) = *lhs_const {
                    if rhs_const.is_none() {
                        if let Some(s) =
                            norm::try_simplify_add_zero_cmp(rhs, *width as u32, c, is_eq)
                        {
                            return Some(s);
                        }
                    }
                }
                if is_eq {
                    format!("({} + {}) == 0#{}", lhs, rhs, width)
                } else {
                    format!("({} + {}) != 0#{}", lhs, rhs, width)
                }
            }
            CondCode::MI => format!("({} + {}).msb", lhs, rhs),
            CondCode::PL => format!("!({} + {}).msb", lhs, rhs),
            CondCode::AL | CondCode::NV => "true".to_string(),
            _ => return None,
        }),
    }
}

fn cond_var_db(cond: &Cond) -> usize {
    match *cond {
        Cond::Flags(_, idx)
        | Cond::EqZero32(idx)
        | Cond::NeZero32(idx)
        | Cond::EqZero64(idx)
        | Cond::NeZero64(idx)
        | Cond::BitZero64(idx, _)
        | Cond::BitOne64(idx, _) => idx,
    }
}

/// Compute liveness AND flag-fusability for every SSA value in a block.
struct BlockAnalysis {
    live: Vec<bool>,
    /// True iff SSA value `id` is a flag producer whose ONLY uses are fusable condition checks.
    flag_fully_fused: Vec<bool>,
}

fn analyze_block(blk: &BasicBlock) -> BlockAnalysis {
    analyze_block_with_mode(blk, false)
}

fn analyze_block_with_mode(blk: &BasicBlock, monadic_mode: bool) -> BlockAnalysis {
    let p = blk.params.len();
    let mut env_len = p;
    let mut def_op_idx: Vec<Option<usize>> = vec![None; p];
    let mut op_def_ids: Vec<(usize, usize)> = Vec::with_capacity(blk.ops.len());
    let mut last_call_env_len: Option<usize> = None;
    for (oi, op) in blk.ops.iter().enumerate() {
        let start = env_len;
        if matches!(op, Op::Call { .. } | Op::CallIndirect { .. }) {
            last_call_env_len = Some(start);
        }
        let defs = match op {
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
        };
        for _ in 0..defs {
            def_op_idx.push(Some(oi));
        }
        env_len += defs;
        op_def_ids.push((start, defs));
    }

    let mut live = vec![false; env_len];
    let mut non_fusable_use = vec![false; env_len];
    let mut fusable_cond_uses: Vec<Vec<CondCode>> = vec![Vec::new(); env_len];

    if monadic_mode {
        if let Some(prefix_len) = last_call_env_len {
            for id in 0..prefix_len {
                live[id] = true;
            }
        }
    }

    let mark_term_var = |db: usize, live: &mut [bool], non_fusable: &mut [bool]| {
        if db < env_len {
            let id = env_len - 1 - db;
            live[id] = true;
            non_fusable[id] = true;
        }
    };

    match &blk.term {
        Term::Jump { args, .. }
        | Term::Ret(args)
        | Term::TailCall { args, .. }
        | Term::CallNoRet { args, .. } => {
            for &db in args {
                mark_term_var(db, &mut live, &mut non_fusable_use);
            }
        }
        Term::TailCallIndirect { target, args, .. } => {
            mark_term_var(*target, &mut live, &mut non_fusable_use);
            for &db in args {
                mark_term_var(db, &mut live, &mut non_fusable_use);
            }
        }
        Term::CondBr {
            cond,
            t_args,
            f_args,
            ..
        } => {
            let cdb = cond_var_db(cond);
            if cdb < env_len {
                let id = env_len - 1 - cdb;
                live[id] = true;
                if let Cond::Flags(cc, _) = *cond {
                    fusable_cond_uses[id].push(cc);
                } else {
                    non_fusable_use[id] = true;
                }
            }
            for &db in t_args.iter().chain(f_args.iter()) {
                mark_term_var(db, &mut live, &mut non_fusable_use);
            }
        }
        Term::Switch { scrut, cases } => {
            mark_term_var(*scrut, &mut live, &mut non_fusable_use);
            for (_, _, args) in cases {
                for &db in args {
                    mark_term_var(db, &mut live, &mut non_fusable_use);
                }
            }
        }
        Term::Unreachable => {}
    }

    for oi in (0..blk.ops.len()).rev() {
        let (cur_len, defs) = op_def_ids[oi];
        let is_mem_or_live = match &blk.ops[oi] {
            Op::Store { .. }
            | Op::StoreD { .. }
            | Op::StoreQ { .. }
            | Op::StorePair64 { .. }
            | Op::StorePairQ { .. }
            | Op::StoreVecN { .. }
            | Op::StoreAtomic { .. }
            | Op::Load { .. }
            | Op::LoadD { .. }
            | Op::LoadQ { .. }
            | Op::LoadPair64 { .. }
            | Op::LoadPairQ { .. }
            | Op::LoadVecN { .. }
            | Op::LoadAtomic { .. }
            | Op::AtomicRmw { .. }
            | Op::Cas { .. }
            | Op::Stxr { .. }
            | Op::Call { .. }
            | Op::CallIndirect { .. } => true,
            Op::Undef64 => monadic_mode || (0..defs).any(|k| live[cur_len + k]),
            Op::Pure(_, _) => (0..defs).any(|k| live[cur_len + k]),
        };
        if !is_mem_or_live {
            continue;
        }
        let mut mark_use = |db: usize, fusable_cc: Option<CondCode>| {
            if db < cur_len {
                let id = cur_len - 1 - db;
                live[id] = true;
                if let Some(cc) = fusable_cc {
                    fusable_cond_uses[id].push(cc);
                } else {
                    non_fusable_use[id] = true;
                }
            }
        };
        match &blk.ops[oi] {
            Op::Pure(pure_op, args) => match *pure_op {
                PureOp::Csel32(cc)
                | PureOp::Csel64(cc)
                | PureOp::Csinc32(cc)
                | PureOp::Csinc64(cc)
                | PureOp::Csinv32(cc)
                | PureOp::Csinv64(cc)
                | PureOp::Csneg32(cc)
                | PureOp::Csneg64(cc)
                | PureOp::Ccmp32(cc, _)
                | PureOp::Ccmp64(cc, _)
                | PureOp::Ccmn32(cc, _)
                | PureOp::Ccmn64(cc, _) => {
                    if args.len() == 3 {
                        mark_use(args[0], None);
                        mark_use(args[1], None);
                        mark_use(args[2], Some(cc));
                    } else {
                        for &db in args {
                            mark_use(db, None);
                        }
                    }
                }
                _ => {
                    for &db in args {
                        mark_use(db, None);
                    }
                }
            },
            Op::Load { addr, .. }
            | Op::LoadD { addr }
            | Op::LoadQ { addr }
            | Op::LoadPair64 { addr }
            | Op::LoadPairQ { addr }
            | Op::LoadVecN { addr, .. }
            | Op::LoadAtomic { addr, .. } => {
                mark_use(*addr, None);
            }
            Op::Store { addr, val, .. }
            | Op::StoreD { addr, val }
            | Op::StoreQ { addr, val }
            | Op::StoreAtomic { addr, val, .. }
            | Op::AtomicRmw { addr, val, .. }
            | Op::Stxr { addr, val, .. } => {
                mark_use(*addr, None);
                mark_use(*val, None);
            }
            Op::Cas {
                addr, cmp, new_val, ..
            } => {
                mark_use(*addr, None);
                mark_use(*cmp, None);
                mark_use(*new_val, None);
            }
            Op::StorePair64 { addr, val1, val2 } | Op::StorePairQ { addr, val1, val2 } => {
                mark_use(*addr, None);
                mark_use(*val1, None);
                mark_use(*val2, None);
            }
            Op::StoreVecN { addr, vals, .. } => {
                mark_use(*addr, None);
                for &v in vals {
                    mark_use(v, None);
                }
            }
            Op::Call { args, .. } => {
                for &db in args {
                    mark_use(db, None);
                }
            }
            Op::CallIndirect { target, args, .. } => {
                mark_use(*target, None);
                for &db in args {
                    mark_use(db, None);
                }
            }
            Op::Undef64 => {}
        }
    }

    let mut flag_fully_fused = vec![false; env_len];
    for id in 0..env_len {
        if !live[id] || non_fusable_use[id] || fusable_cond_uses[id].is_empty() {
            continue;
        }
        let Some(oi) = def_op_idx[id] else { continue };
        let is_fusable_producer = match &blk.ops[oi] {
            Op::Pure(PureOp::SubFlags32 | PureOp::SubFlags64, _) => fusable_cond_uses[id]
                .iter()
                .all(|&cc| {
                    can_fuse_flag(
                        &FlagProducer::Sub {
                            width: 64,
                            lhs: String::new(),
                            rhs: String::new(),
                            lhs_origin: Box::new(ValOrigin::Other),
                            rhs_origin: Box::new(ValOrigin::Other),
                            lhs_const: None,
                            rhs_const: None,
                        },
                        cc,
                    )
                }),
            Op::Pure(PureOp::AddFlags32 | PureOp::AddFlags64, _) => fusable_cond_uses[id]
                .iter()
                .all(|&cc| {
                    can_fuse_flag(
                        &FlagProducer::Add {
                            width: 64,
                            lhs: String::new(),
                            rhs: String::new(),
                            lhs_const: None,
                            rhs_const: None,
                        },
                        cc,
                    )
                }),
            Op::Pure(PureOp::AndFlags32 | PureOp::AndFlags64, _) => fusable_cond_uses[id]
                .iter()
                .all(|&cc| {
                    can_fuse_flag(
                        &FlagProducer::And {
                            width: 64,
                            lhs: String::new(),
                            rhs: String::new(),
                        },
                        cc,
                    )
                }),
            _ => false,
        };
        if is_fusable_producer {
            flag_fully_fused[id] = true;
        }
    }

    BlockAnalysis {
        live,
        flag_fully_fused,
    }
}

fn lookup_high(env: &[HighVal], db: usize) -> Result<&HighVal> {
    if db >= env.len() {
        bail!("--emit-high: De Bruijn index {} out of range ({})", db, env.len());
    }
    Ok(&env[env.len() - 1 - db])
}

fn expect_args<'a>(op: &PureOp, args: &'a [usize], expected: usize) -> Result<&'a [usize]> {
    if args.len() != expected {
        bail!(
            "--emit-high: op {:?} expected {} args, got {}",
            op,
            expected,
            args.len()
        );
    }
    Ok(args)
}

fn cond_uses_prop_ineq(cond: &Cond, env: &[HighVal]) -> bool {
    match *cond {
        Cond::Flags(cc, idx) => {
            if let Ok(v) = lookup_high(env, idx) {
                if let Some(FlagProducer::Sub { .. }) = &v.flag_def {
                    return matches!(cc, CondCode::CS | CondCode::CC | CondCode::HI | CondCode::LS);
                }
            }
            false
        }
        Cond::EqZero32(idx)
        | Cond::NeZero32(idx)
        | Cond::EqZero64(idx)
        | Cond::NeZero64(idx)
        | Cond::BitZero64(idx, _)
        | Cond::BitOne64(idx, _) => {
            if let Ok(v) = lookup_high(env, idx) {
                if let ValOrigin::IteBool { cond_prop, .. } = &v.origin {
                    return cond_prop.contains('<') || cond_prop.contains('≤');
                }
            }
            false
        }
    }
}

fn ops_use_prop_ineq(blk: &BasicBlock) -> bool {
    blk.ops.iter().any(|op| {
        matches!(
            op,
            Op::Pure(
                PureOp::Csel32(CondCode::CS | CondCode::CC | CondCode::HI | CondCode::LS)
                    | PureOp::Csel64(CondCode::CS | CondCode::CC | CondCode::HI | CondCode::LS)
                    | PureOp::Csinc32(CondCode::CS | CondCode::CC | CondCode::HI | CondCode::LS)
                    | PureOp::Csinc64(CondCode::CS | CondCode::CC | CondCode::HI | CondCode::LS)
                    | PureOp::Csinv32(CondCode::CS | CondCode::CC | CondCode::HI | CondCode::LS)
                    | PureOp::Csinv64(CondCode::CS | CondCode::CC | CondCode::HI | CondCode::LS)
                    | PureOp::Csneg32(CondCode::CS | CondCode::CC | CondCode::HI | CondCode::LS)
                    | PureOp::Csneg64(CondCode::CS | CondCode::CC | CondCode::HI | CondCode::LS),
                _
            )
        )
    })
}

fn emit_high_zero_cmp(v: &HighVal, width: u32, is_eq: bool, bool_ctx: bool) -> String {
    match &v.origin {
        ValOrigin::IteBool {
            cond_prop,
            cond_bool,
            width: iw,
            then_val,
            else_val,
        } if *iw == width => {
            let c = if bool_ctx { cond_bool } else { cond_prop };
            if let Some(s) = norm::simplify_ite_bool_cmp(c, *iw, *then_val, *else_val, 0, is_eq) {
                return s;
            }
        }
        ValOrigin::AddConst { base, width: aw, c } if *aw == width => {
            if let Some(s) = norm::try_simplify_add_zero_cmp(base, *aw, *c, is_eq) {
                return s;
            }
        }
        _ => {}
    }
    let op = if is_eq { "==" } else { "!=" };
    let val_expr = if width == 32 {
        coerce_as32(v)
    } else {
        coerce_as64(v)
    };
    format!("{} {} 0#{}", val_expr, op, width)
}

fn emit_high_cond_expr(cond: &Cond, env: &[HighVal], bool_ctx: bool) -> Result<String> {
    match *cond {
        Cond::Flags(cc, idx) => {
            let v = lookup_high(env, idx)?;
            if let Some(fp) = &v.flag_def {
                if let Some(fused) = fmt_fused_flag(fp, cc, bool_ctx) {
                    return Ok(fused);
                }
            }
            Ok(format!(
                "Arm64.ConditionHolds {} {}",
                fmt_cond(cc),
                coerce_as_flags(v)
            ))
        }
        Cond::EqZero32(idx) => Ok(emit_high_zero_cmp(lookup_high(env, idx)?, 32, true, bool_ctx)),
        Cond::NeZero32(idx) => Ok(emit_high_zero_cmp(lookup_high(env, idx)?, 32, false, bool_ctx)),
        Cond::EqZero64(idx) => Ok(emit_high_zero_cmp(lookup_high(env, idx)?, 64, true, bool_ctx)),
        Cond::NeZero64(idx) => Ok(emit_high_zero_cmp(lookup_high(env, idx)?, 64, false, bool_ctx)),
        Cond::BitZero64(idx, bit) => {
            let v = lookup_high(env, idx)?;
            if let ValOrigin::IteBool {
                cond_prop,
                cond_bool,
                width,
                then_val,
                else_val,
            } = &v.origin
            {
                let b = bit as u32;
                let bt = b < *width && (((*then_val) >> b) & 1) != 0;
                let be = b < *width && (((*else_val) >> b) & 1) != 0;
                let c = if bool_ctx { cond_bool } else { cond_prop };
                return Ok(match (!bt, !be) {
                    (true, true) => "true".to_string(),
                    (false, false) => "false".to_string(),
                    (true, false) => c.clone(),
                    (false, true) => norm::negate_lean_guard(c),
                });
            }
            Ok(format!("!({}.getLsbD {})", dot_recv(&coerce_as64(v)), bit))
        }
        Cond::BitOne64(idx, bit) => {
            let v = lookup_high(env, idx)?;
            if let ValOrigin::IteBool {
                cond_prop,
                cond_bool,
                width,
                then_val,
                else_val,
            } = &v.origin
            {
                let b = bit as u32;
                let bt = b < *width && (((*then_val) >> b) & 1) != 0;
                let be = b < *width && (((*else_val) >> b) & 1) != 0;
                let c = if bool_ctx { cond_bool } else { cond_prop };
                return Ok(match (bt, be) {
                    (true, true) => "true".to_string(),
                    (false, false) => "false".to_string(),
                    (true, false) => c.clone(),
                    (false, true) => norm::negate_lean_guard(c),
                });
            }
            Ok(format!("{}.getLsbD {}", dot_recv(&coerce_as64(v)), bit))
        }
    }
}

fn const_u64_masked(origin: &ValOrigin, width: u32) -> Option<u64> {
    match origin {
        ValOrigin::Const(c) => {
            let mask = if width >= 64 {
                u64::MAX
            } else {
                (1u64 << width) - 1
            };
            Some((*c as u64) & mask)
        }
        _ => None,
    }
}

fn flag_operand_origin(v: &HighVal, env: &[HighVal], width: u32) -> ValOrigin {
    if width == 64 {
        if let ValOrigin::ParamPlusConst(pi, off) = v.origin {
            if let Some(base) = env.get(pi) {
                return ValOrigin::AddConst {
                    base: base.expr.clone(),
                    width: 64,
                    c: off as u64,
                };
            }
        }
    }
    v.origin.clone()
}

fn fmt_alloca_addr_high(slot: usize, off: u64) -> String {
    if off == 0 {
        format!("allocaBase {}", slot)
    } else if off <= i64::MAX as u64 {
        format!("allocaBase {} + {}#64", slot, off)
    } else {
        format!("allocaBase {} + 0x{:x}#64", slot, off)
    }
}

fn fmt_val_ctor_high(ty: ParamTy, name: &str) -> String {
    match ty {
        ParamTy::I32 => format!(".i32 {}", name),
        ParamTy::I64 => format!(".i64 {}", name),
        ParamTy::V128 => format!(".v128 {}", name),
        ParamTy::Flags => format!(".flags {}", name),
    }
}

fn eval_high_pure_op(op: &PureOp, args: &[usize], env: &[HighVal]) -> Result<PureEvalResult> {
    let get = |db: usize| lookup_high(env, db);
    let g64 = |db: usize| -> Result<String> { Ok(coerce_as64(get(db)?)) };
    let g32 = |db: usize| -> Result<String> { Ok(coerce_as32(get(db)?)) };
    let g128 = |db: usize| -> Result<String> { Ok(coerce_as128(get(db)?)) };
    let gfl = |db: usize| -> Result<String> { Ok(coerce_as_flags(get(db)?)) };
    let fuse_flag_arg = |cc: CondCode, db: usize, bool_ctx: bool| -> Result<String> {
        let v = get(db)?;
        if let Some(fp) = &v.flag_def {
            if let Some(fused) = fmt_fused_flag(fp, cc, bool_ctx) {
                return Ok(fused);
            }
        }
        Ok(format!("Arm64.ConditionHolds {} {}", fmt_cond(cc), coerce_as_flags(v)))
    };

    let preserve_64 = |v: &HighVal| PureEvalResult {
        ty: ParamTy::I64,
        expr: coerce_as64(v),
        is_atom: v.is_atom,
        origin: v.origin.clone(),
        flag_def: None,
        rodata_origin: v.rodata_origin.clone(),
        scaled_index: v.scaled_index.clone(),
    };
    let preserve_32 = |v: &HighVal| {
        PureEvalResult::new(ParamTy::I32, coerce_as32(v), v.is_atom, v.origin.clone(), None)
    };

    match *op {
        PureOp::SymAddr(sym, off) => {
            expect_args(op, args, 0)?;
            let addr_expr = format!("symAddr {} + BitVec.ofInt 64 {}", sym, fmt_int(off));
            return Ok(PureEvalResult {
                ty: ParamTy::I64,
                expr: addr_expr.clone(),
                is_atom: false,
                origin: ValOrigin::Other,
                flag_def: None,
                rodata_origin: Some(TrackedRodataOrigin {
                    origin: RodataAddrOrigin::sym_const(sym, off),
                    direct_form: true,
                    pure_addr_expr: Some(addr_expr),
                    pure_idx_expr: None,
                    idx_bound: None,
                }),
                scaled_index: None,
            });
        }
        PureOp::Add64 => {
            let a = expect_args(op, args, 2)?;
            let v0 = get(a[0])?;
            let v1 = get(a[1])?;
            if let (Some(c0), Some(c1)) = (
                const_u64_masked(&v0.origin, 64),
                const_u64_masked(&v1.origin, 64),
            ) {
                let folded = c0.wrapping_add(c1);
                return Ok(PureEvalResult::new(
                    ParamTy::I64,
                    format!("0x{:x}#64", folded),
                    true,
                    ValOrigin::Const(folded as u128),
                    None,
                ));
            }
            if matches!(v1.origin, ValOrigin::Const(0)) {
                return Ok(preserve_64(v0));
            }
            if matches!(v0.origin, ValOrigin::Const(0)) {
                return Ok(preserve_64(v1));
            }
            if let (ValOrigin::AllocaAddr { slot, off }, Some(c)) =
                (&v0.origin, const_u64_masked(&v1.origin, 64))
            {
                let new_off = off.wrapping_add(c);
                return Ok(PureEvalResult::new(
                    ParamTy::I64,
                    fmt_alloca_addr_high(*slot, new_off),
                    false,
                    ValOrigin::AllocaAddr {
                        slot: *slot,
                        off: new_off,
                    },
                    None,
                ));
            }
            if let (Some(c), ValOrigin::AllocaAddr { slot, off }) =
                (const_u64_masked(&v0.origin, 64), &v1.origin)
            {
                let new_off = off.wrapping_add(c);
                return Ok(PureEvalResult::new(
                    ParamTy::I64,
                    fmt_alloca_addr_high(*slot, new_off),
                    false,
                    ValOrigin::AllocaAddr {
                        slot: *slot,
                        off: new_off,
                    },
                    None,
                ));
            }
            let origin = match (&v0.origin, &v1.origin) {
                (ValOrigin::Param(pi), ValOrigin::Const(off)) => {
                    ValOrigin::ParamPlusConst(*pi, *off as usize)
                }
                (ValOrigin::Const(off), ValOrigin::Param(pi)) => {
                    ValOrigin::ParamPlusConst(*pi, *off as usize)
                }
                (ValOrigin::ParamPlusConst(pi, o1), ValOrigin::Const(o2))
                | (ValOrigin::Const(o2), ValOrigin::ParamPlusConst(pi, o1)) => {
                    ValOrigin::ParamPlusConst(*pi, o1.wrapping_add(*o2 as usize))
                }
                (_, ValOrigin::Const(c)) => ValOrigin::AddConst {
                    base: coerce_as64(v0),
                    width: 64,
                    c: *c as u64,
                },
                (ValOrigin::Const(c), _) => ValOrigin::AddConst {
                    base: coerce_as64(v1),
                    width: 64,
                    c: *c as u64,
                },
                _ => ValOrigin::Other,
            };
            let lhs_const = const_u64_masked(&v0.origin, 64).map(|c| c as i64);
            let rhs_const = const_u64_masked(&v1.origin, 64).map(|c| c as i64);
            let lhs_idx = v0.scaled_index.clone().or_else(|| {
                if v0.rodata_origin.is_none() && lhs_const.is_none() {
                    Some(TrackedScaledIndex {
                        scaled: ScaledIndex::unscaled(coerce_as64(v0), 64),
                        pure_idx_expr: v0.pure_val_expr_64(),
                        idx_bound: v0.effective_idx_bound(),
                        direct_shift: true,
                    })
                } else {
                    None
                }
            });
            let rhs_idx = v1.scaled_index.clone().or_else(|| {
                if v1.rodata_origin.is_none() && rhs_const.is_none() {
                    Some(TrackedScaledIndex {
                        scaled: ScaledIndex::unscaled(coerce_as64(v1), 64),
                        pure_idx_expr: v1.pure_val_expr_64(),
                        idx_bound: v1.effective_idx_bound(),
                        direct_shift: true,
                    })
                } else {
                    None
                }
            });
            let rodata_origin = RodataAddrOrigin::combine_add(
                v0.rodata_origin.as_ref().map(|t| &t.origin),
                v1.rodata_origin.as_ref().map(|t| &t.origin),
                lhs_const,
                rhs_const,
                lhs_idx.as_ref().map(|t| &t.scaled),
                rhs_idx.as_ref().map(|t| &t.scaled),
            )
            .map(|origin| match (&v0.rodata_origin, &v1.rodata_origin) {
                (Some(base), None) => {
                    if let Some(delta) = rhs_const {
                        let pure_addr = base
                            .pure_addr_expr
                            .as_ref()
                            .map(|b| format!("({}) + 0x{:x}#64", b, delta as u64));
                        TrackedRodataOrigin {
                            origin,
                            direct_form: false,
                            pure_addr_expr: pure_addr,
                            pure_idx_expr: base.pure_idx_expr.clone(),
                            idx_bound: base.idx_bound.clone(),
                        }
                    } else if let Some(ref idx) = rhs_idx {
                        let direct_form = base.direct_form
                            && matches!(base.origin, RodataAddrOrigin::SymConst { .. })
                            && idx.direct_shift;
                        let pure_addr = base.pure_addr_expr.as_ref().and_then(|b| {
                            idx.pure_idx_expr.as_ref().map(|ie| match idx.scaled.elem_stride {
                                1 => format!("({}) + {}", b, ie),
                                2 => format!("({}) + ({} <<< 1)", b, ie),
                                4 => format!("({}) + ({} <<< 2)", b, ie),
                                8 => format!("({}) + ({} <<< 3)", b, ie),
                                _ => format!("({}) + {}", b, ie),
                            })
                        });
                        TrackedRodataOrigin {
                            origin,
                            direct_form,
                            pure_addr_expr: pure_addr,
                            pure_idx_expr: idx.pure_idx_expr.clone(),
                            idx_bound: idx.idx_bound.clone(),
                        }
                    } else {
                        TrackedRodataOrigin {
                            origin,
                            direct_form: false,
                            pure_addr_expr: None,
                            pure_idx_expr: None,
                            idx_bound: None,
                        }
                    }
                }
                (None, Some(base)) => {
                    if let Some(delta) = lhs_const {
                        let pure_addr = base
                            .pure_addr_expr
                            .as_ref()
                            .map(|b| format!("0x{:x}#64 + ({})", delta as u64, b));
                        TrackedRodataOrigin {
                            origin,
                            direct_form: false,
                            pure_addr_expr: pure_addr,
                            pure_idx_expr: base.pure_idx_expr.clone(),
                            idx_bound: base.idx_bound.clone(),
                        }
                    } else if let Some(ref idx) = lhs_idx {
                        let pure_addr = base.pure_addr_expr.as_ref().and_then(|b| {
                            idx.pure_idx_expr.as_ref().map(|ie| match idx.scaled.elem_stride {
                                1 => format!("{} + ({})", ie, b),
                                2 => format!("({} <<< 1) + ({})", ie, b),
                                4 => format!("({} <<< 2) + ({})", ie, b),
                                8 => format!("({} <<< 3) + ({})", ie, b),
                                _ => format!("{} + ({})", ie, b),
                            })
                        });
                        TrackedRodataOrigin {
                            origin,
                            direct_form: false,
                            pure_addr_expr: pure_addr,
                            pure_idx_expr: idx.pure_idx_expr.clone(),
                            idx_bound: idx.idx_bound.clone(),
                        }
                    } else {
                        TrackedRodataOrigin {
                            origin,
                            direct_form: false,
                            pure_addr_expr: None,
                            pure_idx_expr: None,
                            idx_bound: None,
                        }
                    }
                }
                _ => TrackedRodataOrigin {
                    origin,
                    direct_form: false,
                    pure_addr_expr: None,
                    pure_idx_expr: None,
                    idx_bound: None,
                },
            });
            return Ok(PureEvalResult {
                ty: ParamTy::I64,
                expr: format!("{} + {}", coerce_as64(v0), coerce_as64(v1)),
                is_atom: false,
                origin,
                flag_def: None,
                rodata_origin,
                scaled_index: None,
            });
        }
        PureOp::Sub64 => {
            let a = expect_args(op, args, 2)?;
            if a[0] == a[1] {
                return Ok(PureEvalResult::new(
                    ParamTy::I64,
                    "0x0#64".to_string(),
                    true,
                    ValOrigin::Const(0),
                    None,
                ));
            }
            let v0 = get(a[0])?;
            let v1 = get(a[1])?;
            if let (Some(c0), Some(c1)) = (
                const_u64_masked(&v0.origin, 64),
                const_u64_masked(&v1.origin, 64),
            ) {
                let folded = c0.wrapping_sub(c1);
                return Ok(PureEvalResult::new(
                    ParamTy::I64,
                    format!("0x{:x}#64", folded),
                    true,
                    ValOrigin::Const(folded as u128),
                    None,
                ));
            }
            if matches!(v1.origin, ValOrigin::Const(0)) {
                return Ok(preserve_64(v0));
            }
            if let (ValOrigin::AllocaAddr { slot, off }, Some(c)) =
                (&v0.origin, const_u64_masked(&v1.origin, 64))
            {
                let new_off = off.wrapping_sub(c);
                return Ok(PureEvalResult::new(
                    ParamTy::I64,
                    fmt_alloca_addr_high(*slot, new_off),
                    false,
                    ValOrigin::AllocaAddr {
                        slot: *slot,
                        off: new_off,
                    },
                    None,
                ));
            }
            let origin = if let Some(c) = const_u64_masked(&v1.origin, 64) {
                ValOrigin::SubConst {
                    base: coerce_as64(v0),
                    width: 64,
                    c,
                }
            } else {
                ValOrigin::Other
            };
            let rodata_origin = match (&v0.rodata_origin, const_u64_masked(&v1.origin, 64)) {
                (Some(base), Some(c)) => base.origin.sub_const(c as i64).map(|origin| {
                    let pure_addr = base
                        .pure_addr_expr
                        .as_ref()
                        .map(|b| format!("({}) - 0x{:x}#64", b, c));
                    TrackedRodataOrigin {
                        origin,
                        direct_form: false,
                        pure_addr_expr: pure_addr,
                        pure_idx_expr: base.pure_idx_expr.clone(),
                        idx_bound: base.idx_bound.clone(),
                    }
                }),
                _ => None,
            };
            return Ok(PureEvalResult {
                ty: ParamTy::I64,
                expr: format!("{} - {}", coerce_as64(v0), coerce_as64(v1)),
                is_atom: false,
                origin,
                flag_def: None,
                rodata_origin,
                scaled_index: None,
            });
        }
        PureOp::Add32 => {
            let a = expect_args(op, args, 2)?;
            let v0 = get(a[0])?;
            let v1 = get(a[1])?;
            if let (Some(c0), Some(c1)) = (
                const_u64_masked(&v0.origin, 32),
                const_u64_masked(&v1.origin, 32),
            ) {
                let folded = (c0 as u32).wrapping_add(c1 as u32);
                return Ok(PureEvalResult::new(
                    ParamTy::I32,
                    format!("0x{:x}#32", folded),
                    true,
                    ValOrigin::Const(folded as u128),
                    None,
                ));
            }
            if matches!(v1.origin, ValOrigin::Const(0)) {
                return Ok(preserve_32(v0));
            }
            if matches!(v0.origin, ValOrigin::Const(0)) {
                return Ok(preserve_32(v1));
            }
            let origin = if let Some(c) = const_u64_masked(&v1.origin, 32) {
                ValOrigin::AddConst {
                    base: coerce_as32(v0),
                    width: 32,
                    c,
                }
            } else if let Some(c) = const_u64_masked(&v0.origin, 32) {
                ValOrigin::AddConst {
                    base: coerce_as32(v1),
                    width: 32,
                    c,
                }
            } else {
                ValOrigin::Other
            };
            return Ok(PureEvalResult::new(
                ParamTy::I32,
                format!("{} + {}", coerce_as32(v0), coerce_as32(v1)),
                false,
                origin,
                None,
            ));
        }
        PureOp::Sub32 => {
            let a = expect_args(op, args, 2)?;
            if a[0] == a[1] {
                return Ok(PureEvalResult::new(
                    ParamTy::I32,
                    "0x0#32".to_string(),
                    true,
                    ValOrigin::Const(0),
                    None,
                ));
            }
            let v0 = get(a[0])?;
            let v1 = get(a[1])?;
            if let (Some(c0), Some(c1)) = (
                const_u64_masked(&v0.origin, 32),
                const_u64_masked(&v1.origin, 32),
            ) {
                let folded = (c0 as u32).wrapping_sub(c1 as u32);
                return Ok(PureEvalResult::new(
                    ParamTy::I32,
                    format!("0x{:x}#32", folded),
                    true,
                    ValOrigin::Const(folded as u128),
                    None,
                ));
            }
            if matches!(v1.origin, ValOrigin::Const(0)) {
                return Ok(preserve_32(v0));
            }
            let origin = if let Some(c) = const_u64_masked(&v1.origin, 32) {
                ValOrigin::SubConst {
                    base: coerce_as32(v0),
                    width: 32,
                    c,
                }
            } else {
                ValOrigin::Other
            };
            return Ok(PureEvalResult::new(
                ParamTy::I32,
                format!("{} - {}", coerce_as32(v0), coerce_as32(v1)),
                false,
                origin,
                None,
            ));
        }
        PureOp::Or64 => {
            let a = expect_args(op, args, 2)?;
            let v0 = get(a[0])?;
            let v1 = get(a[1])?;
            if let (Some(c0), Some(c1)) = (
                const_u64_masked(&v0.origin, 64),
                const_u64_masked(&v1.origin, 64),
            ) {
                let folded = c0 | c1;
                return Ok(PureEvalResult::new(
                    ParamTy::I64,
                    format!("0x{:x}#64", folded),
                    true,
                    ValOrigin::Const(folded as u128),
                    None,
                ));
            }
            if a[0] == a[1] || matches!(v1.origin, ValOrigin::Const(0)) {
                return Ok(preserve_64(v0));
            }
            if matches!(v0.origin, ValOrigin::Const(0)) {
                return Ok(preserve_64(v1));
            }
            if const_u64_masked(&v0.origin, 64) == Some(u64::MAX)
                || const_u64_masked(&v1.origin, 64) == Some(u64::MAX)
            {
                return Ok(PureEvalResult::new(
                    ParamTy::I64,
                    "0xffffffffffffffff#64".to_string(),
                    true,
                    ValOrigin::Const(u64::MAX as u128),
                    None,
                ));
            }
            return Ok(PureEvalResult::new(
                ParamTy::I64,
                format!("{} ||| {}", coerce_as64(v0), coerce_as64(v1)),
                false,
                ValOrigin::Other,
                None,
            ));
        }
        PureOp::Or32 => {
            let a = expect_args(op, args, 2)?;
            let v0 = get(a[0])?;
            let v1 = get(a[1])?;
            if let (Some(c0), Some(c1)) = (
                const_u64_masked(&v0.origin, 32),
                const_u64_masked(&v1.origin, 32),
            ) {
                let folded = (c0 as u32) | (c1 as u32);
                return Ok(PureEvalResult::new(
                    ParamTy::I32,
                    format!("0x{:x}#32", folded),
                    true,
                    ValOrigin::Const(folded as u128),
                    None,
                ));
            }
            if a[0] == a[1] || matches!(v1.origin, ValOrigin::Const(0)) {
                return Ok(preserve_32(v0));
            }
            if matches!(v0.origin, ValOrigin::Const(0)) {
                return Ok(preserve_32(v1));
            }
            if const_u64_masked(&v0.origin, 32) == Some(u32::MAX as u64)
                || const_u64_masked(&v1.origin, 32) == Some(u32::MAX as u64)
            {
                return Ok(PureEvalResult::new(
                    ParamTy::I32,
                    "0xffffffff#32".to_string(),
                    true,
                    ValOrigin::Const(u32::MAX as u128),
                    None,
                ));
            }
            return Ok(PureEvalResult::new(
                ParamTy::I32,
                format!("{} ||| {}", coerce_as32(v0), coerce_as32(v1)),
                false,
                ValOrigin::Other,
                None,
            ));
        }
        PureOp::Xor64 => {
            let a = expect_args(op, args, 2)?;
            if a[0] == a[1] {
                return Ok(PureEvalResult::new(
                    ParamTy::I64,
                    "0x0#64".to_string(),
                    true,
                    ValOrigin::Const(0),
                    None,
                ));
            }
            let v0 = get(a[0])?;
            let v1 = get(a[1])?;
            if let (Some(c0), Some(c1)) = (
                const_u64_masked(&v0.origin, 64),
                const_u64_masked(&v1.origin, 64),
            ) {
                let folded = c0 ^ c1;
                return Ok(PureEvalResult::new(
                    ParamTy::I64,
                    format!("0x{:x}#64", folded),
                    true,
                    ValOrigin::Const(folded as u128),
                    None,
                ));
            }
            if matches!(v0.origin, ValOrigin::Const(0)) {
                return Ok(preserve_64(v1));
            }
            if matches!(v1.origin, ValOrigin::Const(0)) {
                return Ok(preserve_64(v0));
            }
            return Ok(PureEvalResult::new(
                ParamTy::I64,
                format!("{} ^^^ {}", coerce_as64(v0), coerce_as64(v1)),
                false,
                ValOrigin::Other,
                None,
            ));
        }
        PureOp::Xor32 => {
            let a = expect_args(op, args, 2)?;
            if a[0] == a[1] {
                return Ok(PureEvalResult::new(
                    ParamTy::I32,
                    "0x0#32".to_string(),
                    true,
                    ValOrigin::Const(0),
                    None,
                ));
            }
            let v0 = get(a[0])?;
            let v1 = get(a[1])?;
            if let (Some(c0), Some(c1)) = (
                const_u64_masked(&v0.origin, 32),
                const_u64_masked(&v1.origin, 32),
            ) {
                let folded = (c0 as u32) ^ (c1 as u32);
                return Ok(PureEvalResult::new(
                    ParamTy::I32,
                    format!("0x{:x}#32", folded),
                    true,
                    ValOrigin::Const(folded as u128),
                    None,
                ));
            }
            if matches!(v0.origin, ValOrigin::Const(0)) {
                return Ok(preserve_32(v1));
            }
            if matches!(v1.origin, ValOrigin::Const(0)) {
                return Ok(preserve_32(v0));
            }
            return Ok(PureEvalResult::new(
                ParamTy::I32,
                format!("{} ^^^ {}", coerce_as32(v0), coerce_as32(v1)),
                false,
                ValOrigin::Other,
                None,
            ));
        }
        PureOp::And64 => {
            let a = expect_args(op, args, 2)?;
            let v0 = get(a[0])?;
            let v1 = get(a[1])?;
            if let (Some(c0), Some(c1)) = (
                const_u64_masked(&v0.origin, 64),
                const_u64_masked(&v1.origin, 64),
            ) {
                let folded = c0 & c1;
                return Ok(PureEvalResult::new(
                    ParamTy::I64,
                    format!("0x{:x}#64", folded),
                    true,
                    ValOrigin::Const(folded as u128),
                    None,
                ));
            }
            if matches!(v0.origin, ValOrigin::Const(0)) || matches!(v1.origin, ValOrigin::Const(0)) {
                return Ok(PureEvalResult::new(
                    ParamTy::I64,
                    "0x0#64".to_string(),
                    true,
                    ValOrigin::Const(0),
                    None,
                ));
            }
            if a[0] == a[1] || const_u64_masked(&v1.origin, 64) == Some(u64::MAX) {
                return Ok(preserve_64(v0));
            }
            if const_u64_masked(&v0.origin, 64) == Some(u64::MAX) {
                return Ok(preserve_64(v1));
            }
            if let (
                ValOrigin::ZeroExtend {
                    from_bits,
                    to_bits: 64,
                    ..
                },
                Some(mask),
            ) = (&v0.origin, const_u64_masked(&v1.origin, 64))
            {
                let low_mask = (1u64 << (*from_bits as u32)) - 1;
                if (mask & low_mask) == low_mask {
                    return Ok(preserve_64(v0));
                }
            }
            if let (
                Some(mask),
                ValOrigin::ZeroExtend {
                    from_bits,
                    to_bits: 64,
                    ..
                },
            ) = (const_u64_masked(&v0.origin, 64), &v1.origin)
            {
                let low_mask = (1u64 << (*from_bits as u32)) - 1;
                if (mask & low_mask) == low_mask {
                    return Ok(preserve_64(v1));
                }
            }
            let expr = format!("{} &&& {}", coerce_as64(v0), coerce_as64(v1));
            let scaled_index = if let Some(m) = const_u64_masked(&v1.origin, 64)
                && m < u64::MAX
            {
                let pure_idx_expr = v0.pure_val_expr_64().map(|l| format!("({} &&& 0x{:x}#64)", l, m));
                Some(TrackedScaledIndex {
                    scaled: ScaledIndex::unscaled(expr.clone(), 64),
                    pure_idx_expr,
                    idx_bound: Some(RodataIdxBound::AndRight { upper: m + 1 }),
                    direct_shift: true,
                })
            } else if let Some(m) = const_u64_masked(&v0.origin, 64)
                && m < u64::MAX
            {
                let pure_idx_expr = v1.pure_val_expr_64().map(|r| format!("(0x{:x}#64 &&& {})", m, r));
                Some(TrackedScaledIndex {
                    scaled: ScaledIndex::unscaled(expr.clone(), 64),
                    pure_idx_expr,
                    idx_bound: Some(RodataIdxBound::AndLeft { upper: m + 1 }),
                    direct_shift: true,
                })
            } else {
                None
            };
            return Ok(PureEvalResult {
                ty: ParamTy::I64,
                expr,
                is_atom: false,
                origin: ValOrigin::Other,
                flag_def: None,
                rodata_origin: None,
                scaled_index,
            });
        }
        PureOp::And32 => {
            let a = expect_args(op, args, 2)?;
            let v0 = get(a[0])?;
            let v1 = get(a[1])?;
            if let (Some(c0), Some(c1)) = (
                const_u64_masked(&v0.origin, 32),
                const_u64_masked(&v1.origin, 32),
            ) {
                let folded = (c0 as u32) & (c1 as u32);
                return Ok(PureEvalResult::new(
                    ParamTy::I32,
                    format!("0x{:x}#32", folded),
                    true,
                    ValOrigin::Const(folded as u128),
                    None,
                ));
            }
            if matches!(v0.origin, ValOrigin::Const(0)) || matches!(v1.origin, ValOrigin::Const(0)) {
                return Ok(PureEvalResult::new(
                    ParamTy::I32,
                    "0x0#32".to_string(),
                    true,
                    ValOrigin::Const(0),
                    None,
                ));
            }
            if a[0] == a[1] || const_u64_masked(&v1.origin, 32) == Some(u32::MAX as u64) {
                return Ok(preserve_32(v0));
            }
            if const_u64_masked(&v0.origin, 32) == Some(u32::MAX as u64) {
                return Ok(preserve_32(v1));
            }
            return Ok(PureEvalResult::new(
                ParamTy::I32,
                format!("{} &&& {}", coerce_as32(v0), coerce_as32(v1)),
                false,
                ValOrigin::Other,
                None,
            ));
        }
        PureOp::Mul64 => {
            let a = expect_args(op, args, 2)?;
            let v0 = get(a[0])?;
            let v1 = get(a[1])?;
            if matches!(v0.origin, ValOrigin::Const(0)) || matches!(v1.origin, ValOrigin::Const(0)) {
                return Ok(PureEvalResult::new(
                    ParamTy::I64,
                    "0x0#64".to_string(),
                    true,
                    ValOrigin::Const(0),
                    None,
                ));
            }
            if const_u64_masked(&v1.origin, 64) == Some(1) {
                return Ok(preserve_64(v0));
            }
            if const_u64_masked(&v0.origin, 64) == Some(1) {
                return Ok(preserve_64(v1));
            }
            return Ok(PureEvalResult::new(
                ParamTy::I64,
                format!("{} * {}", coerce_as64(v0), coerce_as64(v1)),
                false,
                ValOrigin::Other,
                None,
            ));
        }
        PureOp::Mul32 => {
            let a = expect_args(op, args, 2)?;
            let v0 = get(a[0])?;
            let v1 = get(a[1])?;
            if matches!(v0.origin, ValOrigin::Const(0)) || matches!(v1.origin, ValOrigin::Const(0)) {
                return Ok(PureEvalResult::new(
                    ParamTy::I32,
                    "0x0#32".to_string(),
                    true,
                    ValOrigin::Const(0),
                    None,
                ));
            }
            if const_u64_masked(&v1.origin, 32) == Some(1) {
                return Ok(preserve_32(v0));
            }
            if const_u64_masked(&v0.origin, 32) == Some(1) {
                return Ok(preserve_32(v1));
            }
            return Ok(PureEvalResult::new(
                ParamTy::I32,
                format!("{} * {}", coerce_as32(v0), coerce_as32(v1)),
                false,
                ValOrigin::Other,
                None,
            ));
        }
        PureOp::Udiv64 => {
            let a = expect_args(op, args, 2)?;
            let v0 = get(a[0])?;
            let v1 = get(a[1])?;
            if const_u64_masked(&v1.origin, 64) == Some(1) {
                return Ok(preserve_64(v0));
            }
            let (x, y) = (coerce_as64(v0), coerce_as64(v1));
            return Ok(PureEvalResult::new(
                ParamTy::I64,
                format!("if {} == 0#64 then 0#64 else {} / {}", y, x, y),
                false,
                ValOrigin::Other,
                None,
            ));
        }
        PureOp::Udiv32 => {
            let a = expect_args(op, args, 2)?;
            let v0 = get(a[0])?;
            let v1 = get(a[1])?;
            if const_u64_masked(&v1.origin, 32) == Some(1) {
                return Ok(preserve_32(v0));
            }
            let (x, y) = (coerce_as32(v0), coerce_as32(v1));
            return Ok(PureEvalResult::new(
                ParamTy::I32,
                format!("if {} == 0#32 then 0#32 else {} / {}", y, x, y),
                false,
                ValOrigin::Other,
                None,
            ));
        }
        PureOp::Shl64Imm(n) => {
            let a = expect_args(op, args, 1)?;
            let v0 = get(a[0])?;
            let shift = (n % 64) as u8;
            if shift == 0 {
                return Ok(preserve_64(v0));
            }
            let scaled_index = if shift <= 3 {
                v0.scaled_index
                    .as_ref()
                    .and_then(|si| {
                        si.scaled.with_shift(shift).map(|scaled| TrackedScaledIndex {
                            scaled,
                            pure_idx_expr: si.pure_idx_expr.clone(),
                            idx_bound: si.idx_bound.clone(),
                            direct_shift: si.direct_shift && si.scaled.elem_stride == 1,
                        })
                    })
                    .or_else(|| {
                        ScaledIndex::from_shift_const(coerce_as64(v0), 64, shift).map(|scaled| {
                            TrackedScaledIndex {
                                scaled,
                                pure_idx_expr: v0.pure_val_expr_64(),
                                idx_bound: v0.effective_idx_bound(),
                                direct_shift: true,
                            }
                        })
                    })
            } else {
                None
            };
            return Ok(PureEvalResult {
                ty: ParamTy::I64,
                expr: format!("{} <<< {}", coerce_as64(v0), shift),
                is_atom: false,
                origin: ValOrigin::Other,
                flag_def: None,
                rodata_origin: None,
                scaled_index,
            });
        }
        PureOp::Lsr64Imm(n) => {
            let a = expect_args(op, args, 1)?;
            let v0 = get(a[0])?;
            let shift = n % 64;
            if shift == 0 {
                return Ok(preserve_64(v0));
            }
            let expr = format!("{} >>> {}", coerce_as64(v0), shift);
            let scaled_index = if shift >= 48 {
                let pure_idx_expr = v0.pure_val_expr_64().map(|l| format!("({} >>> {})", l, shift));
                Some(TrackedScaledIndex {
                    scaled: ScaledIndex::unscaled(expr.clone(), 64),
                    pure_idx_expr,
                    idx_bound: Some(RodataIdxBound::Ushr {
                        upper: 1u64 << (64 - shift),
                    }),
                    direct_shift: true,
                })
            } else {
                None
            };
            return Ok(PureEvalResult {
                ty: ParamTy::I64,
                expr,
                is_atom: false,
                origin: ValOrigin::Other,
                flag_def: None,
                rodata_origin: None,
                scaled_index,
            });
        }
        PureOp::Asr64Imm(n) => {
            let a = expect_args(op, args, 1)?;
            let v0 = get(a[0])?;
            let shift = n % 64;
            if shift == 0 {
                return Ok(preserve_64(v0));
            }
            return Ok(PureEvalResult::new(
                ParamTy::I64,
                format!("BitVec.sshiftRight {} {}", coerce_as64(v0), shift),
                false,
                ValOrigin::Other,
                None,
            ));
        }
        PureOp::Shl32Imm(n) => {
            let a = expect_args(op, args, 1)?;
            let v0 = get(a[0])?;
            let shift = n % 32;
            if shift == 0 {
                return Ok(preserve_32(v0));
            }
            return Ok(PureEvalResult::new(
                ParamTy::I32,
                format!("{} <<< {}", coerce_as32(v0), shift),
                false,
                ValOrigin::Other,
                None,
            ));
        }
        PureOp::Lsr32Imm(n) => {
            let a = expect_args(op, args, 1)?;
            let v0 = get(a[0])?;
            let shift = n % 32;
            if shift == 0 {
                return Ok(preserve_32(v0));
            }
            return Ok(PureEvalResult::new(
                ParamTy::I32,
                format!("{} >>> {}", coerce_as32(v0), shift),
                false,
                ValOrigin::Other,
                None,
            ));
        }
        PureOp::Asr32Imm(n) => {
            let a = expect_args(op, args, 1)?;
            let v0 = get(a[0])?;
            let shift = n % 32;
            if shift == 0 {
                return Ok(preserve_32(v0));
            }
            return Ok(PureEvalResult::new(
                ParamTy::I32,
                format!("BitVec.sshiftRight {} {}", coerce_as32(v0), shift),
                false,
                ValOrigin::Other,
                None,
            ));
        }
        PureOp::Shl64 => {
            let a = expect_args(op, args, 2)?;
            let v0 = get(a[0])?;
            let v1 = get(a[1])?;
            if let Some(c) = const_u64_masked(&v1.origin, 64) {
                let shift = (c % 64) as u8;
                if shift == 0 {
                    return Ok(preserve_64(v0));
                }
                let scaled_index = if shift <= 3 {
                    v0.scaled_index
                        .as_ref()
                        .and_then(|si| {
                            si.scaled.with_shift(shift).map(|scaled| TrackedScaledIndex {
                                scaled,
                                pure_idx_expr: si.pure_idx_expr.clone(),
                                idx_bound: si.idx_bound.clone(),
                                direct_shift: false,
                            })
                        })
                        .or_else(|| {
                            ScaledIndex::from_shift_const(coerce_as64(v0), 64, shift).map(
                                |scaled| TrackedScaledIndex {
                                    scaled,
                                    pure_idx_expr: v0.pure_val_expr_64(),
                                    idx_bound: v0.effective_idx_bound(),
                                    direct_shift: false,
                                },
                            )
                        })
                } else {
                    None
                };
                return Ok(PureEvalResult {
                    ty: ParamTy::I64,
                    expr: format!("{} <<< ({}.toNat % 64)", coerce_as64(v0), coerce_as64(v1)),
                    is_atom: false,
                    origin: ValOrigin::Other,
                    flag_def: None,
                    rodata_origin: None,
                    scaled_index,
                });
            }
            return Ok(PureEvalResult::new(
                ParamTy::I64,
                format!("{} <<< ({}.toNat % 64)", coerce_as64(v0), coerce_as64(v1)),
                false,
                ValOrigin::Other,
                None,
            ));
        }
        PureOp::Lsr64 => {
            let a = expect_args(op, args, 2)?;
            let v0 = get(a[0])?;
            let v1 = get(a[1])?;
            if let Some(c) = const_u64_masked(&v1.origin, 64) {
                if c % 64 == 0 {
                    return Ok(preserve_64(v0));
                }
            }
            return Ok(PureEvalResult::new(
                ParamTy::I64,
                format!("{} >>> ({}.toNat % 64)", coerce_as64(v0), coerce_as64(v1)),
                false,
                ValOrigin::Other,
                None,
            ));
        }
        PureOp::Shl32 => {
            let a = expect_args(op, args, 2)?;
            let v0 = get(a[0])?;
            let v1 = get(a[1])?;
            if let Some(c) = const_u64_masked(&v1.origin, 32) {
                if c % 32 == 0 {
                    return Ok(preserve_32(v0));
                }
            }
            return Ok(PureEvalResult::new(
                ParamTy::I32,
                format!("{} <<< ({}.toNat % 32)", coerce_as32(v0), coerce_as32(v1)),
                false,
                ValOrigin::Other,
                None,
            ));
        }
        PureOp::Lsr32 => {
            let a = expect_args(op, args, 2)?;
            let v0 = get(a[0])?;
            let v1 = get(a[1])?;
            if let Some(c) = const_u64_masked(&v1.origin, 32) {
                if c % 32 == 0 {
                    return Ok(preserve_32(v0));
                }
            }
            return Ok(PureEvalResult::new(
                ParamTy::I32,
                format!("{} >>> ({}.toNat % 32)", coerce_as32(v0), coerce_as32(v1)),
                false,
                ValOrigin::Other,
                None,
            ));
        }
        _ => {}
    }

    let (ty, expr, is_atom, origin, flag_def) = match *op {
        PureOp::Const32(v) => {
            expect_args(op, args, 0)?;
            (
                ParamTy::I32,
                format!("0x{:x}#32", v),
                true,
                ValOrigin::Const(v as u128),
                None,
            )
        }
        PureOp::Const64(v) => {
            expect_args(op, args, 0)?;
            (
                ParamTy::I64,
                format!("0x{:x}#64", v),
                true,
                ValOrigin::Const(v as u128),
                None,
            )
        }
        PureOp::Const128(v) => {
            expect_args(op, args, 0)?;
            (
                ParamTy::V128,
                format!("0x{:x}#128", v),
                true,
                ValOrigin::Const(v),
                None,
            )
        }
        PureOp::AllocaAddr(slot, off) => {
            expect_args(op, args, 0)?;
            let off_u64 = off as u64;
            (
                ParamTy::I64,
                fmt_alloca_addr_high(slot, off_u64),
                false,
                ValOrigin::AllocaAddr { slot, off: off_u64 },
                None,
            )
        }

        // Width conversions with cast folding:
        //   (x.zeroExtend 64).truncate 32 -> x
        //   (b.zeroExtend 32).zeroExtend 64 -> b.zeroExtend 64
        PureOp::Zext32to64 => {
            let a = expect_args(op, args, 1)?;
            let v0 = get(a[0])?;
            if let Some(c) = const_u64_masked(&v0.origin, 32) {
                (
                    ParamTy::I64,
                    format!("0x{:x}#64", c),
                    true,
                    ValOrigin::Const(c as u128),
                    None,
                )
            } else if let ValOrigin::ZeroExtend {
                inner,
                from_bits,
                to_bits: 32,
            } = &v0.origin
            {
                if *from_bits <= 32 {
                    (
                        ParamTy::I64,
                        format!("{}.zeroExtend 64", dot_recv(inner)),
                        false,
                        ValOrigin::ZeroExtend {
                            inner: inner.clone(),
                            from_bits: *from_bits,
                            to_bits: 64,
                        },
                        None,
                    )
                } else {
                    let s32 = coerce_as32(v0);
                    (
                        ParamTy::I64,
                        format!("{}.zeroExtend 64", dot_recv(&s32)),
                        false,
                        ValOrigin::ZeroExtend {
                            inner: s32,
                            from_bits: 32,
                            to_bits: 64,
                        },
                        None,
                    )
                }
            } else if let ValOrigin::IteBool {
                cond_prop,
                cond_bool,
                width: 32,
                then_val,
                else_val,
            } = &v0.origin
            {
                let s32 = coerce_as32(v0);
                (
                    ParamTy::I64,
                    format!("{}.zeroExtend 64", dot_recv(&s32)),
                    false,
                    ValOrigin::IteBool {
                        cond_prop: cond_prop.clone(),
                        cond_bool: cond_bool.clone(),
                        width: 64,
                        then_val: *then_val & 0xffff_ffff,
                        else_val: *else_val & 0xffff_ffff,
                    },
                    None,
                )
            } else {
                let s32 = coerce_as32(v0);
                (
                    ParamTy::I64,
                    format!("{}.zeroExtend 64", dot_recv(&s32)),
                    false,
                    ValOrigin::ZeroExtend {
                        inner: s32,
                        from_bits: 32,
                        to_bits: 64,
                    },
                    None,
                )
            }
        }
        PureOp::Trunc64to32 => {
            let a = expect_args(op, args, 1)?;
            let v0 = get(a[0])?;
            if let Some(c) = const_u64_masked(&v0.origin, 32) {
                (
                    ParamTy::I32,
                    format!("0x{:x}#32", c),
                    true,
                    ValOrigin::Const(c as u128),
                    None,
                )
            } else if let ValOrigin::ZeroExtend {
                inner,
                from_bits: 32,
                to_bits: 64,
            } = &v0.origin
            {
                (ParamTy::I32, inner.clone(), true, ValOrigin::Other, None)
            } else if let ValOrigin::ZeroExtend {
                inner,
                from_bits,
                to_bits: 64,
            } = &v0.origin
            {
                if *from_bits < 32 {
                    (
                        ParamTy::I32,
                        format!("{}.zeroExtend 32", dot_recv(inner)),
                        false,
                        ValOrigin::ZeroExtend {
                            inner: inner.clone(),
                            from_bits: *from_bits,
                            to_bits: 32,
                        },
                        None,
                    )
                } else {
                    (
                        ParamTy::I32,
                        format!("{}.truncate 32", dot_recv(&coerce_as64(v0))),
                        false,
                        ValOrigin::Other,
                        None,
                    )
                }
            } else {
                (
                    ParamTy::I32,
                    format!("{}.truncate 32", dot_recv(&coerce_as64(v0))),
                    false,
                    ValOrigin::Other,
                    None,
                )
            }
        }
        PureOp::Sext32to64 => {
            let a = expect_args(op, args, 1)?;
            (
                ParamTy::I64,
                format!("{}.signExtend 64", dot_recv(&g32(a[0])?)),
                false,
                ValOrigin::Other,
                None,
            )
        }
        PureOp::Zext8to32 => {
            let a = expect_args(op, args, 1)?;
            let v0 = get(a[0])?;
            if let Some(c) = const_u64_masked(&v0.origin, 8) {
                (
                    ParamTy::I32,
                    format!("0x{:x}#32", c),
                    true,
                    ValOrigin::Const(c as u128),
                    None,
                )
            } else if let ValOrigin::ZeroExtend {
                inner,
                from_bits: 8,
                to_bits: 32,
            } = &v0.origin
            {
                (
                    ParamTy::I32,
                    format!("{}.zeroExtend 32", dot_recv(inner)),
                    false,
                    v0.origin.clone(),
                    None,
                )
            } else {
                let inner = format!("({}.truncate 8)", dot_recv(&coerce_as32(v0)));
                (
                    ParamTy::I32,
                    format!("{}.zeroExtend 32", inner),
                    false,
                    ValOrigin::ZeroExtend {
                        inner,
                        from_bits: 8,
                        to_bits: 32,
                    },
                    None,
                )
            }
        }
        PureOp::Zext16to32 => {
            let a = expect_args(op, args, 1)?;
            let v0 = get(a[0])?;
            if let Some(c) = const_u64_masked(&v0.origin, 16) {
                (
                    ParamTy::I32,
                    format!("0x{:x}#32", c),
                    true,
                    ValOrigin::Const(c as u128),
                    None,
                )
            } else if let ValOrigin::ZeroExtend {
                inner,
                from_bits,
                to_bits: 32,
            } = &v0.origin
            {
                if *from_bits <= 16 {
                    (
                        ParamTy::I32,
                        format!("{}.zeroExtend 32", dot_recv(inner)),
                        false,
                        v0.origin.clone(),
                        None,
                    )
                } else {
                    let inner = format!("({}.truncate 16)", dot_recv(&coerce_as32(v0)));
                    (
                        ParamTy::I32,
                        format!("{}.zeroExtend 32", inner),
                        false,
                        ValOrigin::ZeroExtend {
                            inner,
                            from_bits: 16,
                            to_bits: 32,
                        },
                        None,
                    )
                }
            } else {
                let inner = format!("({}.truncate 16)", dot_recv(&coerce_as32(v0)));
                (
                    ParamTy::I32,
                    format!("{}.zeroExtend 32", inner),
                    false,
                    ValOrigin::ZeroExtend {
                        inner,
                        from_bits: 16,
                        to_bits: 32,
                    },
                    None,
                )
            }
        }
        PureOp::Sext8to32 => {
            let a = expect_args(op, args, 1)?;
            (
                ParamTy::I32,
                format!("({}.truncate 8).signExtend 32", dot_recv(&g32(a[0])?)),
                false,
                ValOrigin::Other,
                None,
            )
        }
        PureOp::Sext16to32 => {
            let a = expect_args(op, args, 1)?;
            (
                ParamTy::I32,
                format!("({}.truncate 16).signExtend 32", dot_recv(&g32(a[0])?)),
                false,
                ValOrigin::Other,
                None,
            )
        }
        PureOp::Zext8to64 => {
            let a = expect_args(op, args, 1)?;
            let v0 = get(a[0])?;
            if let Some(c) = const_u64_masked(&v0.origin, 8) {
                (
                    ParamTy::I64,
                    format!("0x{:x}#64", c),
                    true,
                    ValOrigin::Const(c as u128),
                    None,
                )
            } else if let ValOrigin::ZeroExtend {
                inner,
                from_bits: 8,
                to_bits: 64,
            } = &v0.origin
            {
                (
                    ParamTy::I64,
                    format!("{}.zeroExtend 64", dot_recv(inner)),
                    false,
                    v0.origin.clone(),
                    None,
                )
            } else {
                let inner = format!("({}.truncate 8)", dot_recv(&coerce_as64(v0)));
                (
                    ParamTy::I64,
                    format!("{}.zeroExtend 64", inner),
                    false,
                    ValOrigin::ZeroExtend {
                        inner,
                        from_bits: 8,
                        to_bits: 64,
                    },
                    None,
                )
            }
        }
        PureOp::Zext16to64 => {
            let a = expect_args(op, args, 1)?;
            let v0 = get(a[0])?;
            if let Some(c) = const_u64_masked(&v0.origin, 16) {
                (
                    ParamTy::I64,
                    format!("0x{:x}#64", c),
                    true,
                    ValOrigin::Const(c as u128),
                    None,
                )
            } else if let ValOrigin::ZeroExtend {
                inner,
                from_bits,
                to_bits: 64,
            } = &v0.origin
            {
                if *from_bits <= 16 {
                    (
                        ParamTy::I64,
                        format!("{}.zeroExtend 64", dot_recv(inner)),
                        false,
                        v0.origin.clone(),
                        None,
                    )
                } else {
                    let inner = format!("({}.truncate 16)", dot_recv(&coerce_as64(v0)));
                    (
                        ParamTy::I64,
                        format!("{}.zeroExtend 64", inner),
                        false,
                        ValOrigin::ZeroExtend {
                            inner,
                            from_bits: 16,
                            to_bits: 64,
                        },
                        None,
                    )
                }
            } else {
                let inner = format!("({}.truncate 16)", dot_recv(&coerce_as64(v0)));
                (
                    ParamTy::I64,
                    format!("{}.zeroExtend 64", inner),
                    false,
                    ValOrigin::ZeroExtend {
                        inner,
                        from_bits: 16,
                        to_bits: 64,
                    },
                    None,
                )
            }
        }
        PureOp::Sext8to64 => {
            let a = expect_args(op, args, 1)?;
            (
                ParamTy::I64,
                format!("({}.truncate 8).signExtend 64", dot_recv(&g64(a[0])?)),
                false,
                ValOrigin::Other,
                None,
            )
        }
        PureOp::Sext16to64 => {
            let a = expect_args(op, args, 1)?;
            (
                ParamTy::I64,
                format!("({}.truncate 16).signExtend 64", dot_recv(&g64(a[0])?)),
                false,
                ValOrigin::Other,
                None,
            )
        }

        // Flag producers (recorded for fusion!)
        PureOp::SubFlags64 => {
            let a = expect_args(op, args, 2)?;
            let v0 = get(a[0])?;
            let v1 = get(a[1])?;
            let lhs = coerce_as64(v0);
            let rhs = coerce_as64(v1);
            let expr = format!("subPState {} {}", lhs, rhs);
            (
                ParamTy::Flags,
                expr,
                false,
                ValOrigin::Other,
                Some(FlagProducer::Sub {
                    width: 64,
                    lhs,
                    rhs,
                    lhs_origin: Box::new(flag_operand_origin(v0, env, 64)),
                    rhs_origin: Box::new(flag_operand_origin(v1, env, 64)),
                    lhs_const: const_u64_masked(&v0.origin, 64),
                    rhs_const: const_u64_masked(&v1.origin, 64),
                }),
            )
        }
        PureOp::SubFlags32 => {
            let a = expect_args(op, args, 2)?;
            let v0 = get(a[0])?;
            let v1 = get(a[1])?;
            let lhs = coerce_as32(v0);
            let rhs = coerce_as32(v1);
            let expr = format!("subPState {} {}", lhs, rhs);
            (
                ParamTy::Flags,
                expr,
                false,
                ValOrigin::Other,
                Some(FlagProducer::Sub {
                    width: 32,
                    lhs,
                    rhs,
                    lhs_origin: Box::new(flag_operand_origin(v0, env, 32)),
                    rhs_origin: Box::new(flag_operand_origin(v1, env, 32)),
                    lhs_const: const_u64_masked(&v0.origin, 32),
                    rhs_const: const_u64_masked(&v1.origin, 32),
                }),
            )
        }
        PureOp::AddFlags64 => {
            let a = expect_args(op, args, 2)?;
            let v0 = get(a[0])?;
            let v1 = get(a[1])?;
            let lhs = coerce_as64(v0);
            let rhs = coerce_as64(v1);
            let expr = format!("addPState {} {}", lhs, rhs);
            (
                ParamTy::Flags,
                expr,
                false,
                ValOrigin::Other,
                Some(FlagProducer::Add {
                    width: 64,
                    lhs,
                    rhs,
                    lhs_const: const_u64_masked(&v0.origin, 64),
                    rhs_const: const_u64_masked(&v1.origin, 64),
                }),
            )
        }
        PureOp::AddFlags32 => {
            let a = expect_args(op, args, 2)?;
            let v0 = get(a[0])?;
            let v1 = get(a[1])?;
            let lhs = coerce_as32(v0);
            let rhs = coerce_as32(v1);
            let expr = format!("addPState {} {}", lhs, rhs);
            (
                ParamTy::Flags,
                expr,
                false,
                ValOrigin::Other,
                Some(FlagProducer::Add {
                    width: 32,
                    lhs,
                    rhs,
                    lhs_const: const_u64_masked(&v0.origin, 32),
                    rhs_const: const_u64_masked(&v1.origin, 32),
                }),
            )
        }
        PureOp::AndFlags64 => {
            let a = expect_args(op, args, 2)?;
            let lhs = g64(a[0])?;
            let rhs = g64(a[1])?;
            let expr = format!("logicalPState ({} &&& {})", lhs, rhs);
            (
                ParamTy::Flags,
                expr,
                false,
                ValOrigin::Other,
                Some(FlagProducer::And {
                    width: 64,
                    lhs,
                    rhs,
                }),
            )
        }
        PureOp::AndFlags32 => {
            let a = expect_args(op, args, 2)?;
            let lhs = g32(a[0])?;
            let rhs = g32(a[1])?;
            let expr = format!("logicalPState ({} &&& {})", lhs, rhs);
            (
                ParamTy::Flags,
                expr,
                false,
                ValOrigin::Other,
                Some(FlagProducer::And {
                    width: 32,
                    lhs,
                    rhs,
                }),
            )
        }

        // Flag consumers (fused inline!)
        PureOp::Csel64(cc) => {
            let a = expect_args(op, args, 3)?;
            let v0 = get(a[0])?;
            let v1 = get(a[1])?;
            let cond_prop = fuse_flag_arg(cc, a[2], false)?;
            let cond_bool = fuse_flag_arg(cc, a[2], true)?;
            let origin = match (
                const_u64_masked(&v0.origin, 64),
                const_u64_masked(&v1.origin, 64),
            ) {
                (Some(tv), Some(ev)) => ValOrigin::IteBool {
                    cond_prop: cond_prop.clone(),
                    cond_bool,
                    width: 64,
                    then_val: tv,
                    else_val: ev,
                },
                _ => ValOrigin::Other,
            };
            (
                ParamTy::I64,
                format!("if {} then {} else {}", cond_prop, coerce_as64(v0), coerce_as64(v1)),
                false,
                origin,
                None,
            )
        }
        PureOp::Csel32(cc) => {
            let a = expect_args(op, args, 3)?;
            let v0 = get(a[0])?;
            let v1 = get(a[1])?;
            let cond_prop = fuse_flag_arg(cc, a[2], false)?;
            let cond_bool = fuse_flag_arg(cc, a[2], true)?;
            let origin = match (
                const_u64_masked(&v0.origin, 32),
                const_u64_masked(&v1.origin, 32),
            ) {
                (Some(tv), Some(ev)) => ValOrigin::IteBool {
                    cond_prop: cond_prop.clone(),
                    cond_bool,
                    width: 32,
                    then_val: tv,
                    else_val: ev,
                },
                _ => ValOrigin::Other,
            };
            (
                ParamTy::I32,
                format!("if {} then {} else {}", cond_prop, coerce_as32(v0), coerce_as32(v1)),
                false,
                origin,
                None,
            )
        }
        PureOp::Csinc64(cc) => {
            let a = expect_args(op, args, 3)?;
            let v0 = get(a[0])?;
            let v1 = get(a[1])?;
            let cond_prop = fuse_flag_arg(cc, a[2], false)?;
            let cond_bool = fuse_flag_arg(cc, a[2], true)?;
            let ev_const = const_u64_masked(&v1.origin, 64).map(|ev| ev.wrapping_add(1));
            let else_expr = match ev_const {
                Some(ev1) => format!("0x{:x}#64", ev1),
                None => format!("{} + 1#64", coerce_as64(v1)),
            };
            let origin = match (const_u64_masked(&v0.origin, 64), ev_const) {
                (Some(tv), Some(ev1)) => ValOrigin::IteBool {
                    cond_prop: cond_prop.clone(),
                    cond_bool,
                    width: 64,
                    then_val: tv,
                    else_val: ev1,
                },
                _ => ValOrigin::Other,
            };
            (
                ParamTy::I64,
                format!("if {} then {} else {}", cond_prop, coerce_as64(v0), else_expr),
                false,
                origin,
                None,
            )
        }
        PureOp::Csinc32(cc) => {
            let a = expect_args(op, args, 3)?;
            let v0 = get(a[0])?;
            let v1 = get(a[1])?;
            let cond_prop = fuse_flag_arg(cc, a[2], false)?;
            let cond_bool = fuse_flag_arg(cc, a[2], true)?;
            let ev_const = const_u64_masked(&v1.origin, 32)
                .map(|ev| ev.wrapping_add(1) & 0xffff_ffff);
            let else_expr = match ev_const {
                Some(ev1) => format!("0x{:x}#32", ev1),
                None => format!("{} + 1#32", coerce_as32(v1)),
            };
            let origin = match (const_u64_masked(&v0.origin, 32), ev_const) {
                (Some(tv), Some(ev1)) => ValOrigin::IteBool {
                    cond_prop: cond_prop.clone(),
                    cond_bool,
                    width: 32,
                    then_val: tv,
                    else_val: ev1,
                },
                _ => ValOrigin::Other,
            };
            (
                ParamTy::I32,
                format!("if {} then {} else {}", cond_prop, coerce_as32(v0), else_expr),
                false,
                origin,
                None,
            )
        }
        PureOp::Csinv64(cc) => {
            let a = expect_args(op, args, 3)?;
            let v0 = get(a[0])?;
            let v1 = get(a[1])?;
            let cond_prop = fuse_flag_arg(cc, a[2], false)?;
            let cond_bool = fuse_flag_arg(cc, a[2], true)?;
            let ev_const = const_u64_masked(&v1.origin, 64).map(|ev| !ev);
            let else_expr = match ev_const {
                Some(ev1) => format!("0x{:x}#64", ev1),
                None => format!("~~~{}", coerce_as64(v1)),
            };
            let origin = match (const_u64_masked(&v0.origin, 64), ev_const) {
                (Some(tv), Some(ev1)) => ValOrigin::IteBool {
                    cond_prop: cond_prop.clone(),
                    cond_bool,
                    width: 64,
                    then_val: tv,
                    else_val: ev1,
                },
                _ => ValOrigin::Other,
            };
            (
                ParamTy::I64,
                format!("if {} then {} else {}", cond_prop, coerce_as64(v0), else_expr),
                false,
                origin,
                None,
            )
        }
        PureOp::Csinv32(cc) => {
            let a = expect_args(op, args, 3)?;
            let v0 = get(a[0])?;
            let v1 = get(a[1])?;
            let cond_prop = fuse_flag_arg(cc, a[2], false)?;
            let cond_bool = fuse_flag_arg(cc, a[2], true)?;
            let ev_const = const_u64_masked(&v1.origin, 32).map(|ev| (!ev) & 0xffff_ffff);
            let else_expr = match ev_const {
                Some(ev1) => format!("0x{:x}#32", ev1),
                None => format!("~~~{}", coerce_as32(v1)),
            };
            let origin = match (const_u64_masked(&v0.origin, 32), ev_const) {
                (Some(tv), Some(ev1)) => ValOrigin::IteBool {
                    cond_prop: cond_prop.clone(),
                    cond_bool,
                    width: 32,
                    then_val: tv,
                    else_val: ev1,
                },
                _ => ValOrigin::Other,
            };
            (
                ParamTy::I32,
                format!("if {} then {} else {}", cond_prop, coerce_as32(v0), else_expr),
                false,
                origin,
                None,
            )
        }
        PureOp::Csneg64(cc) => {
            let a = expect_args(op, args, 3)?;
            let v0 = get(a[0])?;
            let v1 = get(a[1])?;
            let cond_prop = fuse_flag_arg(cc, a[2], false)?;
            let cond_bool = fuse_flag_arg(cc, a[2], true)?;
            let ev_const = const_u64_masked(&v1.origin, 64).map(|ev| 0u64.wrapping_sub(ev));
            let else_expr = match ev_const {
                Some(ev1) => format!("0x{:x}#64", ev1),
                None => format!("0#64 - {}", coerce_as64(v1)),
            };
            let origin = match (const_u64_masked(&v0.origin, 64), ev_const) {
                (Some(tv), Some(ev1)) => ValOrigin::IteBool {
                    cond_prop: cond_prop.clone(),
                    cond_bool,
                    width: 64,
                    then_val: tv,
                    else_val: ev1,
                },
                _ => ValOrigin::Other,
            };
            (
                ParamTy::I64,
                format!("if {} then {} else {}", cond_prop, coerce_as64(v0), else_expr),
                false,
                origin,
                None,
            )
        }
        PureOp::Csneg32(cc) => {
            let a = expect_args(op, args, 3)?;
            let v0 = get(a[0])?;
            let v1 = get(a[1])?;
            let cond_prop = fuse_flag_arg(cc, a[2], false)?;
            let cond_bool = fuse_flag_arg(cc, a[2], true)?;
            let ev_const = const_u64_masked(&v1.origin, 32)
                .map(|ev| 0u64.wrapping_sub(ev) & 0xffff_ffff);
            let else_expr = match ev_const {
                Some(ev1) => format!("0x{:x}#32", ev1),
                None => format!("0#32 - {}", coerce_as32(v1)),
            };
            let origin = match (const_u64_masked(&v0.origin, 32), ev_const) {
                (Some(tv), Some(ev1)) => ValOrigin::IteBool {
                    cond_prop: cond_prop.clone(),
                    cond_bool,
                    width: 32,
                    then_val: tv,
                    else_val: ev1,
                },
                _ => ValOrigin::Other,
            };
            (
                ParamTy::I32,
                format!("if {} then {} else {}", cond_prop, coerce_as32(v0), else_expr),
                false,
                origin,
                None,
            )
        }
        PureOp::Ccmp64(cc, nzcv) => {
            let a = expect_args(op, args, 3)?;
            (
                ParamTy::Flags,
                format!(
                    "if {} then subPState {} {} else PState.ofBits4 {}#4",
                    fuse_flag_arg(cc, a[2], false)?,
                    g64(a[0])?,
                    g64(a[1])?,
                    nzcv
                ),
                false,
                ValOrigin::Other,
                None,
            )
        }
        PureOp::Ccmp32(cc, nzcv) => {
            let a = expect_args(op, args, 3)?;
            (
                ParamTy::Flags,
                format!(
                    "if {} then subPState {} {} else PState.ofBits4 {}#4",
                    fuse_flag_arg(cc, a[2], false)?,
                    g32(a[0])?,
                    g32(a[1])?,
                    nzcv
                ),
                false,
                ValOrigin::Other,
                None,
            )
        }
        PureOp::Ccmn64(cc, nzcv) => {
            let a = expect_args(op, args, 3)?;
            (
                ParamTy::Flags,
                format!(
                    "if {} then addPState {} {} else PState.ofBits4 {}#4",
                    fuse_flag_arg(cc, a[2], false)?,
                    g64(a[0])?,
                    g64(a[1])?,
                    nzcv
                ),
                false,
                ValOrigin::Other,
                None,
            )
        }
        PureOp::Ccmn32(cc, nzcv) => {
            let a = expect_args(op, args, 3)?;
            (
                ParamTy::Flags,
                format!(
                    "if {} then addPState {} {} else PState.ofBits4 {}#4",
                    fuse_flag_arg(cc, a[2], false)?,
                    g32(a[0])?,
                    g32(a[1])?,
                    nzcv
                ),
                false,
                ValOrigin::Other,
                None,
            )
        }

        // Remaining ALU / bitfield / SIMD ops (exact parity with pure_emit)
        PureOp::Adc64 => {
            let a = expect_args(op, args, 3)?;
            (ParamTy::I64, format!("adcVal {} {} ({}).c", g64(a[0])?, g64(a[1])?, gfl(a[2])?), false, ValOrigin::Other, None)
        }
        PureOp::Adc32 => {
            let a = expect_args(op, args, 3)?;
            (ParamTy::I32, format!("adcVal {} {} ({}).c", g32(a[0])?, g32(a[1])?, gfl(a[2])?), false, ValOrigin::Other, None)
        }
        PureOp::Sbc64 => {
            let a = expect_args(op, args, 3)?;
            (ParamTy::I64, format!("sbcVal {} {} ({}).c", g64(a[0])?, g64(a[1])?, gfl(a[2])?), false, ValOrigin::Other, None)
        }
        PureOp::Sbc32 => {
            let a = expect_args(op, args, 3)?;
            (ParamTy::I32, format!("sbcVal {} {} ({}).c", g32(a[0])?, g32(a[1])?, gfl(a[2])?), false, ValOrigin::Other, None)
        }
        PureOp::AdcFlags64 => {
            let a = expect_args(op, args, 3)?;
            (ParamTy::Flags, format!("adcPState {} {} ({}).c", g64(a[0])?, g64(a[1])?, gfl(a[2])?), false, ValOrigin::Other, None)
        }
        PureOp::AdcFlags32 => {
            let a = expect_args(op, args, 3)?;
            (ParamTy::Flags, format!("adcPState {} {} ({}).c", g32(a[0])?, g32(a[1])?, gfl(a[2])?), false, ValOrigin::Other, None)
        }
        PureOp::SbcFlags64 => {
            let a = expect_args(op, args, 3)?;
            (ParamTy::Flags, format!("sbcPState {} {} ({}).c", g64(a[0])?, g64(a[1])?, gfl(a[2])?), false, ValOrigin::Other, None)
        }
        PureOp::SbcFlags32 => {
            let a = expect_args(op, args, 3)?;
            (ParamTy::Flags, format!("sbcPState {} {} ({}).c", g32(a[0])?, g32(a[1])?, gfl(a[2])?), false, ValOrigin::Other, None)
        }
        PureOp::Sdiv64 => {
            let a = expect_args(op, args, 2)?;
            let (x, y) = (g64(a[0])?, g64(a[1])?);
            (ParamTy::I64, format!("if {} == 0#64 then 0#64 else BitVec.sdiv {} {}", y, x, y), false, ValOrigin::Other, None)
        }
        PureOp::Sdiv32 => {
            let a = expect_args(op, args, 2)?;
            let (x, y) = (g32(a[0])?, g32(a[1])?);
            (ParamTy::I32, format!("if {} == 0#32 then 0#32 else BitVec.sdiv {} {}", y, x, y), false, ValOrigin::Other, None)
        }
        PureOp::Bic64 => {
            let a = expect_args(op, args, 2)?;
            (ParamTy::I64, format!("{} &&& ~~~{}", g64(a[0])?, g64(a[1])?), false, ValOrigin::Other, None)
        }
        PureOp::Bic32 => {
            let a = expect_args(op, args, 2)?;
            (ParamTy::I32, format!("{} &&& ~~~{}", g32(a[0])?, g32(a[1])?), false, ValOrigin::Other, None)
        }
        PureOp::Orn64 => {
            let a = expect_args(op, args, 2)?;
            (ParamTy::I64, format!("{} ||| ~~~{}", g64(a[0])?, g64(a[1])?), false, ValOrigin::Other, None)
        }
        PureOp::Orn32 => {
            let a = expect_args(op, args, 2)?;
            (ParamTy::I32, format!("{} ||| ~~~{}", g32(a[0])?, g32(a[1])?), false, ValOrigin::Other, None)
        }
        PureOp::Eon64 => {
            let a = expect_args(op, args, 2)?;
            (ParamTy::I64, format!("{} ^^^ ~~~{}", g64(a[0])?, g64(a[1])?), false, ValOrigin::Other, None)
        }
        PureOp::Eon32 => {
            let a = expect_args(op, args, 2)?;
            (ParamTy::I32, format!("{} ^^^ ~~~{}", g32(a[0])?, g32(a[1])?), false, ValOrigin::Other, None)
        }
        PureOp::Not64 => {
            let a = expect_args(op, args, 1)?;
            (ParamTy::I64, format!("~~~{}", g64(a[0])?), false, ValOrigin::Other, None)
        }
        PureOp::Not32 => {
            let a = expect_args(op, args, 1)?;
            (ParamTy::I32, format!("~~~{}", g32(a[0])?), false, ValOrigin::Other, None)
        }
        PureOp::Asr64 => {
            let a = expect_args(op, args, 2)?;
            (ParamTy::I64, format!("BitVec.sshiftRight {} ({}.toNat % 64)", g64(a[0])?, dot_recv(&g64(a[1])?)), false, ValOrigin::Other, None)
        }
        PureOp::Ror64 => {
            let a = expect_args(op, args, 2)?;
            (ParamTy::I64, format!("BitVec.rotateRight {} ({}.toNat % 64)", g64(a[0])?, dot_recv(&g64(a[1])?)), false, ValOrigin::Other, None)
        }
        PureOp::Asr32 => {
            let a = expect_args(op, args, 2)?;
            (ParamTy::I32, format!("BitVec.sshiftRight {} ({}.toNat % 32)", g32(a[0])?, dot_recv(&g32(a[1])?)), false, ValOrigin::Other, None)
        }
        PureOp::Ror32 => {
            let a = expect_args(op, args, 2)?;
            (ParamTy::I32, format!("BitVec.rotateRight {} ({}.toNat % 32)", g32(a[0])?, dot_recv(&g32(a[1])?)), false, ValOrigin::Other, None)
        }
        PureOp::Rbit64 => {
            let a = expect_args(op, args, 1)?;
            (ParamTy::I64, format!("Arm64.reverseBits {}", g64(a[0])?), false, ValOrigin::Other, None)
        }
        PureOp::Rbit32 => {
            let a = expect_args(op, args, 1)?;
            (ParamTy::I32, format!("Arm64.reverseBits {}", g32(a[0])?), false, ValOrigin::Other, None)
        }
        PureOp::Clz64 => {
            let a = expect_args(op, args, 1)?;
            (ParamTy::I64, format!("BitVec.ofNat 64 (Arm64.countLeadingZeros {})", g64(a[0])?), false, ValOrigin::Other, None)
        }
        PureOp::Cls64 => {
            let a = expect_args(op, args, 1)?;
            (ParamTy::I64, format!("BitVec.ofNat 64 (Arm64.countLeadingSigns {})", g64(a[0])?), false, ValOrigin::Other, None)
        }
        PureOp::Clz32 => {
            let a = expect_args(op, args, 1)?;
            (ParamTy::I32, format!("BitVec.ofNat 32 (Arm64.countLeadingZeros {})", g32(a[0])?), false, ValOrigin::Other, None)
        }
        PureOp::Cls32 => {
            let a = expect_args(op, args, 1)?;
            (ParamTy::I32, format!("BitVec.ofNat 32 (Arm64.countLeadingSigns {})", g32(a[0])?), false, ValOrigin::Other, None)
        }
        PureOp::Rev64 => {
            let a = expect_args(op, args, 1)?;
            (ParamTy::I64, format!("Arm64.rev64 {}", g64(a[0])?), false, ValOrigin::Other, None)
        }
        PureOp::Rev16_64 => {
            let a = expect_args(op, args, 1)?;
            (ParamTy::I64, format!("Arm64.rev16_64 {}", g64(a[0])?), false, ValOrigin::Other, None)
        }
        PureOp::Rev32_64 => {
            let a = expect_args(op, args, 1)?;
            (ParamTy::I64, format!("Arm64.rev32_64 {}", g64(a[0])?), false, ValOrigin::Other, None)
        }
        PureOp::Rev32 => {
            let a = expect_args(op, args, 1)?;
            (ParamTy::I32, format!("(Arm64.rev32_64 ({}.zeroExtend 64)).truncate 32", dot_recv(&g32(a[0])?)), false, ValOrigin::Other, None)
        }
        PureOp::Rev16_32 => {
            let a = expect_args(op, args, 1)?;
            (ParamTy::I32, format!("(Arm64.rev16_64 ({}.zeroExtend 64)).truncate 32", dot_recv(&g32(a[0])?)), false, ValOrigin::Other, None)
        }
        PureOp::Madd64 => {
            let a = expect_args(op, args, 3)?;
            (ParamTy::I64, format!("{} + {} * {}", g64(a[2])?, g64(a[0])?, g64(a[1])?), false, ValOrigin::Other, None)
        }
        PureOp::Msub64 => {
            let a = expect_args(op, args, 3)?;
            (ParamTy::I64, format!("{} - {} * {}", g64(a[2])?, g64(a[0])?, g64(a[1])?), false, ValOrigin::Other, None)
        }
        PureOp::Madd32 => {
            let a = expect_args(op, args, 3)?;
            (ParamTy::I32, format!("{} + {} * {}", g32(a[2])?, g32(a[0])?, g32(a[1])?), false, ValOrigin::Other, None)
        }
        PureOp::Msub32 => {
            let a = expect_args(op, args, 3)?;
            (ParamTy::I32, format!("{} - {} * {}", g32(a[2])?, g32(a[0])?, g32(a[1])?), false, ValOrigin::Other, None)
        }
        PureOp::Umaddl => {
            let a = expect_args(op, args, 3)?;
            (ParamTy::I64, format!("{} + {}.zeroExtend 64 * {}.zeroExtend 64", g64(a[2])?, dot_recv(&g32(a[0])?), dot_recv(&g32(a[1])?)), false, ValOrigin::Other, None)
        }
        PureOp::Umsubl => {
            let a = expect_args(op, args, 3)?;
            (ParamTy::I64, format!("{} - {}.zeroExtend 64 * {}.zeroExtend 64", g64(a[2])?, dot_recv(&g32(a[0])?), dot_recv(&g32(a[1])?)), false, ValOrigin::Other, None)
        }
        PureOp::Smaddl => {
            let a = expect_args(op, args, 3)?;
            (ParamTy::I64, format!("{} + {}.signExtend 64 * {}.signExtend 64", g64(a[2])?, dot_recv(&g32(a[0])?), dot_recv(&g32(a[1])?)), false, ValOrigin::Other, None)
        }
        PureOp::Smsubl => {
            let a = expect_args(op, args, 3)?;
            (ParamTy::I64, format!("{} - {}.signExtend 64 * {}.signExtend 64", g64(a[2])?, dot_recv(&g32(a[0])?), dot_recv(&g32(a[1])?)), false, ValOrigin::Other, None)
        }
        PureOp::Umulh => {
            let a = expect_args(op, args, 2)?;
            (ParamTy::I64, format!("(({}.zeroExtend 128 * {}.zeroExtend 128) >>> 64).truncate 64", dot_recv(&g64(a[0])?), dot_recv(&g64(a[1])?)), false, ValOrigin::Other, None)
        }
        PureOp::Smulh => {
            let a = expect_args(op, args, 2)?;
            (ParamTy::I64, format!("(({}.signExtend 128 * {}.signExtend 128) >>> 64).truncate 64", dot_recv(&g64(a[0])?), dot_recv(&g64(a[1])?)), false, ValOrigin::Other, None)
        }
        PureOp::Ubfm64(immr, imms) => {
            let a = expect_args(op, args, 1)?;
            (ParamTy::I64, format!("Arm64.evalBitfield .W64 .UBFM 0#64 {} {} {}", g64(a[0])?, immr, imms), false, ValOrigin::Other, None)
        }
        PureOp::Ubfm32(immr, imms) => {
            let a = expect_args(op, args, 1)?;
            (ParamTy::I32, format!("(Arm64.evalBitfield .W32 .UBFM 0#64 ({}.zeroExtend 64) {} {}).truncate 32", dot_recv(&g32(a[0])?), immr, imms), false, ValOrigin::Other, None)
        }
        PureOp::Sbfm64(immr, imms) => {
            let a = expect_args(op, args, 1)?;
            let src = g64(a[0])?;
            if let Some(simplified) = norm::try_simplify_sbfm64(&src, immr, imms) {
                (ParamTy::I64, simplified, false, ValOrigin::Other, None)
            } else {
                (
                    ParamTy::I64,
                    format!("Arm64.evalBitfield .W64 .SBFM 0#64 {} {} {}", src, immr, imms),
                    false,
                    ValOrigin::Other,
                    None,
                )
            }
        }
        PureOp::Sbfm32(immr, imms) => {
            let a = expect_args(op, args, 1)?;
            (ParamTy::I32, format!("(Arm64.evalBitfield .W32 .SBFM 0#64 ({}.zeroExtend 64) {} {}).truncate 32", dot_recv(&g32(a[0])?), immr, imms), false, ValOrigin::Other, None)
        }
        PureOp::Bfm64(immr, imms) => {
            let a = expect_args(op, args, 2)?;
            let dst = g64(a[0])?;
            let src = g64(a[1])?;
            let r = (immr as usize) % 64;
            let s = (imms as usize) % 64;
            let expr = if s < r {
                // `BFI`: insert low `s + 1` bits of `src` at bit position `64 - r`.
                let width = s + 1;
                let shift = 64 - r;
                let lo_mask: u64 = if width == 64 {
                    u64::MAX
                } else {
                    (1u64 << width) - 1
                };
                let dst_keep: u64 = !(lo_mask.wrapping_shl(shift as u32));
                format!(
                    "({} &&& 0x{:x}#64) ||| (({} &&& 0x{:x}#64) <<< {})",
                    dst, dst_keep, src, lo_mask, shift
                )
            } else {
                // `BFXIL`: extract `s - r + 1` bits from `src` starting at bit `r` into low bits of `dst`.
                let width = s - r + 1;
                let lo_mask: u64 = if width == 64 {
                    u64::MAX
                } else {
                    (1u64 << width) - 1
                };
                let dst_keep: u64 = !lo_mask;
                if r == 0 {
                    format!(
                        "({} &&& 0x{:x}#64) ||| ({} &&& 0x{:x}#64)",
                        dst, dst_keep, src, lo_mask
                    )
                } else {
                    format!(
                        "({} &&& 0x{:x}#64) ||| (({} >>> {}) &&& 0x{:x}#64)",
                        dst, dst_keep, src, r, lo_mask
                    )
                }
            };
            (ParamTy::I64, expr, false, ValOrigin::Other, None)
        }
        PureOp::Bfm32(immr, imms) => {
            let a = expect_args(op, args, 2)?;
            (ParamTy::I32, format!("(Arm64.evalBitfield .W32 .BFM ({}.zeroExtend 64) ({}.zeroExtend 64) {} {}).truncate 32", dot_recv(&g32(a[0])?), dot_recv(&g32(a[1])?), immr, imms), false, ValOrigin::Other, None)
        }
        PureOp::Extr64(lsb) => {
            let a = expect_args(op, args, 2)?;
            (ParamTy::I64, format!("(({} ++ {}) >>> {}).truncate 64", g64(a[0])?, g64(a[1])?, lsb % 64), false, ValOrigin::Other, None)
        }
        PureOp::Extr32(lsb) => {
            let a = expect_args(op, args, 2)?;
            (ParamTy::I32, format!("(({} ++ {}) >>> {}).truncate 32", g32(a[0])?, g32(a[1])?, lsb % 32), false, ValOrigin::Other, None)
        }
        PureOp::Dup8b => {
            let a = expect_args(op, args, 1)?;
            (ParamTy::V128, format!("evalDup8b {}", g32(a[0])?), false, ValOrigin::Other, None)
        }
        PureOp::Cmeq8b => {
            let a = expect_args(op, args, 2)?;
            (ParamTy::V128, format!("evalCmeq8b {} {}", g128(a[0])?, g128(a[1])?), false, ValOrigin::Other, None)
        }
        PureOp::CmltZero8b => {
            let a = expect_args(op, args, 1)?;
            (ParamTy::V128, format!("evalCmltZero8b {}", g128(a[0])?), false, ValOrigin::Other, None)
        }
        PureOp::Umaxv8b => {
            let a = expect_args(op, args, 1)?;
            (ParamTy::V128, format!("evalUmaxv8b {}", g128(a[0])?), false, ValOrigin::Other, None)
        }
        PureOp::Fmov64FromD => {
            let a = expect_args(op, args, 1)?;
            (ParamTy::I64, format!("{}.truncate 64", dot_recv(&g128(a[0])?)), false, ValOrigin::Other, None)
        }
        PureOp::Fmov32FromS => {
            let a = expect_args(op, args, 1)?;
            (ParamTy::I32, format!("{}.truncate 32", dot_recv(&g128(a[0])?)), false, ValOrigin::Other, None)
        }
        PureOp::FmovDFrom64 => {
            let a = expect_args(op, args, 1)?;
            (ParamTy::V128, format!("{}.zeroExtend 128", dot_recv(&g64(a[0])?)), false, ValOrigin::Other, None)
        }
        PureOp::FmovSFrom32 => {
            let a = expect_args(op, args, 1)?;
            (ParamTy::V128, format!("{}.zeroExtend 128", dot_recv(&g32(a[0])?)), false, ValOrigin::Other, None)
        }
        PureOp::Fmov64FromHiD => {
            let a = expect_args(op, args, 1)?;
            (ParamTy::I64, format!("({} >>> 64).truncate 64", g128(a[0])?), false, ValOrigin::Other, None)
        }
        PureOp::FmovHiDFrom64 => {
            let a = expect_args(op, args, 2)?;
            (
                ParamTy::V128,
                format!(
                    "({} &&& 0xffffffffffffffff#128) ||| ({}.zeroExtend 128 <<< 64)",
                    g128(a[0])?,
                    dot_recv(&g64(a[1])?)
                ),
                false,
                ValOrigin::Other,
                None,
            )
        }
        PureOp::SimdThreeSame { q, u, size, opc } => {
            let vd = if args.len() == 3 {
                g128(args[2])?
            } else if args.len() == 2 {
                "0#128".to_string()
            } else {
                bail!("unexpected arg count {} for {:?}", args.len(), op);
            };
            (
                ParamTy::V128,
                format!(
                    "evalSimdThreeSameVal {} {} {}#2 {}#5 {} {} {}",
                    q,
                    u,
                    size,
                    opc,
                    g128(args[0])?,
                    g128(args[1])?,
                    vd
                ),
                false,
                ValOrigin::Other,
                None,
            )
        }
        PureOp::SimdTwoRegMisc { q, u, size, opc } => {
            let vd = if args.len() == 2 {
                g128(args[1])?
            } else if args.len() == 1 {
                "0#128".to_string()
            } else {
                bail!("unexpected arg count {} for {:?}", args.len(), op);
            };
            (
                ParamTy::V128,
                format!(
                    "evalSimdTwoRegMiscVal {} {} {}#2 {}#5 {} {}",
                    q,
                    u,
                    size,
                    opc,
                    g128(args[0])?,
                    vd
                ),
                false,
                ValOrigin::Other,
                None,
            )
        }
        PureOp::SimdImmShift {
            q,
            op: s_op,
            immh,
            immb,
            opc,
        } => {
            let vd = if args.len() == 2 {
                g128(args[1])?
            } else if args.len() == 1 {
                "0#128".to_string()
            } else {
                bail!("unexpected arg count {} for {:?}", args.len(), op);
            };
            (
                ParamTy::V128,
                format!(
                    "evalSimdImmShiftVal {} {} {}#4 {}#3 {}#5 {} {}",
                    q,
                    s_op,
                    immh,
                    immb,
                    opc,
                    g128(args[0])?,
                    vd
                ),
                false,
                ValOrigin::Other,
                None,
            )
        }
        PureOp::SimdModImmRmw {
            q,
            op: s_op,
            immb,
            opc,
            rn,
        } => {
            let a = expect_args(op, args, 1)?;
            (
                ParamTy::V128,
                format!(
                    "evalSimdModImmRmwVal {} {} {}#3 {}#5 {}#5 {}",
                    q,
                    s_op,
                    immb,
                    opc,
                    rn,
                    g128(a[0])?
                ),
                false,
                ValOrigin::Other,
                None,
            )
        }
        PureOp::SimdInsDup {
            q,
            op: s_op,
            imm5,
            imm4,
        } => {
            if !s_op && (imm4 == 0b0111 || imm4 == 0b0101) {
                let a = expect_args(op, args, 1)?;
                if q {
                    (
                        ParamTy::I64,
                        format!("evalSimdInsDupGprVal {}#5 {}#4 {}", imm5, imm4, g128(a[0])?),
                        false,
                        ValOrigin::Other,
                        None,
                    )
                } else {
                    (
                        ParamTy::I32,
                        format!(
                            "(evalSimdInsDupGprVal {}#5 {}#4 {}).truncate 32",
                            imm5,
                            imm4,
                            g128(a[0])?
                        ),
                        false,
                        ValOrigin::Other,
                        None,
                    )
                }
            } else if !s_op && (imm4 == 0b0001 || imm4 == 0b0011) {
                let src = format!("({}.zeroExtend 128)", dot_recv(&g64(args[0])?));
                let vd = if args.len() >= 2 {
                    g128(args[1])?
                } else {
                    "0#128".to_string()
                };
                (
                    ParamTy::V128,
                    format!(
                        "evalSimdInsDupVecVal {} {} {}#5 {}#4 {} {}",
                        q, s_op, imm5, imm4, src, vd
                    ),
                    false,
                    ValOrigin::Other,
                    None,
                )
            } else {
                let src = g128(args[0])?;
                let vd = if args.len() >= 2 {
                    g128(args[1])?
                } else {
                    "0#128".to_string()
                };
                (
                    ParamTy::V128,
                    format!(
                        "evalSimdInsDupVecVal {} {} {}#5 {}#4 {} {}",
                        q, s_op, imm5, imm4, src, vd
                    ),
                    false,
                    ValOrigin::Other,
                    None,
                )
            }
        }
        PureOp::SimdAcrossLanes { q, u, size, opc } => {
            let a = expect_args(op, args, 1)?;
            (
                ParamTy::V128,
                format!(
                    "evalSimdAcrossLanesVal {} {} {}#2 {}#5 {}",
                    q,
                    u,
                    size,
                    opc,
                    g128(a[0])?
                ),
                false,
                ValOrigin::Other,
                None,
            )
        }
        PureOp::SimdPermute { q, size, opc } => {
            let a = expect_args(op, args, 2)?;
            (
                ParamTy::V128,
                format!(
                    "VDec.IR.evalSimdPermuteVal {} {}#2 {}#3 {} {}",
                    q,
                    size,
                    opc,
                    g128(a[0])?,
                    g128(a[1])?
                ),
                false,
                ValOrigin::Other,
                None,
            )
        }
        PureOp::SimdExt { q, imm4 } => {
            let a = expect_args(op, args, 2)?;
            (
                ParamTy::V128,
                format!(
                    "evalSimdExtVal {} {}#4 {} {}",
                    q,
                    imm4,
                    g128(a[0])?,
                    g128(a[1])?
                ),
                false,
                ValOrigin::Other,
                None,
            )
        }
        PureOp::SimdTbl { q, len, is_tbx } => {
            let n_tbl = (len as usize) + 1;
            let expected = n_tbl + 1 + usize::from(is_tbx);
            if args.len() != expected {
                bail!("unexpected arg count {} for {:?}", args.len(), op);
            }
            let t0 = g128(args[0])?;
            let t1 = if len == 0 {
                "0#128".to_string()
            } else {
                g128(args[1])?
            };
            let t2 = if len >= 2 {
                g128(args[2])?
            } else {
                "0#128".to_string()
            };
            let t3 = if len == 3 {
                g128(args[3])?
            } else {
                "0#128".to_string()
            };
            let vm = g128(args[n_tbl])?;
            let vd = if is_tbx {
                g128(args[n_tbl + 1])?
            } else {
                "0#128".to_string()
            };
            (
                ParamTy::V128,
                format!(
                    "VDec.IR.evalSimdTblVal {} {}#2 {} {} {} {} {} {} {}",
                    q, len, is_tbx, t0, t1, t2, t3, vm, vd
                ),
                false,
                ValOrigin::Other,
                None,
            )
        }
        PureOp::SimdThreeDiff { q, u, size, opc } => {
            let vd = if args.len() == 3 {
                g128(args[2])?
            } else if args.len() == 2 {
                "0#128".to_string()
            } else {
                bail!("unexpected arg count {} for {:?}", args.len(), op);
            };
            (
                ParamTy::V128,
                format!(
                    "Arm64.evalSimdThreeDiff {} {} {}#2 {}#4 {} {} {}",
                    q,
                    u,
                    size,
                    opc,
                    vd,
                    g128(args[0])?,
                    g128(args[1])?
                ),
                false,
                ValOrigin::Other,
                None,
            )
        }
        PureOp::SimdDupScalar { imm5 } => {
            let a = expect_args(op, args, 1)?;
            (
                ParamTy::V128,
                format!("Arm64.evalSimdDupScalar {}#5 {}", imm5, g128(a[0])?),
                false,
                ValOrigin::Other,
                None,
            )
        }
        PureOp::SimdAddpScalar => {
            let a = expect_args(op, args, 1)?;
            let vn = dot_recv(&g128(a[0])?);
            (
                ParamTy::V128,
                format!("({0}.extractLsb' 0 64 + {0}.extractLsb' 64 64).zeroExtend 128", vn),
                false,
                ValOrigin::Other,
                None,
            )
        }
        PureOp::SimdShlScalar { shift } => {
            let a = expect_args(op, args, 1)?;
            (
                ParamTy::V128,
                format!(
                    "(({}.truncate 64) <<< {}).zeroExtend 128",
                    dot_recv(&g128(a[0])?),
                    shift
                ),
                false,
                ValOrigin::Other,
                None,
            )
        }
        PureOp::SimdPmull { q, is64 } => {
            let a = expect_args(op, args, 2)?;
            (
                ParamTy::V128,
                format!(
                    "Arm64.evalPmull {} {} {} {}",
                    q,
                    is64,
                    g128(a[0])?,
                    g128(a[1])?
                ),
                false,
                ValOrigin::Other,
                None,
            )
        }
        PureOp::SimdReplicate { q, w } => {
            let a = expect_args(op, args, 1)?;
            let w_str = match w {
                MemWidth::B8 => ".B8",
                MemWidth::H16 => ".H16",
                MemWidth::W32 => ".W32",
                MemWidth::X64 => ".X64",
            };
            (
                ParamTy::V128,
                format!("Arm64.replicateSimdElem {} {} {}", q, w_str, g64(a[0])?),
                false,
                ValOrigin::Other,
                None,
            )
        }
        PureOp::SimdSetLane { esize, idx } => {
            let a = expect_args(op, args, 2)?;
            (
                ParamTy::V128,
                format!(
                    "Arm64.setSimdLane {} {} {} ({}.zeroExtend 128)",
                    g128(a[0])?,
                    esize * 8,
                    idx,
                    dot_recv(&g64(a[1])?)
                ),
                false,
                ValOrigin::Other,
                None,
            )
        }
        PureOp::SimdGetLane { esize, idx } => {
            let a = expect_args(op, args, 1)?;
            if esize == 8 {
                (
                    ParamTy::I64,
                    format!(
                        "(Arm64.getSimdLane {} {} {}).truncate 64",
                        g128(a[0])?,
                        esize * 8,
                        idx
                    ),
                    false,
                    ValOrigin::Other,
                    None,
                )
            } else {
                (
                    ParamTy::I32,
                    format!(
                        "((Arm64.getSimdLane {} {} {}).truncate 64).truncate 32",
                        g128(a[0])?,
                        esize * 8,
                        idx
                    ),
                    false,
                    ValOrigin::Other,
                    None,
                )
            }
        }
        PureOp::SimdDeinterleave {
            q,
            size,
            selem,
            s_idx,
        } => {
            let g = |i: usize| -> Result<String> {
                if let Some(&db) = args.get(i) {
                    g128(db)
                } else {
                    Ok("0#128".to_string())
                }
            };
            (
                ParamTy::V128,
                format!(
                    "Arm64.simdDeinterleaveReg {} {}#2 {} {} {} {} {} {}",
                    q,
                    size,
                    selem,
                    s_idx,
                    g(0)?,
                    g(1)?,
                    g(2)?,
                    g(3)?
                ),
                false,
                ValOrigin::Other,
                None,
            )
        }
        PureOp::SimdInterleave { q, size, selem, k } => {
            let g = |i: usize| -> Result<String> {
                if let Some(&db) = args.get(i) {
                    g128(db)
                } else {
                    Ok("0#128".to_string())
                }
            };
            (
                ParamTy::V128,
                format!(
                    "evalSimdInterleaveVal {} {}#2 {} {} {} {} {} {}",
                    q,
                    size,
                    selem,
                    k,
                    g(0)?,
                    g(1)?,
                    g(2)?,
                    g(3)?
                ),
                false,
                ValOrigin::Other,
                None,
            )
        }
        PureOp::SimdLd4rLane { q, size, s } => {
            let raw0 = match size {
                0 => format!("({}.zeroExtend 128)", dot_recv(&g32(args[0])?)),
                1 => format!("({}.zeroExtend 128)", dot_recv(&g64(args[0])?)),
                _ => g128(args[0])?,
            };
            let raw1 = if args.len() >= 2 {
                g128(args[1])?
            } else {
                "0#128".to_string()
            };
            (
                ParamTy::V128,
                format!(
                    "evalSimdLd4rLaneVal {} {}#2 {} {} {}",
                    q, size, s, raw0, raw1
                ),
                false,
                ValOrigin::Other,
                None,
            )
        }
        PureOp::SimdPackSingle { w, idx } => {
            let w_str = match w {
                MemWidth::B8 => ".B8",
                MemWidth::H16 => ".H16",
                MemWidth::W32 => ".W32",
                MemWidth::X64 => ".X64",
            };
            let elems: Vec<String> = args.iter().map(|&db| g128(db)).collect::<Result<_>>()?;
            let bits = format!(
                "VDec.IR.evalSimdPackSingleBits {} {} [{}]",
                w_str,
                idx,
                elems.join(", ")
            );
            let total = args.len() * w.bytes();
            let (ty, expr) = if total <= 4 {
                (ParamTy::I32, format!("({}).truncate 32", bits))
            } else if total <= 8 {
                (ParamTy::I64, format!("({}).truncate 64", bits))
            } else {
                (ParamTy::V128, bits)
            };
            (ty, expr, false, ValOrigin::Other, None)
        }
        PureOp::SimdSetLaneFromChunk { w, idx, s } => {
            let a = expect_args(op, args, 2)?;
            let w_str = match w {
                MemWidth::B8 => ".B8",
                MemWidth::H16 => ".H16",
                MemWidth::W32 => ".W32",
                MemWidth::X64 => ".X64",
            };
            let rv = get(a[1])?;
            let raw128 = match rv.ty {
                ParamTy::I32 | ParamTy::I64 => format!("({}.zeroExtend 128)", dot_recv(&rv.as_arg())),
                ParamTy::V128 => rv.as_arg(),
                ParamTy::Flags => "0#128".to_string(),
            };
            (
                ParamTy::V128,
                format!(
                    "VDec.IR.evalSimdSetLaneFromChunkVal {} {} {} {} {}",
                    w_str,
                    idx,
                    s,
                    g128(a[0])?,
                    raw128
                ),
                false,
                ValOrigin::Other,
                None,
            )
        }
        PureOp::SymAddr(_, _)
        | PureOp::Add64
        | PureOp::Sub64
        | PureOp::Add32
        | PureOp::Sub32
        | PureOp::Or64
        | PureOp::Or32
        | PureOp::Xor64
        | PureOp::Xor32
        | PureOp::And64
        | PureOp::And32
        | PureOp::Mul64
        | PureOp::Mul32
        | PureOp::Udiv64
        | PureOp::Udiv32
        | PureOp::Shl64Imm(_)
        | PureOp::Lsr64Imm(_)
        | PureOp::Asr64Imm(_)
        | PureOp::Shl32Imm(_)
        | PureOp::Lsr32Imm(_)
        | PureOp::Asr32Imm(_)
        | PureOp::Shl64
        | PureOp::Lsr64
        | PureOp::Shl32
        | PureOp::Lsr32 => unreachable!(),
    };
    Ok(PureEvalResult::new(ty, expr, is_atom, origin, flag_def))
}

fn emit_decode_load(width: MemWidth, signed: bool, out64: bool, bs_var: &str) -> (ParamTy, String, ValOrigin) {
    let ty = if out64 { ParamTy::I64 } else { ParamTy::I32 };
    match (width, signed, out64) {
        (MemWidth::B8, false, false) => (
            ty,
            format!("({}.headD 0#8).zeroExtend 32", bs_var),
            ValOrigin::ZeroExtend {
                inner: format!("({}.headD 0#8)", bs_var),
                from_bits: 8,
                to_bits: 32,
            },
        ),
        (MemWidth::B8, false, true) => (
            ty,
            format!("({}.headD 0#8).zeroExtend 64", bs_var),
            ValOrigin::ZeroExtend {
                inner: format!("({}.headD 0#8)", bs_var),
                from_bits: 8,
                to_bits: 64,
            },
        ),
        (MemWidth::B8, true, false) => (ty, format!("({}.headD 0#8).signExtend 32", bs_var), ValOrigin::Other),
        (MemWidth::B8, true, true) => (ty, format!("({}.headD 0#8).signExtend 64", bs_var), ValOrigin::Other),
        (MemWidth::H16, false, false) => (
            ty,
            format!("(Arm64.word16OfBytesLE {} 0).zeroExtend 32", bs_var),
            ValOrigin::ZeroExtend {
                inner: format!("(Arm64.word16OfBytesLE {} 0)", bs_var),
                from_bits: 16,
                to_bits: 32,
            },
        ),
        (MemWidth::H16, false, true) => (
            ty,
            format!("(Arm64.word16OfBytesLE {} 0).zeroExtend 64", bs_var),
            ValOrigin::ZeroExtend {
                inner: format!("(Arm64.word16OfBytesLE {} 0)", bs_var),
                from_bits: 16,
                to_bits: 64,
            },
        ),
        (MemWidth::H16, true, false) => (ty, format!("(Arm64.word16OfBytesLE {} 0).signExtend 32", bs_var), ValOrigin::Other),
        (MemWidth::H16, true, true) => (ty, format!("(Arm64.word16OfBytesLE {} 0).signExtend 64", bs_var), ValOrigin::Other),
        (MemWidth::W32, false, false) => (ty, format!("Arm64.word32OfBytesLE {} 0", bs_var), ValOrigin::Other),
        (MemWidth::W32, false, true) => (
            ty,
            format!("(Arm64.word32OfBytesLE {} 0).zeroExtend 64", bs_var),
            ValOrigin::ZeroExtend {
                inner: format!("(Arm64.word32OfBytesLE {} 0)", bs_var),
                from_bits: 32,
                to_bits: 64,
            },
        ),
        (MemWidth::W32, true, false) => (ty, format!("Arm64.word32OfBytesLE {} 0", bs_var), ValOrigin::Other),
        (MemWidth::W32, true, true) => (ty, format!("(Arm64.word32OfBytesLE {} 0).signExtend 64", bs_var), ValOrigin::Other),
        (MemWidth::X64, _, false) => (ty, format!("(Arm64.word64OfBytesLE {} 0).truncate 32", bs_var), ValOrigin::Other),
        (MemWidth::X64, _, true) => (ty, format!("Arm64.word64OfBytesLE {} 0", bs_var), ValOrigin::Other),
    }
}

fn emit_encode_store(width: MemWidth, v: &HighVal) -> String {
    let v32 = || match v.ty {
        ParamTy::V128 | ParamTy::Flags => "(0#32)".to_string(),
        _ => coerce_as32(v),
    };
    match width {
        MemWidth::B8 => format!("[{}.truncate 8]", dot_recv(&v32())),
        MemWidth::H16 => format!("(Arm64.leBytes16 ({}.truncate 16))", dot_recv(&v32())),
        MemWidth::W32 => format!("(Arm64.leBytes32 {})", v32()),
        MemWidth::X64 => format!("(Arm64.leBytes64 {})", coerce_as64(v)),
    }
}

fn emit_store_lens_val(width: MemWidth, v: &HighVal) -> String {
    let v32 = || match v.ty {
        ParamTy::V128 | ParamTy::Flags => "0#32".to_string(),
        _ => coerce_as32(v),
    };
    match width {
        MemWidth::B8 => {
            if let ValOrigin::ZeroExtend {
                inner,
                from_bits: 8,
                ..
            } = &v.origin
            {
                return inner.clone();
            }
            format!("({}.truncate 8)", dot_recv(&v32()))
        }
        MemWidth::H16 => {
            if let ValOrigin::ZeroExtend {
                inner,
                from_bits: 16,
                ..
            } = &v.origin
            {
                return inner.clone();
            }
            format!("({}.truncate 16)", dot_recv(&v32()))
        }
        MemWidth::W32 => v32(),
        MemWidth::X64 => coerce_as64(v),
    }
}

fn block_has_mem(blk: &BasicBlock) -> bool {
    blk.ops.iter().any(|op| {
        matches!(
            op,
            Op::Load { .. }
                | Op::LoadD { .. }
                | Op::LoadQ { .. }
                | Op::LoadPair64 { .. }
                | Op::LoadPairQ { .. }
                | Op::LoadVecN { .. }
                | Op::LoadAtomic { .. }
                | Op::Store { .. }
                | Op::StoreD { .. }
                | Op::StoreQ { .. }
                | Op::StorePair64 { .. }
                | Op::StorePairQ { .. }
                | Op::StoreVecN { .. }
                | Op::StoreAtomic { .. }
                | Op::AtomicRmw { .. }
                | Op::Cas { .. }
                | Op::Stxr { .. }
        )
    })
}

fn block_has_load(blk: &BasicBlock) -> bool {
    blk.ops.iter().any(|op| {
        matches!(
            op,
            Op::Load { .. }
                | Op::LoadD { .. }
                | Op::LoadQ { .. }
                | Op::LoadPair64 { .. }
                | Op::LoadPairQ { .. }
                | Op::LoadVecN { .. }
                | Op::LoadAtomic { .. }
                | Op::AtomicRmw { .. }
                | Op::Cas { .. }
        )
    })
}

fn block_uses_sym(blk: &BasicBlock, live: &[bool]) -> bool {
    let mut id = blk.params.len();
    for op in &blk.ops {
        match op {
            Op::Pure(PureOp::SymAddr(_, _), _) => {
                if live[id] {
                    return true;
                }
                id += 1;
            }
            Op::Pure(_, _)
            | Op::Undef64
            | Op::Load { .. }
            | Op::LoadD { .. }
            | Op::LoadQ { .. }
            | Op::LoadAtomic { .. }
            | Op::AtomicRmw { .. }
            | Op::Cas { .. }
            | Op::Stxr { .. } => id += 1,
            Op::LoadPair64 { .. } | Op::LoadPairQ { .. } => id += 2,
            Op::LoadVecN { n, .. } => id += *n,
            Op::Store { .. }
            | Op::StoreD { .. }
            | Op::StoreQ { .. }
            | Op::StorePair64 { .. }
            | Op::StorePairQ { .. }
            | Op::StoreVecN { .. }
            | Op::StoreAtomic { .. } => {}
            Op::Call { ret_count, .. } | Op::CallIndirect { ret_count, .. } => id += ret_count,
        }
    }
    false
}

#[derive(Debug, Clone)]
enum TableBoundProof {
    Static(&'static str),
    Param { bnd_idx: usize },
}

#[derive(Debug, Clone)]
enum RodataBlockUse {
    Scalar {
        req_idx: usize,
        width: MemWidth,
        direct_sym: bool,
        pure_addr_expr: Option<String>,
    },
    Table {
        req_idx: usize,
        table_def: String,
        width: MemWidth,
        pure_idx_expr: String,
        direct_form: bool,
        pure_addr_expr: Option<String>,
        bound_proof: TableBoundProof,
    },
}

#[derive(Debug, Clone, Default)]
struct BlockEmitStats {
    used_lenses: Vec<UsedLens>,
    used_rodata: bool,
    used_coalesce: bool,
    emitted_binds: usize,
    allow_coalesce: bool,
    allow_param_table_bounds: bool,
    rodata_uses: Vec<RodataBlockUse>,
    /// Deduplicated `(param_idx, table_def)` bounds hypotheses needed by this block's theorem.
    rodata_param_bounds: Vec<(usize, String)>,
}

fn high_val_to_store_val(v: &HighVal, width: MemWidth) -> StoreVal {
    if let ValOrigin::Const(c) = v.origin {
        return StoreVal::Const(c);
    }
    let expr = match width {
        MemWidth::B8 => format!("({}.truncate 8)", dot_recv(&coerce_as32(v))),
        MemWidth::H16 => format!("({}.truncate 16)", dot_recv(&coerce_as32(v))),
        MemWidth::W32 => coerce_as32(v),
        MemWidth::X64 => coerce_as64(v),
    };
    StoreVal::Expr(expr)
}

fn is_strictly_adjacent_ascending(
    cw: &CoalescedWrite,
    resolved_stores: &BTreeMap<usize, PendingStore>,
) -> bool {
    let ops = cw.original_op_indices();
    if ops.len() < 2 {
        return false;
    }
    let mut expected_off = cw.start_offset();
    for &oi in ops {
        let Some(ps) = resolved_stores.get(&oi) else {
            return false;
        };
        if ps.offset != expected_off {
            return false;
        }
        let Some(next) = ps.end_offset() else {
            return false;
        };
        expected_off = next;
    }
    true
}

/// Emit the body ops of a block into `out` with `indent`, populating `env` and recording any
/// `FieldLens`, `.rodata` inlining, and store-coalescing rewrites applied.
#[allow(clippy::too_many_arguments)]
fn emit_high_block_ops(
    out: &mut String,
    indent: &str,
    fn_name: &str,
    blk: &BasicBlock,
    analysis: &BlockAnalysis,
    env: &mut Vec<HighVal>,
    is_state: bool,
    ro_name: &str,
    opts: &HighEmitOptions<'_>,
    blk_param_structs: &BTreeMap<usize, String>,
    mut rodata_plan: Option<&mut RodataPlan>,
    stats: &mut BlockEmitStats,
) -> Result<()> {
    let resolve_lens = |cur_env: &[HighVal], addr_v: &HighVal, width: MemWidth| -> Option<(String, FieldMatch)> {
        if !opts.emit_lenses || !is_state {
            return None;
        }
        let (pi, off) = match addr_v.origin {
            ValOrigin::Param(pi) => (pi, 0usize),
            ValOrigin::ParamPlusConst(pi, off) => (pi, off),
            _ => return None,
        };
        let sname = blk_param_structs.get(&pi)?;
        let fm = lens_emit::lookup_field(opts.hints, sname, off, width)?;
        let base_expr = cur_env.get(pi)?.expr.clone();
        Some((base_expr, fm))
    };

    // Pre-pass: plan contiguous store coalescing for RW state blocks.
    let mut coalesced_skip: BTreeSet<usize> = BTreeSet::new();
    let mut coalesced_emit_at: BTreeMap<usize, CoalescedWrite> = BTreeMap::new();
    if is_state
        && stats.allow_coalesce
        && blk
            .ops
            .iter()
            .any(|op| matches!(op, Op::Store { .. } | Op::StorePair64 { .. }))
    {
        let mut sim_env = env.clone();
        let mut resolved_stores: BTreeMap<usize, PendingStore> = BTreeMap::new();
        let coal_cfg = CoalesceConfig {
            mode: CoalesceMode::ContiguousBytes,
            ..Default::default()
        };
        let plan = coalesce::plan_block_coalesce_with_resolver(blk, &coal_cfg, |op_idx, op| {
            match op {
                Op::Pure(pure_op, args) => {
                    let id = sim_env.len();
                    if let Ok(res) = eval_high_pure_op(pure_op, args, &sim_env) {
                        if !analysis.live[id] || analysis.flag_fully_fused[id] || res.is_atom {
                            sim_env.push(HighVal {
                                expr: res.expr,
                                ty: res.ty,
                                is_atom: true,
                                origin: res.origin,
                                flag_def: res.flag_def,
                                rodata_origin: res.rodata_origin,
                                scaled_index: res.scaled_index,
                            });
                        } else {
                            sim_env.push(HighVal {
                                expr: format!("v{}", id),
                                ty: res.ty,
                                is_atom: true,
                                origin: res.origin,
                                flag_def: res.flag_def,
                                rodata_origin: res.rodata_origin,
                                scaled_index: res.scaled_index,
                            });
                        }
                    } else {
                        sim_env.push(HighVal::plain(
                            format!("v{}", id),
                            ParamTy::I64,
                            true,
                            ValOrigin::Other,
                            None,
                        ));
                    }
                    None
                }
                Op::Load {
                    width,
                    signed,
                    out64,
                    addr,
                } => {
                    let id = sim_env.len();
                    let ty = if *out64 { ParamTy::I64 } else { ParamTy::I32 };
                    if !signed
                        && let Ok(addr_v) = lookup_high(&sim_env, *addr).cloned()
                        && let Some((_, fm)) = resolve_lens(&sim_env, &addr_v, *width)
                    {
                        let target_bits = if *out64 { 64 } else { 32 };
                        if analysis.live[id] {
                            let fname = format!("f{}", id);
                            if fm.bits == target_bits {
                                sim_env.push(HighVal::plain(
                                    fname,
                                    ty,
                                    true,
                                    ValOrigin::Other,
                                    None,
                                ));
                            } else {
                                sim_env.push(HighVal::plain(
                                    format!("v{}", id),
                                    ty,
                                    true,
                                    ValOrigin::ZeroExtend {
                                        inner: fname,
                                        from_bits: fm.bits,
                                        to_bits: target_bits,
                                    },
                                    None,
                                ));
                            }
                        } else {
                            sim_env.push(HighVal::plain(
                                format!("0#{}", target_bits),
                                ty,
                                true,
                                ValOrigin::Other,
                                None,
                            ));
                        }
                        return None;
                    }
                    let bs_name = format!("bs{}", id);
                    let (_, _, origin) = emit_decode_load(*width, *signed, *out64, &bs_name);
                    if analysis.live[id] {
                        sim_env.push(HighVal::plain(format!("v{}", id), ty, true, origin, None));
                    } else {
                        sim_env.push(HighVal::plain(
                            if *out64 { "0#64".into() } else { "0#32".into() },
                            ty,
                            true,
                            ValOrigin::Other,
                            None,
                        ));
                    }
                    None
                }
                Op::LoadD { .. } => {
                    let id = sim_env.len();
                    sim_env.push(HighVal::plain(
                        if analysis.live[id] {
                            format!("v{}", id)
                        } else {
                            "0#128".into()
                        },
                        ParamTy::V128,
                        true,
                        ValOrigin::Other,
                        None,
                    ));
                    None
                }
                Op::LoadPair64 { .. } => {
                    let id1 = sim_env.len();
                    let id2 = id1 + 1;
                    sim_env.push(HighVal::plain(
                        if analysis.live[id1] {
                            format!("v{}", id1)
                        } else {
                            "0#64".into()
                        },
                        ParamTy::I64,
                        true,
                        ValOrigin::Other,
                        None,
                    ));
                    sim_env.push(HighVal::plain(
                        if analysis.live[id2] {
                            format!("v{}", id2)
                        } else {
                            "0#64".into()
                        },
                        ParamTy::I64,
                        true,
                        ValOrigin::Other,
                        None,
                    ));
                    None
                }
                Op::Store { width, addr, val } => {
                    let addr_v = lookup_high(&sim_env, *addr).ok()?;
                    if resolve_lens(&sim_env, addr_v, *width).is_some() {
                        return None;
                    }
                    let (pi, off) = match addr_v.origin {
                        ValOrigin::Param(pi) => (pi, 0u64),
                        ValOrigin::ParamPlusConst(pi, off) => (pi, off as u64),
                        _ => return None,
                    };
                    let val_v = lookup_high(&sim_env, *val).ok()?;
                    let sv = high_val_to_store_val(val_v, *width);
                    let ps = PendingStore::from_val(
                        op_idx,
                        StoreBase::Param(pi),
                        off,
                        coalesce::mem_width_bytes(*width),
                        &sv,
                    );
                    resolved_stores.insert(op_idx, ps.clone());
                    Some(ps)
                }
                Op::StorePair64 { addr, val1, val2 } => {
                    let addr_v = lookup_high(&sim_env, *addr).ok()?;
                    let (pi, off) = match addr_v.origin {
                        ValOrigin::Param(pi) => (pi, 0u64),
                        ValOrigin::ParamPlusConst(pi, off) => (pi, off as u64),
                        _ => return None,
                    };
                    let sv1 = high_val_to_store_val(lookup_high(&sim_env, *val1).ok()?, MemWidth::X64);
                    let sv2 = high_val_to_store_val(lookup_high(&sim_env, *val2).ok()?, MemWidth::X64);
                    let ps = PendingStore::from_pair(op_idx, StoreBase::Param(pi), off, 8, &sv1, &sv2);
                    resolved_stores.insert(op_idx, ps.clone());
                    Some(ps)
                }
                _ => None,
            }
        });
        for step in plan.steps {
            if let CoalesceStep::Coalesced(cw) = step {
                if matches!(cw.base(), StoreBase::Param(_))
                    && is_strictly_adjacent_ascending(&cw, &resolved_stores)
                {
                    let ops = cw.original_op_indices();
                    let last = *ops.last().expect("ops len >= 2");
                    coalesced_skip.extend(ops.iter().copied());
                    coalesced_emit_at.insert(last, cw);
                }
            }
        }
    }

    for (op_idx, op) in blk.ops.iter().enumerate() {
        if let Some(cw) = coalesced_emit_at.get(&op_idx) {
            let base_expr = match cw.base() {
                StoreBase::Param(pi) => env
                    .get(*pi)
                    .map(|v| v.expr.clone())
                    .unwrap_or_else(|| format!("p{}", pi)),
                other => other.lean_expr(&[]),
            };
            let write_expr = coalesce::emit_coalesced_rw_write("rw", &base_expr, cw);
            writeln!(out, "{}let rw ← {}", indent, write_expr).unwrap();
            stats.emitted_binds += 1;
            stats.used_coalesce = true;
            continue;
        }
        if coalesced_skip.contains(&op_idx) {
            continue;
        }
        match op {
            Op::Pure(pure_op, args) => {
                let id = env.len();
                let res = eval_high_pure_op(pure_op, args, env)?;
                if !analysis.live[id] || analysis.flag_fully_fused[id] {
                    // Dead op or fully-fused flag producer: keep expression/flag_def inline, omit `let`.
                    env.push(HighVal {
                        expr: res.expr,
                        ty: res.ty,
                        is_atom: res.is_atom,
                        origin: res.origin,
                        flag_def: res.flag_def,
                        rodata_origin: res.rodata_origin,
                        scaled_index: res.scaled_index,
                    });
                } else if res.is_atom {
                    // Inline trivial constants, parameter copies, and folded cast identities directly.
                    env.push(HighVal {
                        expr: res.expr,
                        ty: res.ty,
                        is_atom: true,
                        origin: res.origin,
                        flag_def: res.flag_def,
                        rodata_origin: res.rodata_origin,
                        scaled_index: res.scaled_index,
                    });
                } else {
                    let vname = format!("v{}", id);
                    writeln!(out, "{}let {} : {} := {}", indent, vname, lean_ty(res.ty), res.expr)
                        .unwrap();
                    env.push(HighVal {
                        expr: vname,
                        ty: res.ty,
                        is_atom: true,
                        origin: res.origin,
                        flag_def: res.flag_def,
                        rodata_origin: res.rodata_origin,
                        scaled_index: res.scaled_index,
                    });
                }
            }
            Op::Load {
                width,
                signed,
                out64,
                addr,
            } => {
                let id = env.len();
                let addr_v = lookup_high(env, *addr)?.clone();
                let addr_expr = coerce_as64(&addr_v);
                if !is_state
                    && let (Some((store, sigs)), Some(tracked)) = (opts.rodata, &addr_v.rodata_origin)
                    && let Some(resolved) = RodataContext::new(store, sigs)
                        .resolve_origin_load(&tracked.origin, *width, *signed, *out64, None)
                {
                    let ty = if *out64 { ParamTy::I64 } else { ParamTy::I32 };
                    match resolved {
                        ResolvedRodataLoad::Scalar(scalar) => {
                            if tracked.direct_form || tracked.pure_addr_expr.is_some() {
                                let req_idx = if let Some(plan) = rodata_plan.as_deref_mut() {
                                    plan.record_scalar(&scalar)
                                } else {
                                    0
                                };
                                stats.used_rodata = true;
                                stats.rodata_uses.push(RodataBlockUse::Scalar {
                                    req_idx,
                                    width: scalar.width,
                                    direct_sym: tracked.direct_form,
                                    pure_addr_expr: tracked.pure_addr_expr.clone(),
                                });
                                if analysis.live[id] {
                                    env.push(HighVal::plain(
                                        rodata_inline::emit_rodata_scalar_expr(&scalar),
                                        ty,
                                        true,
                                        ValOrigin::Const(scalar.value as u128),
                                        None,
                                    ));
                                } else {
                                    env.push(HighVal::plain(
                                        if *out64 { "0#64".into() } else { "0#32".into() },
                                        ty,
                                        true,
                                        ValOrigin::Other,
                                        None,
                                    ));
                                }
                                continue;
                            }
                        }
                        ResolvedRodataLoad::Table {
                            mut table,
                            idx_expr,
                            ..
                        } => {
                            let bound_kind: Option<Result<&'static str, usize>> = match &tracked.idx_bound {
                                Some(RodataIdxBound::AndRight { upper })
                                    if *upper <= table.len() as u64 =>
                                {
                                    Some(Ok("VDec.High.rodata_idx_and_lt (by decide)"))
                                }
                                Some(RodataIdxBound::AndLeft { upper })
                                    if *upper <= table.len() as u64 =>
                                {
                                    Some(Ok("VDec.High.rodata_idx_and_left_lt (by decide)"))
                                }
                                Some(RodataIdxBound::ZeroExtend { upper })
                                    if *upper <= table.len() as u64 =>
                                {
                                    Some(Ok("VDec.High.rodata_idx_zeroExtend_lt (by decide)"))
                                }
                                Some(RodataIdxBound::Ushr { upper })
                                    if *upper <= table.len() as u64 =>
                                {
                                    Some(Ok(
                                        "VDec.High.rodata_idx_ushr_lt (by decide) (by decide)",
                                    ))
                                }
                                Some(RodataIdxBound::Param(pi))
                                    if stats.allow_param_table_bounds =>
                                {
                                    Some(Err(*pi))
                                }
                                _ => None,
                            };
                            if let (Some(bk), Some(pure_idx_expr)) =
                                (bound_kind, tracked.pure_idx_expr.clone())
                                && (tracked.direct_form || tracked.pure_addr_expr.is_some())
                            {
                                let (tid, req_idx) = if let Some(plan) = rodata_plan.as_deref_mut() {
                                    plan.record_table_with_req(table.clone())
                                } else {
                                    (0, 0)
                                };
                                table.table_idx = tid;
                                let def_name = table.def_name(fn_name);
                                let bound_proof = match bk {
                                    Ok(p) => TableBoundProof::Static(p),
                                    Err(pi) => {
                                        let bnd_idx = if let Some(pos) = stats
                                            .rodata_param_bounds
                                            .iter()
                                            .position(|(p, d)| *p == pi && d == &def_name)
                                        {
                                            pos
                                        } else {
                                            let pos = stats.rodata_param_bounds.len();
                                            stats.rodata_param_bounds.push((pi, def_name.clone()));
                                            pos
                                        };
                                        TableBoundProof::Param { bnd_idx }
                                    }
                                };
                                let lookup_expr = rodata_inline::emit_rodata_lookup_expr(
                                    &def_name,
                                    &table,
                                    &idx_expr,
                                );
                                stats.used_rodata = true;
                                stats.rodata_uses.push(RodataBlockUse::Table {
                                    req_idx,
                                    table_def: def_name,
                                    width: table.width,
                                    pure_idx_expr,
                                    direct_form: tracked.direct_form,
                                    pure_addr_expr: tracked.pure_addr_expr.clone(),
                                    bound_proof,
                                });
                                if analysis.live[id] {
                                    let vname = format!("v{}", id);
                                    writeln!(out, "{}let {} ← {}", indent, vname, lookup_expr)
                                        .unwrap();
                                    stats.emitted_binds += 1;
                                    env.push(HighVal::plain(
                                        vname,
                                        ty,
                                        true,
                                        ValOrigin::Other,
                                        None,
                                    ));
                                } else {
                                    writeln!(out, "{}let _ ← {}", indent, lookup_expr).unwrap();
                                    stats.emitted_binds += 1;
                                    env.push(HighVal::plain(
                                        if *out64 { "0#64".into() } else { "0#32".into() },
                                        ty,
                                        true,
                                        ValOrigin::Other,
                                        None,
                                    ));
                                }
                                continue;
                            }
                        }
                    }
                }
                if !signed {
                    if let Some((base_expr, fm)) = resolve_lens(env, &addr_v, *width) {
                        let lens = fm.lens_expr();
                        let target_bits = if *out64 { 64 } else { 32 };
                        let ty = if *out64 { ParamTy::I64 } else { ParamTy::I32 };
                        let fname = format!("f{}", id);
                        if analysis.live[id] {
                            writeln!(
                                out,
                                "{}let {} ← VDec.High.readFieldRW {} {} rw {}",
                                indent, fname, lens, ro_name, base_expr
                            )
                            .unwrap();
                            stats.emitted_binds += 1;
                            stats.used_lenses.push(UsedLens {
                                fm: fm.clone(),
                                is_write: false,
                            });
                            if fm.bits == target_bits {
                                env.push(HighVal::plain(fname, ty, true, ValOrigin::Other, None));
                            } else {
                                let vname = format!("v{}", id);
                                writeln!(
                                    out,
                                    "{}let {} : {} := {}.zeroExtend {}",
                                    indent,
                                    vname,
                                    lean_ty(ty),
                                    fname,
                                    target_bits
                                )
                                .unwrap();
                                env.push(HighVal::plain(
                                    vname,
                                    ty,
                                    true,
                                    ValOrigin::ZeroExtend {
                                        inner: fname,
                                        from_bits: fm.bits,
                                        to_bits: target_bits,
                                    },
                                    None,
                                ));
                            }
                        } else {
                            writeln!(
                                out,
                                "{}let _ ← VDec.High.readFieldRW {} {} rw {}",
                                indent, lens, ro_name, base_expr
                            )
                            .unwrap();
                            stats.emitted_binds += 1;
                            stats.used_lenses.push(UsedLens {
                                fm,
                                is_write: false,
                            });
                            env.push(HighVal::plain(
                                format!("0#{}", target_bits),
                                ty,
                                true,
                                ValOrigin::Other,
                                None,
                            ));
                        }
                        continue;
                    }
                }
                let bs_name = format!("bs{}", id);
                let vname = format!("v{}", id);
                let (ty, decode_expr, origin) = emit_decode_load(*width, *signed, *out64, &bs_name);
                if analysis.live[id] {
                    if is_state {
                        writeln!(
                            out,
                            "{}let {} ← readStateMem {} rw {} {}",
                            indent,
                            bs_name,
                            ro_name,
                            addr_expr,
                            fmt_mem_width(*width)
                        )
                        .unwrap();
                    } else {
                        writeln!(
                            out,
                            "{}let {} ← readMemRegions {} {} {}",
                            indent,
                            bs_name,
                            ro_name,
                            addr_expr,
                            fmt_mem_width(*width)
                        )
                        .unwrap();
                    }
                    stats.emitted_binds += 1;
                    writeln!(out, "{}let {} : {} := {}", indent, vname, lean_ty(ty), decode_expr)
                        .unwrap();
                    env.push(HighVal::plain(vname, ty, true, origin, None));
                } else {
                    if is_state {
                        writeln!(
                            out,
                            "{}let _ ← readStateMem {} rw {} {}",
                            indent,
                            ro_name,
                            addr_expr,
                            fmt_mem_width(*width)
                        )
                        .unwrap();
                    } else {
                        writeln!(
                            out,
                            "{}let _ ← readMemRegions {} {} {}",
                            indent,
                            ro_name,
                            addr_expr,
                            fmt_mem_width(*width)
                        )
                        .unwrap();
                    }
                    stats.emitted_binds += 1;
                    env.push(HighVal::plain(
                        if *out64 { "0#64".into() } else { "0#32".into() },
                        ty,
                        true,
                        ValOrigin::Other,
                        None,
                    ));
                }
            }
            Op::LoadD { addr } => {
                let id = env.len();
                let addr_expr = coerce_as64(lookup_high(env, *addr)?);
                let bs_name = format!("bs{}", id);
                let vname = format!("v{}", id);
                if analysis.live[id] {
                    if is_state {
                        writeln!(out, "{}let {} ← readStateMem {} rw {} .X64", indent, bs_name, ro_name, addr_expr).unwrap();
                    } else {
                        writeln!(out, "{}let {} ← readMemRegions {} {} .X64", indent, bs_name, ro_name, addr_expr).unwrap();
                    }
                    stats.emitted_binds += 1;
                    writeln!(
                        out,
                        "{}let {} : BitVec 128 := (Arm64.word64OfBytesLE {} 0).zeroExtend 128",
                        indent, vname, bs_name
                    )
                    .unwrap();
                    env.push(HighVal::plain(vname, ParamTy::V128, true, ValOrigin::Other, None));
                } else {
                    if is_state {
                        writeln!(out, "{}let _ ← readStateMem {} rw {} .X64", indent, ro_name, addr_expr).unwrap();
                    } else {
                        writeln!(out, "{}let _ ← readMemRegions {} {} .X64", indent, ro_name, addr_expr).unwrap();
                    }
                    stats.emitted_binds += 1;
                    env.push(HighVal::plain("0#128".into(), ParamTy::V128, true, ValOrigin::Other, None));
                }
            }
            Op::LoadPair64 { addr } => {
                let id1 = env.len();
                let id2 = id1 + 1;
                let addr_expr = coerce_as64(lookup_high(env, *addr)?);
                let v1 = format!("v{}", id1);
                let v2 = format!("v{}", id2);
                let read16_fn = if is_state {
                    format!("readStateMem16 {} rw", ro_name)
                } else {
                    format!("readMemRegions16 {}", ro_name)
                };
                if analysis.live[id1] || analysis.live[id2] {
                    let bs = format!("bs{}", id1);
                    writeln!(out, "{}let {} ← {} {}", indent, bs, read16_fn, addr_expr).unwrap();
                    if analysis.live[id1] {
                        writeln!(
                            out,
                            "{}let {} : BitVec 64 := Arm64.word64OfBytesLE ({}.take 8) 0",
                            indent, v1, bs
                        )
                        .unwrap();
                    }
                    if analysis.live[id2] {
                        writeln!(
                            out,
                            "{}let {} : BitVec 64 := Arm64.word64OfBytesLE ({}.drop 8) 0",
                            indent, v2, bs
                        )
                        .unwrap();
                    }
                } else {
                    writeln!(out, "{}let _ ← {} {}", indent, read16_fn, addr_expr).unwrap();
                }
                stats.emitted_binds += 1;
                env.push(HighVal::plain(
                    if analysis.live[id1] { v1 } else { "0#64".into() },
                    ParamTy::I64,
                    true,
                    ValOrigin::Other,
                    None,
                ));
                env.push(HighVal::plain(
                    if analysis.live[id2] { v2 } else { "0#64".into() },
                    ParamTy::I64,
                    true,
                    ValOrigin::Other,
                    None,
                ));
            }
            Op::Store { width, addr, val } => {
                let addr_v = lookup_high(env, *addr)?.clone();
                let val_v = lookup_high(env, *val)?.clone();
                if let Some((base_expr, fm)) = resolve_lens(env, &addr_v, *width) {
                    let lens = fm.lens_expr();
                    let v_expr = emit_store_lens_val(*width, &val_v);
                    writeln!(
                        out,
                        "{}let rw ← VDec.High.writeFieldRW {} rw {} {}",
                        indent, lens, base_expr, v_expr
                    )
                    .unwrap();
                    stats.emitted_binds += 1;
                    stats.used_lenses.push(UsedLens {
                        fm,
                        is_write: true,
                    });
                } else {
                    let addr_expr = coerce_as64(&addr_v);
                    let enc = emit_encode_store(*width, &val_v);
                    writeln!(out, "{}let rw ← writeRWRegions rw {} {}", indent, addr_expr, enc)
                        .unwrap();
                    stats.emitted_binds += 1;
                }
            }
            Op::StorePair64 { addr, val1, val2 } => {
                let addr_expr = coerce_as64(lookup_high(env, *addr)?);
                let v1 = coerce_as64(lookup_high(env, *val1)?);
                let v2 = coerce_as64(lookup_high(env, *val2)?);
                writeln!(
                    out,
                    "{}let rw ← writeRWRegions rw {} (Arm64.leBytes64 {} ++ Arm64.leBytes64 {})",
                    indent, addr_expr, v1, v2
                )
                .unwrap();
                stats.emitted_binds += 1;
            }
            _ => bail!("--emit-high: unsupported op {:?}", op),
        }
    }
    Ok(())
}

fn collect_ident_tokens(text: &str, out: &mut BTreeSet<String>) {
    let mut cur = String::new();
    for ch in text.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            cur.push(ch);
        } else if !cur.is_empty() {
            out.insert(std::mem::take(&mut cur));
        }
    }
    if !cur.is_empty() {
        out.insert(cur);
    }
}

/// Remove pure `let vN : T := rhs` bindings whose variable became dead after cast/flag folding,
/// guaranteeing zero unused-variable warnings under Lean's `warningAsError = true`.
fn prune_dead_pure_lets(ops_buf: &str, tail_buf: &str) -> String {
    let mut used = BTreeSet::new();
    collect_ident_tokens(tail_buf, &mut used);
    let lines: Vec<&str> = ops_buf.lines().collect();
    let mut keep = vec![false; lines.len()];
    for (i, line) in lines.iter().enumerate().rev() {
        let trimmed = line.trim_start();
        if let Some(rest) = trimmed.strip_prefix("let ") {
            if let Some((lhs, rhs)) = rest.split_once(":=") {
                if !lhs.contains('←') {
                    let var_name = lhs.split_whitespace().next().unwrap_or("");
                    if var_name.starts_with('v')
                        && var_name[1..].chars().all(|c| c.is_ascii_digit())
                        && !used.contains(var_name)
                    {
                        continue;
                    }
                    keep[i] = true;
                    collect_ident_tokens(rhs, &mut used);
                    continue;
                }
            }
        }
        keep[i] = true;
        collect_ident_tokens(line, &mut used);
    }
    let mut out = String::with_capacity(ops_buf.len());
    for (i, line) in lines.iter().enumerate() {
        if keep[i] {
            out.push_str(line);
            out.push('\n');
        }
    }
    out
}

fn fmt_ret_expr(
    args: &[usize],
    env: &[HighVal],
    ret_shape: RetShape,
    is_state: bool,
    is_monadic: bool,
) -> Result<String> {
    match (is_state, is_monadic, ret_shape) {
        (false, false, RetShape::SingleI64) => Ok(coerce_as64(lookup_high(env, args[0])?)),
        (false, true, RetShape::SingleI64) => Ok(format!("some {}", coerce_as64(lookup_high(env, args[0])?))),
        (false, true, RetShape::PairI64) => Ok(format!(
            "some ({}, {})",
            coerce_as64(lookup_high(env, args[0])?),
            coerce_as64(lookup_high(env, args[1])?)
        )),
        (true, _, RetShape::Void) => Ok("some rw".to_string()),
        (true, _, RetShape::SingleI64) => Ok(format!(
            "some ({}, rw)",
            coerce_as64(lookup_high(env, args[0])?)
        )),
        (true, _, RetShape::PairI64) => Ok(format!(
            "some ({}, {}, rw)",
            coerce_as64(lookup_high(env, args[0])?),
            coerce_as64(lookup_high(env, args[1])?)
        )),
        _ => bail!("--emit-high: invalid ret shape"),
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct UsedLens {
    fm: FieldMatch,
    is_write: bool,
}

fn fmt_lens_unfold_tactic(out: &mut String, indent: &str, used_lenses: &[UsedLens]) {
    if used_lenses.is_empty() {
        return;
    }
    let mut simp_items: Vec<String> = Vec::new();
    let mut has_read = false;
    let mut has_write = false;
    let mut has_u8_read = false;
    let mut lens_names: BTreeSet<String> = BTreeSet::new();
    let mut width_ctors: BTreeSet<&'static str> = BTreeSet::new();
    for ul in used_lenses {
        if ul.is_write {
            has_write = true;
        } else {
            has_read = true;
            if ul.fm.bits == 8 {
                has_u8_read = true;
            }
        }
        lens_names.insert(ul.fm.lens_expr());
        width_ctors.insert(match ul.fm.bits {
            8 => "VDec.High.FieldLens.u8",
            16 => "VDec.High.FieldLens.u16",
            32 => "VDec.High.FieldLens.u32",
            _ => "VDec.High.FieldLens.u64",
        });
    }
    if has_read {
        writeln!(
            out,
            "{}have hbindMap : ∀ {{α β γ : Type}} (m : Option α) (f : α → β) (k : β → Option γ), (do let x ← m.map f; k x) = (do let a ← m; k (f a)) := fun m _ _ => by cases m <;> rfl",
            indent
        )
        .unwrap();
        simp_items.push("VDec.High.readFieldRW".to_string());
    }
    if has_write {
        simp_items.push("VDec.High.writeFieldRW".to_string());
    }
    for name in lens_names {
        simp_items.push(name);
    }
    for ctor in width_ctors {
        simp_items.push(ctor.to_string());
    }
    if has_read {
        simp_items.push("hbindMap".to_string());
    }
    if has_u8_read {
        writeln!(
            out,
            "{}have hgetD0 : ∀ bs : List (BitVec 8), bs.getD 0 0#8 = bs.headD 0#8 := fun bs => by cases bs <;> rfl",
            indent
        )
        .unwrap();
        simp_items.push("hgetD0".to_string());
    }
    writeln!(out, "{}simp only [{}]", indent, simp_items.join(", ")).unwrap();
}

fn fmt_rodata_rewrites(out: &mut String, indent: &str, uses: &[RodataBlockUse]) {
    if uses.is_empty() {
        return;
    }
    let mut dsimp_hyps = Vec::new();
    let mut simp_hyps = Vec::new();
    for (ui, u) in uses.iter().enumerate() {
        match u {
            RodataBlockUse::Scalar {
                req_idx,
                width,
                direct_sym,
                pure_addr_expr,
            } => {
                let w_ctor = match width {
                    MemWidth::B8 => ".B8",
                    MemWidth::H16 => ".H16",
                    MemWidth::W32 => ".W32",
                    MemWidth::X64 => ".X64",
                };
                let hname = format!("hro_r{}", ui);
                if *direct_sym {
                    writeln!(
                        out,
                        "{}have {} := VDec.High.rodataTablesOk_readScalar_at hro {} {}",
                        indent, hname, req_idx, w_ctor
                    )
                    .unwrap();
                } else if let Some(addr) = pure_addr_expr {
                    writeln!(
                        out,
                        "{}have {} := VDec.High.rodataTablesOk_readScalar_at_addr hro {} {} ({}) (haddr := by first | rfl | (simp only [BitVec.add_assoc]; rfl) | (simp only [BitVec.add_sub_assoc]; rfl))",
                        indent, hname, req_idx, w_ctor, addr
                    )
                    .unwrap();
                }
                dsimp_hyps.push(hname.clone());
                simp_hyps.push(hname);
            }
            RodataBlockUse::Table {
                req_idx,
                table_def,
                width,
                pure_idx_expr,
                direct_form,
                pure_addr_expr,
                bound_proof,
            } => {
                let (read_fn, read_addr_fn, lookup_fn) = match width {
                    MemWidth::B8 => (
                        "VDec.High.rodataTablesOk_readTable8_at",
                        "VDec.High.rodataTablesOk_readTable8_at_addr",
                        "VDec.High.roTableLookup8_eq_some",
                    ),
                    MemWidth::H16 => (
                        "VDec.High.rodataTablesOk_readTable16_shl_at",
                        "VDec.High.rodataTablesOk_readTable16_shl_at_addr",
                        "VDec.High.roTableLookup16_eq_some",
                    ),
                    MemWidth::W32 => (
                        "VDec.High.rodataTablesOk_readTable32_shl_at",
                        "VDec.High.rodataTablesOk_readTable32_shl_at_addr",
                        "VDec.High.roTableLookup32_eq_some",
                    ),
                    MemWidth::X64 => (
                        "VDec.High.rodataTablesOk_readTable64_shl_at",
                        "VDec.High.rodataTablesOk_readTable64_shl_at_addr",
                        "VDec.High.roTableLookup64_eq_some",
                    ),
                };
                let hlt_expr = match bound_proof {
                    TableBoundProof::Static(p) => (*p).to_string(),
                    TableBoundProof::Param { bnd_idx, .. } => format!("hro_bnd_{}", bnd_idx),
                };
                let hr = format!("hro_r{}", ui);
                let hl = format!("hro_l{}", ui);
                if *direct_form {
                    writeln!(
                        out,
                        "{}have {} := {} hro {} {} ({}) (hlt := {})",
                        indent, hr, read_fn, req_idx, table_def, pure_idx_expr, hlt_expr
                    )
                    .unwrap();
                } else if let Some(addr) = pure_addr_expr {
                    writeln!(
                        out,
                        "{}have {} := {} hro {} {} ({}) ({}) (hlt := {}) (haddr := by first | rfl | (simp only [BitVec.add_assoc]; rfl) | (rw [BitVec.add_comm]; simp only [BitVec.add_assoc]; rfl))",
                        indent, hr, read_addr_fn, req_idx, table_def, pure_idx_expr, addr, hlt_expr
                    )
                    .unwrap();
                }
                writeln!(
                    out,
                    "{}have {} := {} (tbl := {}) (idx := {}) ({})",
                    indent, hl, lookup_fn, table_def, pure_idx_expr, hlt_expr
                )
                .unwrap();
                dsimp_hyps.push(hr.clone());
                simp_hyps.push(hr);
                simp_hyps.push(hl);
            }
        }
    }
    if !dsimp_hyps.is_empty() {
        writeln!(
            out,
            "{}dsimp only [List.getElem_cons_zero, List.getElem_cons_succ, List.take_succ_cons, List.take_zero, Arm64.MemWidth.bytes] at {}",
            indent,
            dsimp_hyps.join(" ")
        )
        .unwrap();
    }
    if !simp_hyps.is_empty() {
        writeln!(
            out,
            "{}simp only [{}, bind, Option.bind_some, Option.map_some]",
            indent,
            simp_hyps.join(", ")
        )
        .unwrap();
    }
}

fn fmt_high_block_eq_tactics(
    out: &mut String,
    indent: &str,
    stats: &BlockEmitStats,
    prop_ineq: bool,
) {
    fmt_lens_unfold_tactic(out, indent, &stats.used_lenses);
    writeln!(out, "{}try vdec_fuse", indent).unwrap();
    writeln!(out, "{}try vdec_norm", indent).unwrap();
    writeln!(out, "{}try vdec_fuse", indent).unwrap();
    writeln!(out, "{}try simp only [decide_eq_true_eq]", indent).unwrap();
    writeln!(out, "{}try simp only [BitVec.reduceAdd]", indent).unwrap();
    if stats.used_rodata {
        fmt_rodata_rewrites(out, indent, &stats.rodata_uses);
        writeln!(out, "{}try vdec_rodata", indent).unwrap();
    }
    if stats.used_coalesce {
        writeln!(out, "{}try vdec_coalesce", indent).unwrap();
    }
    if prop_ineq {
        writeln!(out, "{}try simp only [decide_eq_true_eq]", indent).unwrap();
        writeln!(out, "{}try simp only [BitVec.reduceAdd]", indent).unwrap();
        writeln!(
            out,
            "{}try (have hadd_le_out : ∀ {{w : Nat}} (x k c2 : BitVec w), (-k).toNat + c2.toNat < 2 ^ w → (c2 ≤ x + k ↔ x < -k ∨ -k + c2 ≤ x) := (fun x k c2 h => by rw [show x + k = x - (-k) from by rw [BitVec.sub_eq_add_neg, BitVec.neg_neg]]; exact VDec.High.ule_sub_iff_outside x (-k) c2 h); simp (discharger := decide) only [hadd_le_out]; try simp only [BitVec.reduceNeg, BitVec.reduceAdd])",
            indent
        )
        .unwrap();
        writeln!(
            out,
            "{}try (have hadd_lt_out : ∀ {{w : Nat}} (x k c2 : BitVec w), (-k).toNat + c2.toNat < 2 ^ w → (c2 < x + k ↔ x < -k ∨ -k + c2 < x) := (fun x k c2 h => by rw [show x + k = x - (-k) from by rw [BitVec.sub_eq_add_neg, BitVec.neg_neg]]; exact VDec.High.ult_sub_iff_outside x (-k) c2 h); simp (discharger := decide) only [hadd_lt_out]; try simp only [BitVec.reduceNeg, BitVec.reduceAdd])",
            indent
        )
        .unwrap();
    }
}

/// Propagate entry parameter struct-pointer annotations across blocks when a parameter is forwarded
/// unchanged to a successor block.
fn propagate_param_structs(
    ir: &IrFn,
    entry_param_structs: &BTreeMap<usize, String>,
) -> Vec<BTreeMap<usize, String>> {
    let mut per_blk: Vec<BTreeMap<usize, String>> = vec![BTreeMap::new(); ir.blocks.len()];
    if entry_param_structs.is_empty() {
        return per_blk;
    }
    per_blk[ir.entry] = entry_param_structs.clone();
    // Simple fixed-point propagation for direct parameter forwarding across jumps/branches.
    let mut changed = true;
    while changed {
        changed = false;
        for bi in 0..ir.blocks.len() {
            if per_blk[bi].is_empty() {
                continue;
            }
            let blk = &ir.blocks[bi];
            // Map each SSA id to the param index it equals (identity only).
            let mut env_len = blk.params.len();
            for op in &blk.ops {
                env_len += match op {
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
                };
            }
            let mut edges: Vec<(usize, &[usize])> = Vec::new();
            match &blk.term {
                Term::Jump { target, args } => edges.push((*target, args.as_slice())),
                Term::CondBr {
                    t_bid,
                    t_args,
                    f_bid,
                    f_args,
                    ..
                } => {
                    edges.push((*t_bid, t_args.as_slice()));
                    edges.push((*f_bid, f_args.as_slice()));
                }
                Term::Switch { cases, .. } => {
                    for (_, tgt, args) in cases {
                        edges.push((*tgt, args.as_slice()));
                    }
                }
                _ => {}
            }
            let src_map = per_blk[bi].clone();
            for (dst, args) in edges {
                for (dst_pi, &db) in args.iter().enumerate() {
                    if db < env_len {
                        let id = env_len - 1 - db;
                        if id < blk.params.len() {
                            if let Some(sname) = src_map.get(&id) {
                                if !per_blk[dst].contains_key(&dst_pi) {
                                    per_blk[dst].insert(dst_pi, sname.clone());
                                    changed = true;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    per_blk
}

// ---------------------------------------------------------------------------
// Dominator tree (Cooper-Harvey-Kennedy) & natural loop nesting forest
// ---------------------------------------------------------------------------

/// Iterative dominator tree over an `IrFn` CFG (Cooper-Harvey-Kennedy 2001).
#[derive(Debug, Clone)]
pub(crate) struct DomTree {
    pub(crate) entry: usize,
    pub(crate) rpo: Vec<usize>,
    pub(crate) rpo_idx: Vec<Option<usize>>,
    pub(crate) idom: Vec<Option<usize>>,
    pub(crate) preds: Vec<Vec<usize>>,
    pub(crate) succs: Vec<Vec<usize>>,
}

impl DomTree {
    /// Returns `true` iff block `a` dominates block `b` in the reachable CFG.
    pub(crate) fn dominates(&self, a: usize, b: usize) -> bool {
        if a >= self.idom.len()
            || b >= self.idom.len()
            || self.rpo_idx[a].is_none()
            || self.rpo_idx[b].is_none()
        {
            return false;
        }
        let mut cur = b;
        loop {
            if cur == a {
                return true;
            }
            if cur == self.entry {
                return false;
            }
            match self.idom[cur] {
                Some(parent) if parent != cur => cur = parent,
                _ => return false,
            }
        }
    }
}

/// Compute the dominator tree of `ir` using the Cooper-Harvey-Kennedy iterative algorithm.
pub(crate) fn compute_dom_tree(ir: &IrFn) -> DomTree {
    let n = ir.blocks.len();
    let mut succs: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (bi, blk) in ir.blocks.iter().enumerate() {
        match &blk.term {
            Term::Jump { target, .. } => {
                if *target < n {
                    succs[bi].push(*target);
                    preds[*target].push(bi);
                }
            }
            Term::CondBr { t_bid, f_bid, .. } => {
                if *t_bid < n {
                    succs[bi].push(*t_bid);
                    preds[*t_bid].push(bi);
                }
                if *f_bid < n && *f_bid != *t_bid {
                    succs[bi].push(*f_bid);
                    preds[*f_bid].push(bi);
                }
            }
            Term::Switch { cases, .. } => {
                for tgt in switch_unique_targets(cases) {
                    if tgt < n {
                        succs[bi].push(tgt);
                        preds[tgt].push(bi);
                    }
                }
            }
            Term::Ret(_)
            | Term::TailCall { .. }
            | Term::CallNoRet { .. }
            | Term::TailCallIndirect { .. }
            | Term::Unreachable => {}
        }
    }

    let mut visited = vec![false; n];
    let mut postorder = Vec::with_capacity(n);
    if ir.entry < n {
        let mut stack: Vec<(usize, usize)> = vec![(ir.entry, 0)];
        visited[ir.entry] = true;
        while let Some((u, idx)) = stack.last_mut() {
            let u_val = *u;
            if *idx < succs[u_val].len() {
                let v = succs[u_val][*idx];
                *idx += 1;
                if !visited[v] {
                    visited[v] = true;
                    stack.push((v, 0));
                }
            } else {
                postorder.push(u_val);
                stack.pop();
            }
        }
    }
    postorder.reverse();
    let rpo = postorder;

    let mut rpo_idx = vec![None; n];
    for (pos, &b) in rpo.iter().enumerate() {
        rpo_idx[b] = Some(pos);
    }

    let mut idom: Vec<Option<usize>> = vec![None; n];
    if ir.entry < n {
        idom[ir.entry] = Some(ir.entry);
    }

    let intersect = |mut b1: usize, mut b2: usize, idom: &[Option<usize>]| -> usize {
        while b1 != b2 {
            while rpo_idx[b1].unwrap() > rpo_idx[b2].unwrap() {
                b1 = idom[b1].unwrap();
            }
            while rpo_idx[b2].unwrap() > rpo_idx[b1].unwrap() {
                b2 = idom[b2].unwrap();
            }
        }
        b1
    };

    let mut changed = true;
    while changed {
        changed = false;
        for &b in rpo.iter().skip(1) {
            let mut new_idom: Option<usize> = None;
            for &p in &preds[b] {
                if idom[p].is_some() {
                    new_idom = Some(match new_idom {
                        None => p,
                        Some(cur) => intersect(p, cur, &idom),
                    });
                }
            }
            if new_idom.is_some() && idom[b] != new_idom {
                idom[b] = new_idom;
                changed = true;
            }
        }
    }

    DomTree {
        entry: ir.entry,
        rpo,
        rpo_idx,
        idom,
        preds,
        succs,
    }
}

/// Natural loop discovered from a dominator-tree back-edge `(latch -> header)`.
#[derive(Debug, Clone)]
pub(crate) struct NaturalLoopNode {
    pub(crate) header: usize,
    #[cfg_attr(not(test), allow(dead_code))]
    pub(crate) latches: Vec<usize>,
    pub(crate) body: BTreeSet<usize>,
    pub(crate) parent: Option<usize>,
    pub(crate) children: Vec<usize>,
    pub(crate) depth: usize,
}

/// Detect all natural loops and build the loop nesting forest from the dominator tree.
///
/// Returned loops are ordered innermost-first (`(body.len(), header)` ascending).
pub(crate) fn detect_natural_loop_forest(ir: &IrFn) -> (DomTree, Vec<NaturalLoopNode>) {
    let dom = compute_dom_tree(ir);
    let mut header_latches: BTreeMap<usize, Vec<usize>> = BTreeMap::new();

    for &u in &dom.rpo {
        for &h in &dom.succs[u] {
            if dom.dominates(h, u) {
                header_latches.entry(h).or_default().push(u);
            }
        }
    }

    let mut loops: Vec<NaturalLoopNode> = Vec::with_capacity(header_latches.len());
    for (header, mut latches) in header_latches {
        latches.sort_unstable();
        latches.dedup();
        let mut body = BTreeSet::new();
        body.insert(header);
        let mut worklist = Vec::new();
        for &u in &latches {
            if body.insert(u) {
                worklist.push(u);
            }
        }
        while let Some(w) = worklist.pop() {
            for &p in &dom.preds[w] {
                if dom.rpo_idx[p].is_some() && body.insert(p) {
                    worklist.push(p);
                }
            }
        }
        loops.push(NaturalLoopNode {
            header,
            latches,
            body,
            parent: None,
            children: Vec::new(),
            depth: 0,
        });
    }

    // Order innermost-first so every loop's immediate parent has a strictly larger index.
    loops.sort_by_key(|l| (l.body.len(), l.header));
    let m = loops.len();
    for i in 0..m {
        let hi = loops[i].header;
        let len_i = loops[i].body.len();
        for j in (i + 1)..m {
            if loops[j].body.len() > len_i && loops[j].body.contains(&hi) {
                loops[i].parent = Some(j);
                loops[j].children.push(i);
                break;
            }
        }
    }
    // Compute nesting depths outermost-first.
    for i in (0..m).rev() {
        loops[i].depth = match loops[i].parent {
            None => 0,
            Some(p) => loops[p].depth + 1,
        };
    }

    (dom, loops)
}

// ---------------------------------------------------------------------------
// Acyclic `if-then-else` diamond folding
// ---------------------------------------------------------------------------

struct DiamondFold {
    t_bid: usize,
    f_bid: usize,
    join_bid: usize,
}

fn pure_op_is_ite(op: &PureOp) -> bool {
    matches!(
        op,
        PureOp::Csel32(_)
            | PureOp::Csel64(_)
            | PureOp::Csinc32(_)
            | PureOp::Csinc64(_)
            | PureOp::Csinv32(_)
            | PureOp::Csinv64(_)
            | PureOp::Csneg32(_)
            | PureOp::Csneg64(_)
            | PureOp::Ccmp32(_, _)
            | PureOp::Ccmp64(_, _)
            | PureOp::Ccmn32(_, _)
            | PureOp::Ccmn64(_, _)
    )
}

fn is_small_pure_straight_branch(
    blk: &BasicBlock,
    allow_sym: bool,
    allow_alloca: bool,
) -> Option<usize> {
    let Term::Jump { target, .. } = blk.term else {
        return None;
    };
    if blk.ops.len() > 8 {
        return None;
    }
    for op in &blk.ops {
        match op {
            Op::Pure(p, _) => {
                if pure_op_is_ite(p) {
                    return None;
                }
                if matches!(p, PureOp::SymAddr(_, _)) && !allow_sym {
                    return None;
                }
                if matches!(p, PureOp::AllocaAddr(_, _)) && !allow_alloca {
                    return None;
                }
            }
            _ => return None,
        }
    }
    Some(target)
}

fn detect_acyclic_diamond(
    ir: &IrFn,
    bi: usize,
    allow_sym: bool,
    allow_alloca: bool,
) -> Option<DiamondFold> {
    let Term::CondBr { t_bid, f_bid, .. } = ir.blocks[bi].term else {
        return None;
    };
    if t_bid == f_bid || t_bid == bi || f_bid == bi {
        return None;
    }
    let jt = is_small_pure_straight_branch(&ir.blocks[t_bid], allow_sym, allow_alloca)?;
    let jf = is_small_pure_straight_branch(&ir.blocks[f_bid], allow_sym, allow_alloca)?;
    if jt != jf || jt == bi || jt == t_bid || jt == f_bid {
        return None;
    }
    if ir.blocks[jt].params.is_empty() {
        return None;
    }
    Some(DiamondFold {
        t_bid,
        f_bid,
        join_bid: jt,
    })
}

/// Symbolically evaluate a small pure straight-line branch block into a single expression
/// (scalar when `join_params.len() == 1`, tuple otherwise) for the join block's parameters.
fn eval_diamond_branch_expr(
    branch_blk: &BasicBlock,
    in_args: &[usize],
    parent_env: &[HighVal],
    join_params: &[ParamTy],
    prefix: &str,
) -> Result<String> {
    let mut benv: Vec<HighVal> = Vec::with_capacity(branch_blk.params.len() + branch_blk.ops.len());
    let mut lets: Vec<(String, String, String)> = Vec::new();
    for (&db, &ty) in in_args.iter().zip(branch_blk.params.iter()) {
        let v = lookup_high(parent_env, db)?;
        benv.push(HighVal {
            expr: coerce_to(v, ty),
            ty,
            is_atom: true,
            origin: v.origin.clone(),
            flag_def: v.flag_def.clone(),
            rodata_origin: v.rodata_origin.clone(),
            scaled_index: v.scaled_index.clone(),
        });
    }
    let analysis = analyze_block(branch_blk);
    for op in &branch_blk.ops {
        let Op::Pure(p, args) = op else {
            bail!("diamond branch contains non-pure op");
        };
        let id = benv.len();
        let res = eval_high_pure_op(p, args, &benv)?;
        if !analysis.live[id] || analysis.flag_fully_fused[id] || res.is_atom {
            benv.push(HighVal {
                expr: res.expr,
                ty: res.ty,
                is_atom: true,
                origin: res.origin,
                flag_def: res.flag_def,
                rodata_origin: res.rodata_origin,
                scaled_index: res.scaled_index,
            });
        } else {
            let vname = format!("{}{}", prefix, id);
            lets.push((vname.clone(), lean_ty(res.ty).to_string(), res.expr));
            benv.push(HighVal {
                expr: vname,
                ty: res.ty,
                is_atom: true,
                origin: res.origin,
                flag_def: res.flag_def,
                rodata_origin: res.rodata_origin,
                scaled_index: res.scaled_index,
            });
        }
    }
    let Term::Jump { args: out_args, .. } = &branch_blk.term else {
        bail!("diamond branch missing Jump terminator");
    };
    let mut out_exprs: Vec<String> = Vec::with_capacity(join_params.len());
    for (&db, &ty) in out_args.iter().zip(join_params.iter()) {
        out_exprs.push(coerce_to(lookup_high(&benv, db)?, ty));
    }
    let body = if out_exprs.len() == 1 {
        out_exprs[0].clone()
    } else {
        format!("({})", out_exprs.join(", "))
    };
    if lets.is_empty() {
        Ok(body)
    } else if lets.len() == 1 && lets[0].0 == body {
        Ok(lets[0].2.clone())
    } else {
        let let_strs: Vec<String> = lets
            .iter()
            .map(|(nm, ty, rhs)| format!("let {} : {} := {}", nm, ty, rhs))
            .collect();
        Ok(format!("({}; {})", let_strs.join("; "), body))
    }
}

// ---------------------------------------------------------------------------
// Acyclic HighIR emission
// ---------------------------------------------------------------------------

fn emit_high_acyclic(
    fn_name: &str,
    ir: &IrFn,
    plan: &HighPlan,
    opts: &HighEmitOptions<'_>,
) -> Result<String> {
    let is_state = plan.has_store || plan.ret_shape == RetShape::Void;
    let is_monadic = is_state
        || plan.uses_mem
        || plan.uses_sym
        || plan.ret_shape == RetShape::PairI64
        || plan.has_unreachable;
    let ro_name = if is_state { "ro" } else { "mem" };

    let ret_ty = match (is_state, is_monadic, plan.ret_shape) {
        (false, false, RetShape::SingleI64) => "BitVec 64",
        (false, true, RetShape::SingleI64) => "Option (BitVec 64)",
        (false, true, RetShape::PairI64) => "Option (BitVec 64 × BitVec 64)",
        (true, _, RetShape::Void) => "Option (List RWRegion)",
        (true, _, RetShape::SingleI64) => "Option (BitVec 64 × List RWRegion)",
        (true, _, RetShape::PairI64) => "Option (BitVec 64 × BitVec 64 × List RWRegion)",
        _ => bail!("--emit-high: unsupported return shape"),
    };

    let param_names = opts.hints.resolve_param_names(ir.params.len());
    let per_blk_structs = propagate_param_structs(ir, &opts.hints.param_structs);

    let mut s = String::new();
    writeln!(s, "/-! ## High-Level Fused View (`--emit-high`) -/\n").unwrap();

    let mut defs_buf = String::new();
    let mut rodata_plan = RodataPlan::new();
    let mut blk_stats: Vec<BlockEmitStats> = vec![BlockEmitStats::default(); ir.blocks.len()];
    let mut blk_succs: Vec<Vec<usize>> = vec![Vec::new(); ir.blocks.len()];
    let mut blk_prop_ineq: Vec<bool> = vec![false; ir.blocks.len()];
    let mut blk_diamond: Vec<Option<(usize, usize)>> = vec![None; ir.blocks.len()];

    for &bi in &plan.rev_topo {
        let blk = &ir.blocks[bi];
        let analysis = analyze_block(blk);
        let has_mem = if is_state {
            block_has_mem(blk)
        } else {
            block_has_load(blk)
        };

        let mut env: Vec<HighVal> = Vec::with_capacity(analysis.live.len());
        let mut param_binders: Vec<String> = Vec::new();
        for (pi, &ty) in blk.params.iter().enumerate() {
            let base_nm = if bi == ir.entry {
                param_names[pi].clone()
            } else {
                format!("p{}", pi)
            };
            let pname = if analysis.live[pi] {
                base_nm
            } else {
                format!("_{}", base_nm)
            };
            param_binders.push(format!("({} : {})", pname, lean_ty(ty)));
            env.push(HighVal::plain(pname, ty, true, ValOrigin::Param(pi), None));
        }

        let mut ops_buf = String::new();
        let mut stats = BlockEmitStats {
            allow_coalesce: is_state,
            allow_param_table_bounds: bi == ir.entry,
            ..Default::default()
        };
        emit_high_block_ops(
            &mut ops_buf,
            "  ",
            fn_name,
            blk,
            &analysis,
            &mut env,
            is_state,
            ro_name,
            opts,
            &per_blk_structs[bi],
            Some(&mut rodata_plan),
            &mut stats,
        )?;
        blk_stats[bi] = stats;

        let fmt_call = |target: usize, args: &[usize], env: &[HighVal]| -> Result<String> {
            let mut parts = Vec::new();
            if is_state {
                if plan.uses_sym {
                    parts.push("symAddr".to_string());
                }
                if plan.uses_mem {
                    parts.push("ro".to_string());
                }
            } else if is_monadic {
                parts.push("symAddr".to_string());
                parts.push("mem".to_string());
            }
            for (&db, &ty) in args.iter().zip(ir.blocks[target].params.iter()) {
                parts.push(coerce_to(lookup_high(env, db)?, ty));
            }
            if is_state {
                parts.push("rw".to_string());
            }
            if parts.is_empty() {
                Ok(format!("{}HighBlk{}", fn_name, target))
            } else {
                Ok(format!("{}HighBlk{} {}", fn_name, target, parts.join(" ")))
            }
        };

        let mut tail_buf = String::new();
        match &blk.term {
            Term::Ret(args) => {
                let ret_expr = fmt_ret_expr(args, &env, plan.ret_shape, is_state, is_monadic)?;
                writeln!(tail_buf, "  {}", ret_expr).unwrap();
            }
            Term::Jump { target, args } => {
                blk_succs[bi].push(*target);
                writeln!(tail_buf, "  {}", fmt_call(*target, args, &env)?).unwrap();
            }
            Term::CondBr {
                cond,
                t_bid,
                t_args,
                f_bid,
                f_args,
            } => {
                let cond_expr = emit_high_cond_expr(cond, &env, false)?;
                if cond_uses_prop_ineq(cond, &env) || ops_use_prop_ineq(blk) {
                    blk_prop_ineq[bi] = true;
                }
                let allow_sym = if is_state { plan.uses_sym } else { is_monadic };
                let diamond = if !has_mem && !ops_use_prop_ineq(blk) {
                    detect_acyclic_diamond(ir, bi, allow_sym, false)
                } else {
                    None
                };
                if let Some(df) = diamond {
                    let join_params = &ir.blocks[df.join_bid].params;
                    let t_expr = eval_diamond_branch_expr(
                        &ir.blocks[df.t_bid],
                        t_args,
                        &env,
                        join_params,
                        "dt_",
                    )?;
                    let f_expr = eval_diamond_branch_expr(
                        &ir.blocks[df.f_bid],
                        f_args,
                        &env,
                        join_params,
                        "df_",
                    )?;
                    let mut join_parts = Vec::new();
                    if is_state {
                        if plan.uses_sym {
                            join_parts.push("symAddr".to_string());
                        }
                        if plan.uses_mem {
                            join_parts.push("ro".to_string());
                        }
                    } else if is_monadic {
                        join_parts.push("symAddr".to_string());
                        join_parts.push("mem".to_string());
                    }
                    if join_params.len() == 1 {
                        writeln!(
                            tail_buf,
                            "  let j0 : {} := if {} then {} else {}",
                            lean_ty(join_params[0]),
                            cond_expr,
                            t_expr,
                            f_expr
                        )
                        .unwrap();
                        join_parts.push("j0".to_string());
                    } else {
                        let jnames: Vec<String> =
                            (0..join_params.len()).map(|i| format!("j{}", i)).collect();
                        let jtys: Vec<&str> = join_params.iter().map(|&t| lean_ty(t)).collect();
                        writeln!(
                            tail_buf,
                            "  let ({}) : {} := if {} then {} else {}",
                            jnames.join(", "),
                            jtys.join(" × "),
                            cond_expr,
                            t_expr,
                            f_expr
                        )
                        .unwrap();
                        join_parts.extend(jnames);
                    }
                    if is_state {
                        join_parts.push("rw".to_string());
                    }
                    writeln!(
                        tail_buf,
                        "  {}HighBlk{} {}",
                        fn_name,
                        df.join_bid,
                        join_parts.join(" ")
                    )
                    .unwrap();
                    blk_succs[bi].push(df.join_bid);
                    blk_diamond[bi] = Some((df.t_bid, df.f_bid));
                } else {
                    blk_succs[bi].push(*t_bid);
                    if f_bid != t_bid {
                        blk_succs[bi].push(*f_bid);
                    }
                    writeln!(tail_buf, "  if {} then", cond_expr).unwrap();
                    writeln!(tail_buf, "    {}", fmt_call(*t_bid, t_args, &env)?).unwrap();
                    writeln!(tail_buf, "  else").unwrap();
                    writeln!(tail_buf, "    {}", fmt_call(*f_bid, f_args, &env)?).unwrap();
                }
            }
            Term::Switch { scrut, cases } => {
                for tgt in switch_unique_targets(cases) {
                    blk_succs[bi].push(tgt);
                }
                let scrut_expr = coerce_as64(lookup_high(&env, *scrut)?);
                writeln!(tail_buf, "  match {} with", scrut_expr).unwrap();
                for (k, tgt, args) in cases {
                    writeln!(tail_buf, "  | 0x{:x}#64 => {}", k, fmt_call(*tgt, args, &env)?)
                        .unwrap();
                }
                writeln!(tail_buf, "  | _ => none").unwrap();
            }
            Term::Unreachable => {
                writeln!(tail_buf, "  none").unwrap();
            }
            other => bail!("--emit-high: unexpected terminator {:?}", other),
        }
        if ops_use_prop_ineq(blk) {
            blk_prop_ineq[bi] = true;
        }
        let pruned_ops = prune_dead_pure_lets(&ops_buf, &tail_buf);
        let mut used_idents = BTreeSet::new();
        collect_ident_tokens(&pruned_ops, &mut used_idents);
        collect_ident_tokens(&tail_buf, &mut used_idents);

        let mut binders: Vec<String> = Vec::new();
        if is_state {
            if plan.uses_sym {
                let nm = if used_idents.contains("symAddr") {
                    "symAddr"
                } else {
                    "_symAddr"
                };
                binders.push(format!("({} : SymId → BitVec 64)", nm));
            }
            if plan.uses_mem {
                let nm = if used_idents.contains("ro") {
                    "ro"
                } else {
                    "_ro"
                };
                binders.push(format!("({} : List ReadRegion)", nm));
            }
        } else if is_monadic {
            let sn = if used_idents.contains("symAddr") {
                "symAddr"
            } else {
                "_symAddr"
            };
            let mn = if used_idents.contains("mem") {
                "mem"
            } else {
                "_mem"
            };
            binders.push(format!("({} : SymId → BitVec 64)", sn));
            binders.push(format!("({} : List ReadRegion)", mn));
        }
        binders.extend(param_binders);
        if is_state {
            let rw_nm = if used_idents.contains("rw") {
                "rw"
            } else {
                "_rw"
            };
            binders.push(format!("({} : List RWRegion)", rw_nm));
        }

        let do_suffix = if has_mem { " do" } else { "" };
        if binders.is_empty() {
            writeln!(
                defs_buf,
                "@[expose] def {}HighBlk{} : {} :={}",
                fn_name, bi, ret_ty, do_suffix
            )
            .unwrap();
        } else {
            writeln!(
                defs_buf,
                "@[expose] def {}HighBlk{} {} : {} :={}",
                fn_name,
                bi,
                binders.join(" "),
                ret_ty,
                do_suffix
            )
            .unwrap();
        }
        defs_buf.push_str(&pruned_ops);
        defs_buf.push_str(&tail_buf);
        writeln!(defs_buf).unwrap();
    }

    if !rodata_plan.tables.is_empty() {
        s.push_str(&rodata_plan.emit_table_defs(fn_name));
        s.push('\n');
    }
    s.push_str(&defs_buf);

    // Top-level `<fn>High` with DWARF / CLI parameter names.
    let mut top_binders = Vec::new();
    let mut top_args = Vec::new();
    if is_state {
        if plan.uses_sym {
            top_binders.push("(symAddr : SymId → BitVec 64)".to_string());
            top_args.push("symAddr".to_string());
        }
        if plan.uses_mem {
            top_binders.push("(ro : List ReadRegion)".to_string());
            top_args.push("ro".to_string());
        }
    } else if is_monadic {
        top_binders.push("(symAddr : SymId → BitVec 64)".to_string());
        top_binders.push("(mem : List ReadRegion)".to_string());
        top_args.push("symAddr".to_string());
        top_args.push("mem".to_string());
    }
    for (ai, &ty) in ir.params.iter().enumerate() {
        top_binders.push(format!("({} : {})", param_names[ai], lean_ty(ty)));
        top_args.push(param_names[ai].clone());
    }
    if is_state {
        top_binders.push("(rw : List RWRegion)".to_string());
        top_args.push("rw".to_string());
    }

    if top_binders.is_empty() {
        writeln!(s, "@[expose] def {}High : {} :=", fn_name, ret_ty).unwrap();
        writeln!(s, "  {}HighBlk{}\n", fn_name, ir.entry).unwrap();
    } else {
        writeln!(
            s,
            "@[expose] def {}High {} : {} :=",
            fn_name,
            top_binders.join(" "),
            ret_ty
        )
        .unwrap();
        writeln!(s, "  {}HighBlk{} {}\n", fn_name, ir.entry, top_args.join(" ")).unwrap();
    }

    let rodata_req_prop = rodata_plan.emit_req_prop("symAddr", ro_name);
    let any_coalesce = is_state && blk_stats.iter().any(|st| st.used_coalesce);
    let mut ctx_thm_args = Vec::new();
    if is_state {
        if plan.uses_sym {
            ctx_thm_args.push("symAddr".to_string());
        }
        if plan.uses_mem {
            ctx_thm_args.push("ro".to_string());
        }
    } else if is_monadic {
        ctx_thm_args.push("symAddr".to_string());
        ctx_thm_args.push("mem".to_string());
    }

    // Per-block equivalence lemmas `<fn>HighBlk<bi>_eq_pure` in reverse topological order.
    for &bi in &plan.rev_topo {
        let blk = &ir.blocks[bi];
        let mut binders = Vec::new();
        let mut call_args = Vec::new();
        if is_state {
            if plan.uses_sym {
                binders.push("(symAddr : SymId → BitVec 64)".to_string());
                call_args.push("symAddr".to_string());
            }
            if plan.uses_mem {
                binders.push("(ro : List ReadRegion)".to_string());
                call_args.push("ro".to_string());
            }
        } else if is_monadic {
            binders.push("(symAddr : SymId → BitVec 64)".to_string());
            binders.push("(mem : List ReadRegion)".to_string());
            call_args.push("symAddr".to_string());
            call_args.push("mem".to_string());
        }
        if let Some(ref req) = rodata_req_prop {
            binders.push(format!("(hro : {})", req));
        }
        for (pi, &ty) in blk.params.iter().enumerate() {
            let nm = format!("p{}", pi);
            binders.push(format!("({} : {})", nm, lean_ty(ty)));
            call_args.push(nm);
        }
        for (bnd_idx, (pi, tbl_def)) in blk_stats[bi].rodata_param_bounds.iter().enumerate() {
            binders.push(format!(
                "(hro_bnd_{} : p{}.toNat < {}.length)",
                bnd_idx, pi, tbl_def
            ));
        }
        if is_state {
            binders.push("(rw : List RWRegion)".to_string());
            call_args.push("rw".to_string());
            if any_coalesce {
                binders.push("(hcoal : VDec.High.SingleRegionRw rw)".to_string());
            }
        }
        let args_str = call_args.join(" ");
        let lhs = if args_str.is_empty() {
            format!("{}HighBlk{}", fn_name, bi)
        } else {
            format!("{}HighBlk{} {}", fn_name, bi, args_str)
        };
        let rhs = if args_str.is_empty() {
            format!("{}PureBlk{}", fn_name, bi)
        } else {
            format!("{}PureBlk{} {}", fn_name, bi, args_str)
        };

        if binders.is_empty() {
            writeln!(s, "private theorem {}HighBlk{}_eq_pure :", fn_name, bi).unwrap();
        } else {
            writeln!(
                s,
                "private theorem {}HighBlk{}_eq_pure {} :",
                fn_name,
                bi,
                binders.join(" ")
            )
            .unwrap();
        }
        writeln!(s, "    {} = {} := by", lhs, rhs).unwrap();
        if let Some((tb, fb)) = blk_diamond[bi] {
            writeln!(
                s,
                "  dsimp only [{}HighBlk{}, {}PureBlk{}, {}PureBlk{}, {}PureBlk{}]",
                fn_name, bi, fn_name, bi, fn_name, tb, fn_name, fb
            )
            .unwrap();
        } else {
            writeln!(s, "  dsimp only [{}HighBlk{}, {}PureBlk{}]", fn_name, bi, fn_name, bi)
                .unwrap();
        }
        fmt_high_block_eq_tactics(&mut s, "  ", &blk_stats[bi], blk_prop_ineq[bi]);
        if any_coalesce && !blk_stats[bi].used_coalesce {
            writeln!(s, "  try vdec_coalesce").unwrap();
        }
        if !blk_succs[bi].is_empty() {
            let succ_lemmas: Vec<String> = blk_succs[bi]
                .iter()
                .map(|&succ| {
                    if rodata_req_prop.is_some() {
                        let mut app = ctx_thm_args.clone();
                        app.push("hro".to_string());
                        format!("{}HighBlk{}_eq_pure {}", fn_name, succ, app.join(" "))
                    } else {
                        format!("{}HighBlk{}_eq_pure", fn_name, succ)
                    }
                })
                .collect();
            writeln!(s, "  simp only [{}]", succ_lemmas.join(", ")).unwrap();
        }
        if blk_diamond[bi].is_some() {
            writeln!(s, "  split <;> simp only [*, Bool.false_eq_true, ↓reduceIte]").unwrap();
        }
        writeln!(s, "  try rfl\n").unwrap();
    }

    // Top-level `<fn>High_eq_pure`.
    let args_str = top_args.join(" ");
    let top_lhs = if args_str.is_empty() {
        format!("{}High", fn_name)
    } else {
        format!("{}High {}", fn_name, args_str)
    };
    let top_rhs = if args_str.is_empty() {
        format!("{}Pure", fn_name)
    } else {
        format!("{}Pure {}", fn_name, args_str)
    };
    let mut top_thm_binders = top_binders.clone();
    if let Some(ref req) = rodata_req_prop {
        top_thm_binders.push(format!("(hro : {})", req));
    }
    for (bnd_idx, (pi, tbl_def)) in blk_stats[ir.entry].rodata_param_bounds.iter().enumerate() {
        top_thm_binders.push(format!(
            "(hro_bnd_{} : {}.toNat < {}.length)",
            bnd_idx, param_names[*pi], tbl_def
        ));
    }
    if any_coalesce {
        top_thm_binders.push("(hcoal : VDec.High.SingleRegionRw rw)".to_string());
    }
    let mut entry_thm_args = Vec::new();
    let n_ctx = ctx_thm_args.len();
    entry_thm_args.extend(top_args[..n_ctx].iter().cloned());
    if rodata_req_prop.is_some() {
        entry_thm_args.push("hro".to_string());
    }
    let n_params = ir.params.len();
    entry_thm_args.extend(top_args[n_ctx..n_ctx + n_params].iter().cloned());
    for bnd_idx in 0..blk_stats[ir.entry].rodata_param_bounds.len() {
        entry_thm_args.push(format!("hro_bnd_{}", bnd_idx));
    }
    entry_thm_args.extend(top_args[n_ctx + n_params..].iter().cloned());
    if any_coalesce {
        entry_thm_args.push("hcoal".to_string());
    }
    if top_thm_binders.is_empty() {
        writeln!(s, "theorem {}High_eq_pure :", fn_name).unwrap();
        writeln!(s, "    {} = {} :=", top_lhs, top_rhs).unwrap();
        writeln!(s, "  {}HighBlk{}_eq_pure\n", fn_name, ir.entry).unwrap();
    } else {
        writeln!(
            s,
            "theorem {}High_eq_pure {} :",
            fn_name,
            top_thm_binders.join(" ")
        )
        .unwrap();
        writeln!(s, "    {} = {} :=", top_lhs, top_rhs).unwrap();
        writeln!(
            s,
            "  {}HighBlk{}_eq_pure {}\n",
            fn_name,
            ir.entry,
            entry_thm_args.join(" ")
        )
        .unwrap();
    }

    Ok(s)
}

// ---------------------------------------------------------------------------
// Cyclic HighIR emission (non-mutual per-SCC `Nat.rec` + structured loops)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
enum LoopExitKind {
    /// Every exit from the loop is either a direct `Term::Ret` or a jump to an empty-ops
    /// `Term::Ret` exit block (`exit_fuel == 0` if all direct, `1` if any empty-ops `Ret` block).
    RetDirect { exit_fuel: usize },
    /// Every exit jumps to a single non-trivial external block `exit_bid`.
    SingleExitBlock(usize),
    /// Multiple distinct exit targets (any combination of direct `Ret` and external blocks).
    MultiExit {
        has_ret: bool,
        exit_blocks: Vec<usize>,
    },
}

#[derive(Debug, Clone)]
struct MultiBlockLoopPlan {
    header: usize,
    body: BTreeSet<usize>,
    /// Internal blocks of `body` in reverse topological order (internal leaves first, `header` last)
    /// after cutting back-edges to `header`.
    internal_rev_topo: Vec<usize>,
    /// Maximum CFG hops within `body` from block `bi` to a back-edge or loop exit (at least 1).
    dist: BTreeMap<usize, usize>,
    /// `dist[header]`: maximum flat-CFG fuel steps consumed by one iteration of the loop.
    max_step_fuel: usize,
    exit_kind: LoopExitKind,
}

#[derive(Debug, Clone)]
enum NaturalLoop {
    /// Single-block do-while self-loop `h` branching back to `h` on `back_on_true` or exiting.
    SelfLoop {
        header: usize,
        back_on_true: bool,
    },
    /// Two-block pre-tested while loop: pure `header` branches to `body` (on `body_on_true`) or exits,
    /// and `body` unconditionally jumps back to `header`.
    HeaderBody {
        header: usize,
        body: usize,
        body_on_true: bool,
    },
    /// General multi-block natural loop with acyclic internal body (supports `if`/`else`/`break`/`continue`,
    /// nested inner loops, and multiple exits), structured via `VDec.High.whileStepFuel`.
    MultiBlock(MultiBlockLoopPlan),
}

fn is_trivial_ret_block(blk: &BasicBlock) -> bool {
    blk.ops.is_empty() && matches!(blk.term, Term::Ret(_))
}

fn build_multiblock_loop_plan(
    ir: &IrFn,
    dom: &DomTree,
    node: &NaturalLoopNode,
    allow_tail_calls: bool,
) -> Option<MultiBlockLoopPlan> {
    let h = node.header;
    let body = &node.body;
    // Verify single-entry: every reachable predecessor outside `body` entering `body` must target `h`.
    for &bi in body {
        if bi == h {
            continue;
        }
        for &p in &dom.preds[bi] {
            if dom.rpo_idx[p].is_some() && !body.contains(&p) {
                return None;
            }
        }
    }

    // Build internal DAG on `body` (cutting back-edges to `h`).
    let mut out_deg: BTreeMap<usize, usize> = BTreeMap::new();
    let mut int_preds: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for &bi in body {
        out_deg.insert(bi, 0);
        int_preds.insert(bi, Vec::new());
    }
    let mut direct_ret = false;
    let mut exit_blocks = BTreeSet::new();

    for &bi in body {
        match &ir.blocks[bi].term {
            Term::Jump { target, .. } => {
                if *target != h && body.contains(target) {
                    *out_deg.get_mut(&bi).unwrap() += 1;
                    int_preds.get_mut(target).unwrap().push(bi);
                } else if !body.contains(target) {
                    exit_blocks.insert(*target);
                }
            }
            Term::CondBr { t_bid, f_bid, .. } => {
                let mut seen = BTreeSet::new();
                for &tgt in &[*t_bid, *f_bid] {
                    if !seen.insert(tgt) {
                        continue;
                    }
                    if tgt != h && body.contains(&tgt) {
                        *out_deg.get_mut(&bi).unwrap() += 1;
                        int_preds.get_mut(&tgt).unwrap().push(bi);
                    } else if !body.contains(&tgt) {
                        exit_blocks.insert(tgt);
                    }
                }
            }
            Term::Switch { cases, .. } => {
                for tgt in switch_unique_targets(cases) {
                    if tgt != h && body.contains(&tgt) {
                        *out_deg.get_mut(&bi).unwrap() += 1;
                        int_preds.get_mut(&tgt).unwrap().push(bi);
                    } else if !body.contains(&tgt) {
                        exit_blocks.insert(tgt);
                    }
                }
            }
            Term::Ret(_) => direct_ret = true,
            Term::TailCall { .. }
            | Term::CallNoRet { .. }
            | Term::TailCallIndirect { .. } => {
                if !allow_tail_calls {
                    return None;
                }
            }
            Term::Unreachable => {}
        }
    }

    // Kahn reverse-topological sort on internal DAG.
    let mut q: VecDeque<usize> = out_deg
        .iter()
        .filter(|&(_, &deg)| deg == 0)
        .map(|(&b, _)| b)
        .collect();
    let mut internal_rev_topo = Vec::with_capacity(body.len());
    while let Some(u) = q.pop_front() {
        internal_rev_topo.push(u);
        for &p in &int_preds[&u] {
            let deg = out_deg.get_mut(&p).unwrap();
            *deg -= 1;
            if *deg == 0 {
                q.push_back(p);
            }
        }
    }
    if internal_rev_topo.len() != body.len() {
        // Contains an inner cycle; inner loops are handled as their own `NaturalLoopNode`s.
        return None;
    }

    // Compute max hops within `body` from each block to latch/exit.
    let mut dist: BTreeMap<usize, usize> = BTreeMap::new();
    for &bi in &internal_rev_topo {
        let d = match &ir.blocks[bi].term {
            Term::Jump { target, .. } => {
                if *target != h && body.contains(target) {
                    1 + dist[target]
                } else {
                    1
                }
            }
            Term::CondBr { t_bid, f_bid, .. } => {
                let dt = if *t_bid != h && body.contains(t_bid) {
                    1 + dist[t_bid]
                } else {
                    1
                };
                let df = if *f_bid != h && body.contains(f_bid) {
                    1 + dist[f_bid]
                } else {
                    1
                };
                dt.max(df)
            }
            Term::Switch { cases, .. } => cases
                .iter()
                .map(|&(_, tgt, _)| {
                    if tgt != h && body.contains(&tgt) {
                        1 + dist[&tgt]
                    } else {
                        1
                    }
                })
                .max()
                .unwrap_or(1),
            Term::Ret(_)
            | Term::TailCall { .. }
            | Term::CallNoRet { .. }
            | Term::TailCallIndirect { .. }
            | Term::Unreachable => 1,
        };
        dist.insert(bi, d);
    }
    let max_step_fuel = dist[&h];

    let all_exits_trivial_ret =
        !exit_blocks.is_empty() && exit_blocks.iter().all(|&e| is_trivial_ret_block(&ir.blocks[e]));
    let exit_kind = if (direct_ret && exit_blocks.is_empty()) || all_exits_trivial_ret {
        LoopExitKind::RetDirect {
            exit_fuel: if exit_blocks.is_empty() { 0 } else { 1 },
        }
    } else if !direct_ret && exit_blocks.len() == 1 {
        LoopExitKind::SingleExitBlock(*exit_blocks.iter().next().unwrap())
    } else {
        LoopExitKind::MultiExit {
            has_ret: direct_ret,
            exit_blocks: exit_blocks.into_iter().collect(),
        }
    };

    Some(MultiBlockLoopPlan {
        header: h,
        body: body.clone(),
        internal_rev_topo,
        dist,
        max_step_fuel,
        exit_kind,
    })
}

fn classify_natural_loop(ir: &IrFn, dom: &DomTree, node: &NaturalLoopNode) -> Option<NaturalLoop> {
    let h = node.header;
    if node.body.len() == 1 {
        if let Term::CondBr { t_bid, f_bid, .. } = ir.blocks[h].term {
            if t_bid == h && f_bid != h {
                return Some(NaturalLoop::SelfLoop {
                    header: h,
                    back_on_true: true,
                });
            }
            if f_bid == h && t_bid != h {
                return Some(NaturalLoop::SelfLoop {
                    header: h,
                    back_on_true: false,
                });
            }
        }
    } else if node.body.len() == 2 {
        let b = *node.body.iter().find(|&&x| x != h).unwrap();
        if !block_has_mem(&ir.blocks[h]) {
            if let (Term::CondBr { t_bid, f_bid, .. }, Term::Jump { target, .. }) =
                (&ir.blocks[h].term, &ir.blocks[b].term)
            {
                if *target == h {
                    if *t_bid == b && *f_bid != h && *f_bid != b {
                        return Some(NaturalLoop::HeaderBody {
                            header: h,
                            body: b,
                            body_on_true: true,
                        });
                    }
                    if *f_bid == b && *t_bid != h && *t_bid != b {
                        return Some(NaturalLoop::HeaderBody {
                            header: h,
                            body: b,
                            body_on_true: false,
                        });
                    }
                }
            }
        }
    }
    build_multiblock_loop_plan(ir, dom, node, false).map(NaturalLoop::MultiBlock)
}

fn loop_state_tuple_type(params: &[ParamTy], is_state: bool) -> String {
    let mut tys: Vec<&str> = params.iter().map(|&t| lean_ty(t)).collect();
    if is_state {
        tys.push("List RWRegion");
    }
    if tys.is_empty() {
        "Unit".to_string()
    } else if tys.len() == 1 {
        tys[0].to_string()
    } else {
        tys.join(" × ")
    }
}

fn fmt_tuple_pat(names: &[String]) -> String {
    if names.is_empty() {
        "()".to_string()
    } else if names.len() == 1 {
        names[0].clone()
    } else {
        format!("({})", names.join(", "))
    }
}

fn fmt_rcases_tuple_pat(names: &[String]) -> String {
    if names.is_empty() {
        "⟨⟩".to_string()
    } else if names.len() == 1 {
        names[0].clone()
    } else {
        format!("⟨{}⟩", names.join(", "))
    }
}

fn fmt_tuple_projs(var: &str, count: usize) -> Vec<String> {
    if count == 0 {
        return Vec::new();
    }
    if count == 1 {
        return vec![var.to_string()];
    }
    let mut out = Vec::with_capacity(count);
    for i in 0..count {
        let mut s = var.to_string();
        for _ in 0..i {
            s.push_str(".2");
        }
        if i + 1 < count {
            s.push_str(".1");
        }
        out.push(s);
    }
    out
}

fn fmt_app(name: &str, args: &[String]) -> String {
    if args.is_empty() {
        name.to_string()
    } else {
        format!("{} {}", name, args.join(" "))
    }
}

fn inner_ret_ty(is_state: bool, ret_shape: RetShape) -> Result<&'static str> {
    match (is_state, ret_shape) {
        (false, RetShape::SingleI64) => Ok("BitVec 64"),
        (false, RetShape::PairI64) => Ok("BitVec 64 × BitVec 64"),
        (true, RetShape::Void) => Ok("List RWRegion"),
        (true, RetShape::SingleI64) => Ok("BitVec 64 × List RWRegion"),
        (true, RetShape::PairI64) => Ok("BitVec 64 × BitVec 64 × List RWRegion"),
        _ => bail!("--emit-high: unsupported cyclic inner return shape"),
    }
}

fn fmt_inner_ret_expr(
    args: &[usize],
    env: &[HighVal],
    ret_shape: RetShape,
    is_state: bool,
) -> Result<String> {
    match (is_state, ret_shape) {
        (false, RetShape::SingleI64) => Ok(coerce_as64(lookup_high(env, args[0])?)),
        (false, RetShape::PairI64) => Ok(format!(
            "({}, {})",
            coerce_as64(lookup_high(env, args[0])?),
            coerce_as64(lookup_high(env, args[1])?)
        )),
        (true, RetShape::Void) => Ok("rw".to_string()),
        (true, RetShape::SingleI64) => Ok(format!(
            "({}, rw)",
            coerce_as64(lookup_high(env, args[0])?)
        )),
        (true, RetShape::PairI64) => Ok(format!(
            "({}, {}, rw)",
            coerce_as64(lookup_high(env, args[0])?),
            coerce_as64(lookup_high(env, args[1])?)
        )),
        _ => bail!("--emit-high: unsupported cyclic inner ret expr"),
    }
}

fn count_block_option_binds(blk: &BasicBlock, is_state: bool) -> usize {
    let mut n = 0usize;
    for op in &blk.ops {
        match op {
            Op::Load { .. } | Op::LoadD { .. } | Op::LoadPair64 { .. } => n += 1,
            Op::Store { .. } | Op::StorePair64 { .. } if is_state => n += 1,
            _ => {}
        }
    }
    n
}

fn ident_occurs(code: &str, ident: &str) -> bool {
    let bytes = code.as_bytes();
    let ib = ident.as_bytes();
    if ib.is_empty() || ib.len() > bytes.len() {
        return false;
    }
    let is_ident_byte = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    let mut i = 0;
    while let Some(pos) = code[i..].find(ident) {
        let abs = i + pos;
        let before_ok = abs == 0 || !is_ident_byte(bytes[abs - 1]);
        let after_ok = abs + ib.len() == bytes.len() || !is_ident_byte(bytes[abs + ib.len()]);
        if before_ok && after_ok {
            return true;
        }
        i = abs + 1;
    }
    false
}

fn fmt_ctx_bind_for_body(plan: &HighPlan, ro_name: &str, body: &str) -> String {
    let mut binders = Vec::new();
    if plan.uses_sym {
        let nm = if ident_occurs(body, "symAddr") {
            "symAddr"
        } else {
            "_symAddr"
        };
        binders.push(format!("({} : SymId → BitVec 64)", nm));
    }
    if plan.uses_mem {
        let nm = if ident_occurs(body, ro_name) {
            ro_name.to_string()
        } else {
            format!("_{}", ro_name)
        };
        binders.push(format!("({} : List ReadRegion)", nm));
    }
    if binders.is_empty() {
        String::new()
    } else {
        format!("{} ", binders.join(" "))
    }
}

fn fmt_cont_ty(params: &[ParamTy], is_state: bool, ret_ty: &str) -> String {
    let mut parts: Vec<&str> = params.iter().map(|&t| lean_ty(t)).collect();
    if is_state {
        parts.push("List RWRegion");
    }
    parts.push(ret_ty);
    parts.join(" → ")
}

/// LICM read-only context vs. mutable state partition for a structured multi-block natural loop.
///
/// When a loop header carries `>= 4` state fields and at least one field is provably read-only
/// across every backedge to the header (plus at least one mutable field), the emitter factors
/// invariant fields into a named `structure <Prefix>Ctx` and mutable fields into a compact
/// `structure <Prefix>State`, replacing anonymous giant tuples with `whileStepFuelCtx` /
/// `whileStepMCtx`.
struct LoopCtxSplit {
    /// Header param indices provably invariant across every backedge to the header.
    inv_params: Vec<usize>,
    /// Header param indices that mutate (or cannot be proved invariant) across backedges.
    mut_params: Vec<usize>,
    /// True iff `is_state` is true and no block in the loop mutates memory or invokes calls.
    rw_is_inv: bool,
    /// For each block `bi` in the loop body, maps `pi` -> `Some(hi)` if `bi`'s param `pi`
    /// is provably equal to invariant header param `hi ∈ inv_params` on all intra-loop paths.
    blk_inv_param: BTreeMap<usize, Vec<Option<usize>>>,
}

impl LoopCtxSplit {
    /// Whether `bi`'s parameter `pi` is replaced by `ctx.p<hi>`.
    fn inv_header_for(&self, bi: usize, pi: usize) -> Option<usize> {
        self.blk_inv_param
            .get(&bi)
            .and_then(|v| v.get(pi))
            .copied()
            .flatten()
    }

    /// Number of non-invariant block parameters passed explicitly to `bi` (excluding `rw`).
    fn mut_param_count(&self, ir: &IrFn, bi: usize) -> usize {
        (0..ir.blocks[bi].params.len())
            .filter(|&pi| self.inv_header_for(bi, pi).is_none())
            .count()
    }

    /// Emit `structure <ctx_name>` and `structure <st_name>` declarations.
    fn emit_structs(
        &self,
        s: &mut String,
        ctx_name: &str,
        st_name: &str,
        hblk: &BasicBlock,
        is_state: bool,
    ) {
        writeln!(s, "structure {} where", ctx_name).unwrap();
        for &hi in &self.inv_params {
            writeln!(s, "  p{} : {}", hi, lean_ty(hblk.params[hi])).unwrap();
        }
        if self.rw_is_inv {
            writeln!(s, "  rw : List RWRegion").unwrap();
        }
        writeln!(s).unwrap();

        writeln!(s, "structure {} where", st_name).unwrap();
        for &hj in &self.mut_params {
            writeln!(s, "  p{} : {}", hj, lean_ty(hblk.params[hj])).unwrap();
        }
        if is_state && !self.rw_is_inv {
            writeln!(s, "  rw : List RWRegion").unwrap();
        }
        writeln!(s).unwrap();
    }

    /// Format a `⟨...⟩` constructor for `<st_name>` from mutable field expressions.
    fn fmt_state_ctor(vals: &[String]) -> String {
        format!("⟨{}⟩", vals.join(", "))
    }

    /// Format projections `st.p<m0>`, `st.p<m1>`, ... (and `st.rw` if `is_state && !rw_is_inv`).
    fn fmt_state_projs(&self, st_var: &str, is_state: bool) -> Vec<String> {
        let mut out: Vec<String> = self
            .mut_params
            .iter()
            .map(|&hj| format!("{}.p{}", st_var, hj))
            .collect();
        if is_state && !self.rw_is_inv {
            out.push(format!("{}.rw", st_var));
        }
        out
    }

    /// Format the full header parameter list (`ctx.p<hi>` for invariants, `<st_var>.p<hj>` for
    /// mutables, plus `ctx.rw` / `<st_var>.rw` when `is_state`).
    fn fmt_hdr_args_from_ctx_state(
        &self,
        hblk: &BasicBlock,
        ctx_var: &str,
        st_var: &str,
        is_state: bool,
    ) -> Vec<String> {
        let inv_set: BTreeSet<usize> = self.inv_params.iter().copied().collect();
        let mut args = Vec::with_capacity(hblk.params.len() + usize::from(is_state));
        for hi in 0..hblk.params.len() {
            if inv_set.contains(&hi) {
                args.push(format!("{}.p{}", ctx_var, hi));
            } else {
                args.push(format!("{}.p{}", st_var, hi));
            }
        }
        if is_state {
            if self.rw_is_inv {
                args.push(format!("{}.rw", ctx_var));
            } else {
                args.push(format!("{}.rw", st_var));
            }
        }
        args
    }
}

fn op_env_push_count(op: &Op) -> usize {
    match op {
        Op::Pure(..)
        | Op::Load { .. }
        | Op::LoadD { .. }
        | Op::LoadQ { .. }
        | Op::LoadAtomic { .. }
        | Op::AtomicRmw { .. }
        | Op::Cas { .. }
        | Op::Stxr { .. }
        | Op::Undef64 => 1,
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

fn block_writes_mem(blk: &BasicBlock) -> bool {
    blk.ops.iter().any(|op| {
        matches!(
            op,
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
                | Op::CallIndirect { .. }
        )
    })
}

/// Analyze a multi-block natural loop for LICM read-only header parameters and read-only `rw`.
fn analyze_loop_ctx_split(
    ir: &IrFn,
    mb: &MultiBlockLoopPlan,
    is_state: bool,
) -> Option<LoopCtxSplit> {
    let h = mb.header;
    let hblk = &ir.blocks[h];
    let total_fields = hblk.params.len() + usize::from(is_state);
    if total_fields < 4 {
        return None;
    }

    let mut raw_origin: BTreeMap<usize, Vec<Option<usize>>> = BTreeMap::new();
    raw_origin.insert(h, (0..hblk.params.len()).map(Some).collect());
    let mut visited_internal: BTreeSet<usize> = BTreeSet::new();
    visited_internal.insert(h);

    let mut backedge_ok = vec![true; hblk.params.len()];
    let mut seen_backedge = false;

    for &bi in mb.internal_rev_topo.iter().rev() {
        let blk = &ir.blocks[bi];
        let p_orig = raw_origin
            .get(&bi)
            .cloned()
            .unwrap_or_else(|| vec![None; blk.params.len()]);
        let env_len = blk.params.len() + blk.ops.iter().map(op_env_push_count).sum::<usize>();
        let resolve_db = |db: usize| -> Option<usize> {
            let idx = env_len.checked_sub(1 + db)?;
            if idx < blk.params.len() {
                p_orig[idx]
            } else {
                None
            }
        };

        let mut edges: Vec<(usize, &[usize])> = Vec::new();
        match &blk.term {
            Term::Jump { target, args } => edges.push((*target, args.as_slice())),
            Term::CondBr {
                t_bid,
                t_args,
                f_bid,
                f_args,
                ..
            } => {
                edges.push((*t_bid, t_args.as_slice()));
                edges.push((*f_bid, f_args.as_slice()));
            }
            Term::Switch { cases, .. } => {
                for (_, tgt, args) in cases {
                    edges.push((*tgt, args.as_slice()));
                }
            }
            _ => {}
        }

        for (tgt, args) in edges {
            if tgt == h {
                seen_backedge = true;
                for (hi, &db) in args.iter().enumerate() {
                    if resolve_db(db) != Some(hi) {
                        backedge_ok[hi] = false;
                    }
                }
            } else if mb.body.contains(&tgt) {
                let tgt_blk = &ir.blocks[tgt];
                let cands: Vec<Option<usize>> = args
                    .iter()
                    .enumerate()
                    .map(|(pi, &db)| {
                        resolve_db(db).filter(|&hi| tgt_blk.params[pi] == hblk.params[hi])
                    })
                    .collect();
                if visited_internal.insert(tgt) {
                    raw_origin.insert(tgt, cands);
                } else if let Some(existing) = raw_origin.get_mut(&tgt) {
                    for (slot, cand) in existing.iter_mut().zip(cands.into_iter()) {
                        if *slot != cand {
                            *slot = None;
                        }
                    }
                }
            }
        }
    }

    if !seen_backedge {
        return None;
    }

    let inv_params: Vec<usize> = (0..hblk.params.len())
        .filter(|&hi| backedge_ok[hi])
        .collect();
    let mut_params: Vec<usize> = (0..hblk.params.len())
        .filter(|&hi| !backedge_ok[hi])
        .collect();
    let rw_is_inv = is_state && !mb.body.iter().any(|&bi| block_writes_mem(&ir.blocks[bi]));

    let n_inv = inv_params.len() + usize::from(rw_is_inv);
    let n_mut = mut_params.len() + usize::from(is_state && !rw_is_inv);
    if n_inv == 0 || n_mut == 0 {
        return None;
    }

    let inv_set: BTreeSet<usize> = inv_params.iter().copied().collect();
    let mut blk_inv_param = BTreeMap::new();
    for &bi in &mb.body {
        let orig = raw_origin
            .get(&bi)
            .cloned()
            .unwrap_or_else(|| vec![None; ir.blocks[bi].params.len()]);
        let filtered = orig
            .into_iter()
            .map(|o| o.filter(|hi| inv_set.contains(hi)))
            .collect();
        blk_inv_param.insert(bi, filtered);
    }

    Some(LoopCtxSplit {
        inv_params,
        mut_params,
        rw_is_inv,
        blk_inv_param,
    })
}

#[allow(clippy::too_many_arguments)]
fn emit_natural_loop_helper(
    s: &mut String,
    fn_name: &str,
    loop_suffix: &str,
    nat_loop: &NaturalLoop,
    ir: &IrFn,
    plan: &HighPlan,
    is_state: bool,
    ro_name: &str,
    opts: &HighEmitOptions<'_>,
    per_blk_structs: &[BTreeMap<usize, String>],
    mut rodata_plan: Option<&mut RodataPlan>,
    blk_emitted_binds: &mut [Option<usize>],
) -> Result<()> {
    let mut ctx_binders = Vec::new();
    let mut ctx_args = Vec::new();
    if plan.uses_sym {
        ctx_binders.push("(symAddr : SymId → BitVec 64)".to_string());
        ctx_args.push("symAddr".to_string());
    }
    if plan.uses_mem {
        ctx_binders.push(format!("({} : List ReadRegion)", ro_name));
        ctx_args.push(ro_name.to_string());
    }
    let ctx_bind_str = if ctx_binders.is_empty() {
        String::new()
    } else {
        format!("{} ", ctx_binders.join(" "))
    };
    let loop_name = format!("{}HighLoop{}", fn_name, loop_suffix);

    match nat_loop {
        NaturalLoop::SelfLoop {
            header,
            back_on_true,
        } => {
            let header = *header;
            let back_on_true = *back_on_true;
            let blk = &ir.blocks[header];
            let analysis = analyze_block(blk);
            let state_ty = loop_state_tuple_type(&blk.params, is_state);
            let mut st_names: Vec<String> = (0..blk.params.len())
                .map(|pi| format!("s{}", pi))
                .collect();
            if is_state {
                st_names.push("rw".to_string());
            }
            let st_pat = fmt_tuple_pat(&st_names);

            let mut env: Vec<HighVal> = blk
                .params
                .iter()
                .enumerate()
                .map(|(pi, &ty)| HighVal::plain(format!("s{}", pi), ty, true, ValOrigin::Param(pi), None))
                .collect();

            let Term::CondBr {
                cond,
                t_args,
                f_args,
                ..
            } = &blk.term
            else {
                return Ok(());
            };
            let back_args = if back_on_true { t_args } else { f_args };

            let mut ops_buf = String::new();
            let mut stats = BlockEmitStats::default();
            emit_high_block_ops(
                &mut ops_buf,
                "    ",
                fn_name,
                blk,
                &analysis,
                &mut env,
                is_state,
                ro_name,
                opts,
                &per_blk_structs[header],
                rodata_plan.as_deref_mut(),
                &mut stats,
            )?;
            let cond_bool = emit_high_cond_expr(cond, &env, true)?;
            let cont_expr = if back_on_true {
                cond_bool
            } else {
                norm::negate_lean_guard(&cond_bool)
            };
            let mut next_vals: Vec<String> = back_args
                .iter()
                .zip(blk.params.iter())
                .map(|(&db, &ty)| Ok(coerce_to(lookup_high(&env, db)?, ty)))
                .collect::<Result<Vec<_>>>()?;
            if is_state {
                next_vals.push("rw".to_string());
            }
            let next_tuple = fmt_tuple_pat(&next_vals);
            let tail_line = format!("    some ({}, {})\n", cont_expr, next_tuple);
            let mut step_body = prune_dead_pure_lets(&ops_buf, &tail_line);
            step_body.push_str(&tail_line);
            let step_ctx_bind_str = fmt_ctx_bind_for_body(plan, ro_name, &step_body);

            writeln!(
                s,
                "/-- Structured `VDec.High.whileFuel` loop step for natural self-loop at block {}. -/",
                header
            )
            .unwrap();
            writeln!(
                s,
                "@[expose] def {}HighLoop{}Step {}: Bool × ({}) → Option (Bool × ({}))",
                fn_name, loop_suffix, step_ctx_bind_str, state_ty, state_ty
            )
            .unwrap();
            writeln!(s, "  | (_, {}) => do", st_pat).unwrap();
            s.push_str(&step_body);
            writeln!(s).unwrap();

            let step_app = fmt_app(&format!("{}Step", loop_name), &ctx_args);
            writeln!(
                s,
                "@[expose] def {} {}(fuel : Nat) (init : {}) : Option ({}) :=",
                loop_name, ctx_bind_str, state_ty, state_ty
            )
            .unwrap();
            writeln!(
                s,
                "  (VDec.High.whileFuel (fun st => st.1) ({}) fuel (true, init)).map Prod.snd\n",
                step_app
            )
            .unwrap();

            if let Some(info) = nat_loops::detect_counted_loop(ir, header, &[header], true) {
                let cfg = NatLoopEmitConfig {
                    loop_name: &loop_name,
                    ctx_binders: &ctx_binders,
                    ctx_args: &ctx_args,
                    header_params: &blk.params,
                    is_state,
                    mode: NatLoopEmitMode::ForRange,
                    custom_step_body: None,
                };
                s.push_str(&nat_loops::emit_nat_loop_defs(&info, &cfg));
                s.push_str(&nat_loops::emit_for_range_bridge(&info, &cfg));
            }
        }
        NaturalLoop::HeaderBody {
            header,
            body,
            body_on_true,
        } => {
            let header = *header;
            let body = *body;
            let body_on_true = *body_on_true;
            let hblk = &ir.blocks[header];
            let bblk = &ir.blocks[body];
            let h_analysis = analyze_block(hblk);
            let b_analysis = analyze_block(bblk);
            let state_ty = loop_state_tuple_type(&hblk.params, is_state);

            let mut st_names: Vec<String> = (0..hblk.params.len())
                .map(|pi| format!("s{}", pi))
                .collect();
            if is_state {
                st_names.push("rw".to_string());
            }
            let st_pat = fmt_tuple_pat(&st_names);

            let mut h_env: Vec<HighVal> = hblk
                .params
                .iter()
                .enumerate()
                .map(|(pi, &ty)| HighVal::plain(format!("s{}", pi), ty, true, ValOrigin::Param(pi), None))
                .collect();

            let mut cond_body = String::new();
            let mut h_stats = BlockEmitStats::default();
            emit_high_block_ops(
                &mut cond_body,
                "    ",
                fn_name,
                hblk,
                &h_analysis,
                &mut h_env,
                false,
                ro_name,
                opts,
                &per_blk_structs[header],
                rodata_plan.as_deref_mut(),
                &mut h_stats,
            )?;
            let Term::CondBr {
                cond,
                t_args,
                f_args,
                ..
            } = &hblk.term
            else {
                return Ok(());
            };
            let to_body_args = if body_on_true { t_args } else { f_args };
            let cond_bool = emit_high_cond_expr(cond, &h_env, true)?;
            if body_on_true {
                writeln!(cond_body, "    {}\n", cond_bool).unwrap();
            } else {
                writeln!(cond_body, "    {}\n", norm::negate_lean_guard(&cond_bool)).unwrap();
            }
            let cond_ctx_bind_str = fmt_ctx_bind_for_body(plan, ro_name, &cond_body);
            let mut cond_st_names: Vec<String> = (0..hblk.params.len())
                .map(|pi| {
                    let nm = format!("s{}", pi);
                    if ident_occurs(&cond_body, &nm) {
                        nm
                    } else {
                        format!("_s{}", pi)
                    }
                })
                .collect();
            if is_state {
                cond_st_names.push("_rw".to_string());
            }
            let cond_st_pat = fmt_tuple_pat(&cond_st_names);

            writeln!(
                s,
                "/-- Structured `VDec.High.whileFuel` guard for natural loop (header {}, body {}). -/",
                header, body
            )
            .unwrap();
            writeln!(
                s,
                "@[expose] def {}HighLoop{}Cond {} : ({}) → Bool",
                fn_name, loop_suffix, cond_ctx_bind_str, state_ty
            )
            .unwrap();
            writeln!(s, "  | {} =>", cond_st_pat).unwrap();
            s.push_str(&cond_body);

            let mut body_body = String::new();
            let mut h_env2: Vec<HighVal> = hblk
                .params
                .iter()
                .enumerate()
                .map(|(pi, &ty)| HighVal::plain(format!("s{}", pi), ty, true, ValOrigin::Param(pi), None))
                .collect();
            let mut h_stats2 = BlockEmitStats::default();
            emit_high_block_ops(
                &mut body_body,
                "    ",
                fn_name,
                hblk,
                &h_analysis,
                &mut h_env2,
                false,
                ro_name,
                opts,
                &per_blk_structs[header],
                rodata_plan.as_deref_mut(),
                &mut h_stats2,
            )?;
            let mut b_env: Vec<HighVal> = Vec::with_capacity(bblk.params.len());
            for (pi, (&db, &ty)) in to_body_args.iter().zip(bblk.params.iter()).enumerate() {
                let bname = format!("b{}", pi);
                let val_expr = coerce_to(lookup_high(&h_env2, db)?, ty);
                writeln!(body_body, "    let {} : {} := {}", bname, lean_ty(ty), val_expr).unwrap();
                b_env.push(HighVal::plain(bname, ty, true, ValOrigin::Param(pi), None));
            }
            let mut b_stats = BlockEmitStats::default();
            emit_high_block_ops(
                &mut body_body,
                "    ",
                fn_name,
                bblk,
                &b_analysis,
                &mut b_env,
                is_state,
                ro_name,
                opts,
                &per_blk_structs[body],
                rodata_plan.as_deref_mut(),
                &mut b_stats,
            )?;
            let Term::Jump { args: back_args, .. } = &bblk.term else {
                return Ok(());
            };
            let mut next_vals: Vec<String> = back_args
                .iter()
                .zip(hblk.params.iter())
                .map(|(&db, &ty)| Ok(coerce_to(lookup_high(&b_env, db)?, ty)))
                .collect::<Result<Vec<_>>>()?;
            if is_state {
                next_vals.push("rw".to_string());
            }
            writeln!(body_body, "    some {}\n", fmt_tuple_pat(&next_vals)).unwrap();
            let body_ctx_bind_str = fmt_ctx_bind_for_body(plan, ro_name, &body_body);

            writeln!(
                s,
                "@[expose] def {}HighLoop{}Body {} : ({}) → Option ({})",
                fn_name, loop_suffix, body_ctx_bind_str, state_ty, state_ty
            )
            .unwrap();
            writeln!(s, "  | {} => do", st_pat).unwrap();
            s.push_str(&body_body);

            let cond_app = fmt_app(&format!("{}Cond", loop_name), &ctx_args);
            let body_app = fmt_app(&format!("{}Body", loop_name), &ctx_args);
            writeln!(
                s,
                "@[expose] def {} {}(fuel : Nat) (init : {}) : Option ({}) :=",
                loop_name, ctx_bind_str, state_ty, state_ty
            )
            .unwrap();
            writeln!(
                s,
                "  VDec.High.whileFuel ({}) ({}) fuel init\n",
                cond_app, body_app
            )
            .unwrap();

            if let Some(info) = nat_loops::detect_counted_loop(ir, header, &[header, body], false) {
                let cfg = NatLoopEmitConfig {
                    loop_name: &loop_name,
                    ctx_binders: &ctx_binders,
                    ctx_args: &ctx_args,
                    header_params: &hblk.params,
                    is_state,
                    mode: NatLoopEmitMode::ForRange,
                    custom_step_body: None,
                };
                s.push_str(&nat_loops::emit_nat_loop_defs(&info, &cfg));
                s.push_str(&nat_loops::emit_for_range_bridge(&info, &cfg));
            }
        }
        NaturalLoop::MultiBlock(mb) => {
            let h = mb.header;
            let hblk = &ir.blocks[h];
            let split = analyze_loop_ctx_split(ir, mb, is_state);
            let ctx_ty_name = format!("{}HighLoop{}Ctx", fn_name, loop_suffix);
            let st_ty_name = format!("{}HighLoop{}State", fn_name, loop_suffix);
            if let Some(sp) = &split {
                sp.emit_structs(s, &ctx_ty_name, &st_ty_name, hblk, is_state);
            }
            let state_ty = if split.is_some() {
                st_ty_name.clone()
            } else {
                loop_state_tuple_type(&hblk.params, is_state)
            };
            let rw_is_inv = split.as_ref().is_some_and(|sp| sp.rw_is_inv);
            let res_ty = match &mb.exit_kind {
                LoopExitKind::RetDirect { .. } => {
                    inner_ret_ty(is_state, plan.ret_shape)?.to_string()
                }
                LoopExitKind::SingleExitBlock(e) => {
                    loop_state_tuple_type(&ir.blocks[*e].params, is_state)
                }
                LoopExitKind::MultiExit {
                    has_ret,
                    exit_blocks,
                } => {
                    let exit_ty_name = format!("{}HighLoop{}Exit", fn_name, loop_suffix);
                    writeln!(s, "inductive {} where", exit_ty_name).unwrap();
                    if *has_ret {
                        writeln!(
                            s,
                            "  | ret (v : {})",
                            inner_ret_ty(is_state, plan.ret_shape)?
                        )
                        .unwrap();
                    }
                    for &e in exit_blocks {
                        writeln!(
                            s,
                            "  | exit{} (st : {})",
                            e,
                            loop_state_tuple_type(&ir.blocks[e].params, is_state)
                        )
                        .unwrap();
                    }
                    writeln!(s).unwrap();
                    exit_ty_name
                }
            };
            let step_ret_ty = format!("Option (VDec.High.LoopStep ({}) ({}))", state_ty, res_ty);

            // Emit internal block step helpers in reverse topological order of the loop body DAG.
            for &bi in &mb.internal_rev_topo {
                let blk = &ir.blocks[bi];
                let analysis = analyze_block(blk);
                let has_mem = if is_state {
                    block_has_mem(blk)
                } else {
                    block_has_load(blk)
                };
                let calls_internal = match &blk.term {
                    Term::Jump { target, .. } => *target != h && mb.body.contains(target),
                    Term::CondBr { t_bid, f_bid, .. } => {
                        (*t_bid != h && mb.body.contains(t_bid))
                            || (*f_bid != h && mb.body.contains(f_bid))
                    }
                    Term::Switch { cases, .. } => cases
                        .iter()
                        .any(|&(_, tgt, _)| tgt != h && mb.body.contains(&tgt)),
                    _ => false,
                };
                let has_exit_edge = match &blk.term {
                    Term::Ret(_) => true,
                    Term::Jump { target, .. } => !mb.body.contains(target),
                    Term::CondBr { t_bid, f_bid, .. } => {
                        !mb.body.contains(t_bid) || !mb.body.contains(f_bid)
                    }
                    Term::Switch { cases, .. } => {
                        cases.iter().any(|&(_, tgt, _)| !mb.body.contains(&tgt))
                    }
                    Term::Unreachable => false,
                    _ => false,
                };
                let uses_sym = block_uses_sym(blk, &analysis.live) || calls_internal;
                let uses_ro = block_has_load(blk) || calls_internal;

                let mut binders = Vec::new();
                if plan.uses_sym {
                    binders.push(format!(
                        "({} : SymId → BitVec 64)",
                        if uses_sym { "symAddr" } else { "_symAddr" }
                    ));
                }
                if plan.uses_mem {
                    binders.push(format!(
                        "({} : List ReadRegion)",
                        if uses_ro {
                            ro_name.to_string()
                        } else {
                            format!("_{}", ro_name)
                        }
                    ));
                }
                let mut env: Vec<HighVal> = Vec::with_capacity(analysis.live.len());
                let mut param_binders = Vec::new();
                for (pi, &ty) in blk.params.iter().enumerate() {
                    if let Some(hi) = split.as_ref().and_then(|sp| sp.inv_header_for(bi, pi)) {
                        env.push(HighVal::plain(
                            format!("ctx.p{}", hi),
                            ty,
                            true,
                            ValOrigin::Param(pi),
                            None,
                        ));
                    } else {
                        let pname = if analysis.live[pi] {
                            format!("p{}", pi)
                        } else {
                            format!("_p{}", pi)
                        };
                        param_binders.push(format!("({} : {})", pname, lean_ty(ty)));
                        env.push(HighVal::plain(pname, ty, true, ValOrigin::Param(pi), None));
                    }
                }
                if is_state && !rw_is_inv {
                    let rw_nm = if matches!(blk.term, Term::Unreachable) && !has_mem {
                        "_rw"
                    } else {
                        "rw"
                    };
                    param_binders.push(format!("({} : List RWRegion)", rw_nm));
                }

                let mut ops_buf = String::new();
                let mut stats = BlockEmitStats::default();
                emit_high_block_ops(
                    &mut ops_buf,
                    "  ",
                    fn_name,
                    blk,
                    &analysis,
                    &mut env,
                    is_state,
                    ro_name,
                    opts,
                    &per_blk_structs[bi],
                    rodata_plan.as_deref_mut(),
                    &mut stats,
                )?;
                blk_emitted_binds[bi] = Some(stats.emitted_binds);

                let rw_expr = if rw_is_inv { "ctx.rw" } else { "rw" };
                let fmt_edge = |target: usize, args: &[usize], env: &[HighVal]| -> Result<String> {
                    if target == h {
                        // Back-edge (`continue`)
                        if let Some(sp) = &split {
                            let mut vals: Vec<String> = sp
                                .mut_params
                                .iter()
                                .map(|&hj| {
                                    Ok(coerce_to(lookup_high(env, args[hj])?, hblk.params[hj]))
                                })
                                .collect::<Result<Vec<_>>>()?;
                            if is_state && !rw_is_inv {
                                vals.push("rw".to_string());
                            }
                            Ok(format!("some (.cont {})", LoopCtxSplit::fmt_state_ctor(&vals)))
                        } else {
                            let mut vals: Vec<String> = args
                                .iter()
                                .zip(hblk.params.iter())
                                .map(|(&db, &ty)| Ok(coerce_to(lookup_high(env, db)?, ty)))
                                .collect::<Result<Vec<_>>>()?;
                            if is_state {
                                vals.push("rw".to_string());
                            }
                            Ok(format!("some (.cont {})", fmt_tuple_pat(&vals)))
                        }
                    } else if mb.body.contains(&target) {
                        // Internal forward edge within loop body
                        let mut parts = ctx_args.clone();
                        if split.is_some() {
                            parts.push("ctx".to_string());
                        }
                        for (pi, (&db, &ty)) in
                            args.iter().zip(ir.blocks[target].params.iter()).enumerate()
                        {
                            if split
                                .as_ref()
                                .and_then(|sp| sp.inv_header_for(target, pi))
                                .is_some()
                            {
                                continue;
                            }
                            parts.push(coerce_to(lookup_high(env, db)?, ty));
                        }
                        if is_state && !rw_is_inv {
                            parts.push("rw".to_string());
                        }
                        Ok(fmt_app(
                            &format!("{}HighLoop{}Blk{}", fn_name, loop_suffix, target),
                            &parts,
                        ))
                    } else {
                        // Loop exit edge (`break` / loop exit)
                        match &mb.exit_kind {
                            LoopExitKind::RetDirect { .. } => {
                                let eblk = &ir.blocks[target];
                                let Term::Ret(ret_dbs) = &eblk.term else {
                                    bail!("expected trivial Ret exit block {}", target);
                                };
                                let k = eblk.params.len();
                                let mapped: Vec<usize> = ret_dbs
                                    .iter()
                                    .map(|&db| args[k - 1 - db])
                                    .collect();
                                let rv =
                                    fmt_inner_ret_expr(&mapped, env, plan.ret_shape, is_state)?;
                                Ok(format!("some (.done {})", rv))
                            }
                            LoopExitKind::SingleExitBlock(_) => {
                                let mut vals: Vec<String> = args
                                    .iter()
                                    .zip(ir.blocks[target].params.iter())
                                    .map(|(&db, &ty)| Ok(coerce_to(lookup_high(env, db)?, ty)))
                                    .collect::<Result<Vec<_>>>()?;
                                if is_state {
                                    vals.push(rw_expr.to_string());
                                }
                                Ok(format!("some (.done {})", fmt_tuple_pat(&vals)))
                            }
                            LoopExitKind::MultiExit { .. } => {
                                let mut vals: Vec<String> = args
                                    .iter()
                                    .zip(ir.blocks[target].params.iter())
                                    .map(|(&db, &ty)| Ok(coerce_to(lookup_high(env, db)?, ty)))
                                    .collect::<Result<Vec<_>>>()?;
                                if is_state {
                                    vals.push(rw_expr.to_string());
                                }
                                Ok(format!(
                                    "some (.done (.exit{} {}))",
                                    target,
                                    fmt_tuple_pat(&vals)
                                ))
                            }
                        }
                    }
                };

                let mut tail_buf = String::new();
                match &blk.term {
                    Term::Ret(args) => {
                        let rv = fmt_inner_ret_expr(args, &env, plan.ret_shape, is_state)?;
                        match &mb.exit_kind {
                            LoopExitKind::MultiExit { .. } => {
                                writeln!(tail_buf, "  some (.done (.ret {}))", rv).unwrap();
                            }
                            _ => {
                                writeln!(tail_buf, "  some (.done {})", rv).unwrap();
                            }
                        }
                    }
                    Term::Jump { target, args } => {
                        writeln!(tail_buf, "  {}", fmt_edge(*target, args, &env)?).unwrap();
                    }
                    Term::CondBr {
                        cond,
                        t_bid,
                        t_args,
                        f_bid,
                        f_args,
                    } => {
                        let cond_expr = emit_high_cond_expr(cond, &env, false)?;
                        writeln!(tail_buf, "  if {} then", cond_expr).unwrap();
                        writeln!(tail_buf, "    {}", fmt_edge(*t_bid, t_args, &env)?).unwrap();
                        writeln!(tail_buf, "  else").unwrap();
                        writeln!(tail_buf, "    {}", fmt_edge(*f_bid, f_args, &env)?).unwrap();
                    }
                    Term::Switch { scrut, cases } => {
                        let scrut_expr = coerce_as64(lookup_high(&env, *scrut)?);
                        writeln!(tail_buf, "  match {} with", scrut_expr).unwrap();
                        for (k, tgt, args) in cases {
                            writeln!(
                                tail_buf,
                                "  | 0x{:x}#64 => {}",
                                k,
                                fmt_edge(*tgt, args, &env)?
                            )
                            .unwrap();
                        }
                        writeln!(tail_buf, "  | _ => none").unwrap();
                    }
                    Term::Unreachable => {
                        writeln!(tail_buf, "  none").unwrap();
                    }
                    other => bail!("--emit-high: unexpected terminator {:?} in loop", other),
                }
                let pruned_ops = prune_dead_pure_lets(&ops_buf, &tail_buf);
                let mut body_buf = String::new();
                if rw_is_inv
                    && (has_mem
                        || matches!(blk.term, Term::Ret(_))
                        || (has_exit_edge && matches!(mb.exit_kind, LoopExitKind::RetDirect { .. })))
                {
                    writeln!(body_buf, "  let rw := ctx.rw").unwrap();
                }
                body_buf.push_str(&pruned_ops);
                body_buf.push_str(&tail_buf);

                if split.is_some() {
                    let uses_ctx = body_buf.contains("ctx");
                    binders.push(format!(
                        "({} : {})",
                        if uses_ctx { "ctx" } else { "_ctx" },
                        ctx_ty_name
                    ));
                }
                binders.extend(param_binders);

                let do_suffix = if has_mem { " do" } else { "" };
                if binders.is_empty() {
                    writeln!(
                        s,
                        "@[expose] def {}HighLoop{}Blk{} : {} :={}",
                        fn_name, loop_suffix, bi, step_ret_ty, do_suffix
                    )
                    .unwrap();
                } else {
                    writeln!(
                        s,
                        "@[expose] def {}HighLoop{}Blk{} {} : {} :={}",
                        fn_name,
                        loop_suffix,
                        bi,
                        binders.join(" "),
                        step_ret_ty,
                        do_suffix
                    )
                    .unwrap();
                }
                s.push_str(&body_buf);
                writeln!(s).unwrap();
            }

            // Emit `<fn>HighLoop<suffix>Step` and `<fn>HighLoop<suffix>` using `whileStepFuel` /
            // `whileStepFuelCtx`.
            if let Some(sp) = &split {
                let mut hdr_call_args = ctx_args.clone();
                hdr_call_args.push("ctx".to_string());
                hdr_call_args.extend(sp.fmt_state_projs("st", is_state));
                writeln!(
                    s,
                    "/-- Structured `VDec.High.whileStepFuelCtx` loop step for multi-block natural loop at header {} ({} blocks, {} invariant / {} mutable fields). -/",
                    h,
                    mb.body.len(),
                    sp.inv_params.len() + usize::from(rw_is_inv),
                    sp.mut_params.len() + usize::from(is_state && !rw_is_inv)
                )
                .unwrap();
                writeln!(
                    s,
                    "@[expose] def {}HighLoop{}Step {}(ctx : {}) (st : {}) : {} :=",
                    fn_name, loop_suffix, ctx_bind_str, ctx_ty_name, state_ty, step_ret_ty
                )
                .unwrap();
                writeln!(
                    s,
                    "  {}\n",
                    fmt_app(
                        &format!("{}HighLoop{}Blk{}", fn_name, loop_suffix, h),
                        &hdr_call_args
                    )
                )
                .unwrap();

                let step_app =
                    fmt_app(&format!("{}HighLoop{}Step", fn_name, loop_suffix), &ctx_args);
                writeln!(
                    s,
                    "@[expose] def {}HighLoop{} {}(ctx : {}) (fuel : Nat) (init : {}) : Option ({}) :=",
                    fn_name, loop_suffix, ctx_bind_str, ctx_ty_name, state_ty, res_ty
                )
                .unwrap();
                writeln!(
                    s,
                    "  VDec.High.whileStepFuelCtx ctx ({}) fuel init\n",
                    step_app
                )
                .unwrap();
            } else {
                let mut st_names: Vec<String> = (0..hblk.params.len())
                    .map(|pi| format!("s{}", pi))
                    .collect();
                if is_state {
                    st_names.push("rw".to_string());
                }
                let st_pat = fmt_tuple_pat(&st_names);
                let mut hdr_call_args = ctx_args.clone();
                hdr_call_args.extend(st_names.iter().cloned());

                writeln!(
                    s,
                    "/-- Structured `VDec.High.whileStepFuel` loop step for multi-block natural loop at header {} ({} blocks). -/",
                    h,
                    mb.body.len()
                )
                .unwrap();
                writeln!(
                    s,
                    "@[expose] def {}HighLoop{}Step {}: ({}) → {}",
                    fn_name, loop_suffix, ctx_bind_str, state_ty, step_ret_ty
                )
                .unwrap();
                writeln!(
                    s,
                    "  | {} => {}\n",
                    st_pat,
                    fmt_app(&format!("{}HighLoop{}Blk{}", fn_name, loop_suffix, h), &hdr_call_args)
                )
                .unwrap();

                let step_app = fmt_app(&format!("{}HighLoop{}Step", fn_name, loop_suffix), &ctx_args);
                writeln!(
                    s,
                    "@[expose] def {}HighLoop{} {}(fuel : Nat) (init : {}) : Option ({}) :=",
                    fn_name, loop_suffix, ctx_bind_str, state_ty, res_ty
                )
                .unwrap();
                writeln!(
                    s,
                    "  VDec.High.whileStepFuel ({}) fuel init\n",
                    step_app
                )
                .unwrap();
            }
        }
    }
    Ok(())
}

/// Emit O(|B|) per-block step-correctness lemmas and `<fn>HighLoop<suffix>_eq` bridging a
/// multi-block `VDec.High.whileStepFuel` loop to `<fn>HighFuelBlk<header>`.
#[allow(clippy::too_many_arguments)]
fn emit_multiblock_loop_eq(
    s: &mut String,
    fn_name: &str,
    loop_suffix: &str,
    mb: &MultiBlockLoopPlan,
    ir: &IrFn,
    plan: &HighPlan,
    is_state: bool,
    ro_name: &str,
    blk_scc_idx: &[Option<(usize, bool)>],
    blk_emitted_binds: &[Option<usize>],
) -> Result<()> {
    let h = mb.header;
    let hblk = &ir.blocks[h];
    let split = analyze_loop_ctx_split(ir, mb, is_state);
    let ctx_ty_name = format!("{}HighLoop{}Ctx", fn_name, loop_suffix);
    let st_ty_name = format!("{}HighLoop{}State", fn_name, loop_suffix);
    let rw_is_inv = split.as_ref().is_some_and(|sp| sp.rw_is_inv);
    let state_ty = if split.is_some() {
        st_ty_name.clone()
    } else {
        loop_state_tuple_type(&hblk.params, is_state)
    };
    let n_hdr_state = hblk.params.len() + usize::from(is_state);
    let ret_ty = match (is_state, plan.ret_shape) {
        (false, RetShape::SingleI64) => "Option (BitVec 64)",
        (false, RetShape::PairI64) => "Option (BitVec 64 × BitVec 64)",
        (true, RetShape::Void) => "Option (List RWRegion)",
        (true, RetShape::SingleI64) => "Option (BitVec 64 × List RWRegion)",
        (true, RetShape::PairI64) => "Option (BitVec 64 × BitVec 64 × List RWRegion)",
        _ => bail!("--emit-high: unsupported cyclic return shape"),
    };
    let (res_ty, exit_fuel, is_ret_direct) = match &mb.exit_kind {
        LoopExitKind::RetDirect { exit_fuel } => {
            (inner_ret_ty(is_state, plan.ret_shape)?.to_string(), *exit_fuel, true)
        }
        LoopExitKind::SingleExitBlock(e) => {
            (loop_state_tuple_type(&ir.blocks[*e].params, is_state), 0, false)
        }
        LoopExitKind::MultiExit { .. } => {
            (format!("{}HighLoop{}Exit", fn_name, loop_suffix), 0, false)
        }
    };

    let mut ctx_binders = Vec::new();
    let mut ctx_args = Vec::new();
    if plan.uses_sym {
        ctx_binders.push("(symAddr : SymId → BitVec 64)".to_string());
        ctx_args.push("symAddr".to_string());
    }
    if plan.uses_mem {
        ctx_binders.push(format!("({} : List ReadRegion)", ro_name));
        ctx_args.push(ro_name.to_string());
    }
    let ctx_bind_str = if ctx_binders.is_empty() {
        String::new()
    } else {
        format!("{} ", ctx_binders.join(" "))
    };
    let ctx_arg_str = if ctx_args.is_empty() {
        String::new()
    } else {
        format!("{} ", ctx_args.join(" "))
    };

    let fmt_hdr_fuel_call = |fuel_expr: &str, st_var: &str| -> String {
        let mut parts = ctx_args.clone();
        parts.push(fuel_expr.to_string());
        if let Some(sp) = &split {
            parts.extend(sp.fmt_hdr_args_from_ctx_state(hblk, "ctx", st_var, is_state));
        } else {
            parts.extend(fmt_tuple_projs(st_var, n_hdr_state));
        }
        fmt_app(&format!("{}HighFuelBlk{}", fn_name, h), &parts)
    };

    let fmt_exit_dispatch = |fuel_expr: &str, r_var: &str| -> String {
        match &mb.exit_kind {
            LoopExitKind::RetDirect { .. } => format!("some {}", r_var),
            LoopExitKind::SingleExitBlock(e) => {
                let ne = ir.blocks[*e].params.len() + usize::from(is_state);
                let mut parts = ctx_args.clone();
                parts.push(fuel_expr.to_string());
                parts.extend(fmt_tuple_projs(r_var, ne));
                fmt_app(&format!("{}HighFuelBlk{}", fn_name, e), &parts)
            }
            LoopExitKind::MultiExit {
                has_ret,
                exit_blocks,
            } => {
                let mut arms = Vec::new();
                if *has_ret {
                    arms.push("| .ret v => some v".to_string());
                }
                for &e in exit_blocks {
                    let ne = ir.blocks[e].params.len() + usize::from(is_state);
                    let mut parts = ctx_args.clone();
                    parts.push(fuel_expr.to_string());
                    parts.extend(fmt_tuple_projs("st", ne));
                    let st_binder = if ne == 0 { "_" } else { "st" };
                    arms.push(format!(
                        "| .exit{} {} => {}",
                        e,
                        st_binder,
                        fmt_app(&format!("{}HighFuelBlk{}", fn_name, e), &parts)
                    ));
                }
                format!(
                    "(match (generalizing := false) {} with {})",
                    r_var,
                    arms.join(" ")
                )
            }
        }
    };

    // Emit per-block `_step_ok` lemmas in reverse topological order of the internal DAG.
    for &bi in &mb.internal_rev_topo {
        let blk = &ir.blocks[bi];
        let d = mb.dist[&bi];
        let fuel_add = d + exit_fuel;
        let num_binds = blk_emitted_binds[bi]
            .unwrap_or_else(|| count_block_option_binds(blk, is_state));

        let mut pbinders = Vec::new();
        let mut loop_pargs = Vec::new();
        let mut fuel_pargs = Vec::new();
        for (pi, &ty) in blk.params.iter().enumerate() {
            if let Some(hi) = split.as_ref().and_then(|sp| sp.inv_header_for(bi, pi)) {
                fuel_pargs.push(format!("ctx.p{}", hi));
            } else {
                let nm = format!("p{}", pi);
                pbinders.push(format!("({} : {})", nm, lean_ty(ty)));
                loop_pargs.push(nm.clone());
                fuel_pargs.push(nm);
            }
        }
        if is_state {
            if rw_is_inv {
                fuel_pargs.push("ctx.rw".to_string());
            } else {
                pbinders.push("(rw : List RWRegion)".to_string());
                loop_pargs.push("rw".to_string());
                fuel_pargs.push("rw".to_string());
            }
        }
        let mut loop_blk_args = ctx_args.clone();
        if split.is_some() {
            loop_blk_args.push("ctx".to_string());
        }
        loop_blk_args.extend(loop_pargs.iter().cloned());
        let mut fuel_blk_args = ctx_args.clone();
        fuel_blk_args.push(format!("(rem + {})", fuel_add));
        fuel_blk_args.extend(fuel_pargs.iter().cloned());

        let rem_lb = if exit_fuel == 0 {
            "rem".to_string()
        } else {
            format!("rem + {}", exit_fuel)
        };
        let done_r = if matches!(
            &mb.exit_kind,
            LoopExitKind::SingleExitBlock(e)
                if ir.blocks[*e].params.len() + usize::from(is_state) == 0
        ) {
            "_r"
        } else {
            "r"
        };
        let done_rhs = if is_ret_direct {
            format!(
                "{} = some r",
                fmt_app(&format!("{}HighFuelBlk{}", fn_name, bi), &fuel_blk_args)
            )
        } else {
            format!(
                "∃ fuel', {} ≤ fuel' ∧ {} = {}",
                rem_lb,
                fmt_app(&format!("{}HighFuelBlk{}", fn_name, bi), &fuel_blk_args),
                fmt_exit_dispatch("fuel'", done_r)
            )
        };

        let loop_ctx_bind = if split.is_some() {
            format!("(ctx : {}) ", ctx_ty_name)
        } else {
            String::new()
        };
        writeln!(
            s,
            "private theorem {}HighLoop{}Blk{}_step_ok {}{}(rem : Nat) {} :",
            fn_name,
            loop_suffix,
            bi,
            ctx_bind_str,
            loop_ctx_bind,
            pbinders.join(" ")
        )
        .unwrap();
        writeln!(
            s,
            "    ∀ ls : VDec.High.LoopStep ({}) ({}), {} = some ls →",
            state_ty,
            res_ty,
            fmt_app(
                &format!("{}HighLoop{}Blk{}", fn_name, loop_suffix, bi),
                &loop_blk_args
            )
        )
        .unwrap();
        writeln!(s, "      match ls with").unwrap();
        writeln!(
            s,
            "      | .cont s' => ∃ fuel', {} ≤ fuel' ∧ {} = {}",
            rem_lb,
            fmt_app(&format!("{}HighFuelBlk{}", fn_name, bi), &fuel_blk_args),
            fmt_hdr_fuel_call("fuel'", "s'")
        )
        .unwrap();
        writeln!(s, "      | .done {} => {} := by", done_r, done_rhs).unwrap();

        let mut unfolds = vec![
            format!("{}HighLoop{}Blk{}", fn_name, loop_suffix, bi),
            format!("{}HighFuelBlk{}", fn_name, bi),
        ];
        if let Some((scc_idx, is_multi)) = blk_scc_idx[bi] {
            if is_multi {
                unfolds.push(format!("{}HighScc{}Run", fn_name, scc_idx));
            }
            unfolds.push(format!("{}HighBlk{}Step", fn_name, bi));
        }
        writeln!(s, "  dsimp only [{}]", unfolds.join(", ")).unwrap();
        let done_rhs_lhs = if is_ret_direct {
            "lhs = some r".to_string()
        } else {
            format!(
                "∃ fuel', {} ≤ fuel' ∧ lhs = {}",
                rem_lb,
                fmt_exit_dispatch("fuel'", done_r)
            )
        };
        let p_pred = format!(
            "(fun (ls : VDec.High.LoopStep ({}) ({})) (lhs : {}) => match ls with | .cont s' => ∃ fuel', {} ≤ fuel' ∧ lhs = {} | .done {} => {})",
            state_ty,
            res_ty,
            ret_ty,
            rem_lb,
            fmt_hdr_fuel_call("fuel'", "s'"),
            done_r,
            done_rhs_lhs
        );
        if num_binds > 0 {
            writeln!(s, "  simp only [Bind.bind]").unwrap();
            writeln!(
                s,
                "  have hbind_step : ∀ {{α : Type}} (m : Option α) (f : α → Option (VDec.High.LoopStep ({}) ({}))) (g : α → {}) (P : VDec.High.LoopStep ({}) ({}) → {} → Prop), (∀ a ls, f a = some ls → P ls (g a)) → (∀ ls, m.bind f = some ls → P ls (m.bind g)) := by",
                state_ty, res_ty, ret_ty, state_ty, res_ty, ret_ty
            )
            .unwrap();
            writeln!(
                s,
                "    intro _ m f g P hstep ls hls; cases m with | none => cases hls | some a => exact hstep a ls hls"
            )
            .unwrap();
            for bind_i in 0..num_binds {
                writeln!(
                    s,
                    "  refine hbind_step _ _ _ {} (fun _b{} => ?_)",
                    p_pred, bind_i
                )
                .unwrap();
            }
        }

        let emit_leaf_branch = |s: &mut String, indent: &str, target: usize| {
            if target == h {
                let rem_next = if d - 1 + exit_fuel == 0 {
                    "rem".to_string()
                } else {
                    format!("rem + {}", d - 1 + exit_fuel)
                };
                writeln!(s, "{}intro ls hls", indent).unwrap();
                writeln!(s, "{}injection hls with hls; subst hls", indent).unwrap();
                writeln!(s, "{}exact ⟨{}, by omega, rfl⟩", indent, rem_next).unwrap();
            } else if mb.body.contains(&target) {
                let slack = (d - 1) - mb.dist[&target];
                let rem_arg = if slack == 0 {
                    "rem".to_string()
                } else {
                    format!("(rem + {})", slack)
                };
                let ntgt = if let Some(sp) = &split {
                    sp.mut_param_count(ir, target) + usize::from(is_state && !rw_is_inv)
                } else {
                    ir.blocks[target].params.len() + usize::from(is_state)
                };
                let wilds = if ntgt == 0 {
                    String::new()
                } else {
                    format!(" {}", vec!["_"; ntgt].join(" "))
                };
                let loop_ctx_arg = if split.is_some() { "ctx " } else { "" };
                writeln!(s, "{}intro ls hls", indent).unwrap();
                if slack > 0 {
                    writeln!(
                        s,
                        "{}try rw [show rem + {} = (rem + {}) + {} from by omega]",
                        indent,
                        d - 1 + exit_fuel,
                        slack,
                        mb.dist[&target] + exit_fuel
                    )
                    .unwrap();
                }
                writeln!(
                    s,
                    "{}have hsub := {}HighLoop{}Blk{}_step_ok {}{}{}{} ls hls",
                    indent, fn_name, loop_suffix, target, ctx_arg_str, loop_ctx_arg, rem_arg, wilds
                )
                .unwrap();
                if is_ret_direct {
                    writeln!(
                        s,
                        "{}cases ls with | cont s' => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩ | done r => exact hsub",
                        indent
                    )
                    .unwrap();
                } else {
                    writeln!(
                        s,
                        "{}cases ls with | cont s' => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩ | done r => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩",
                        indent
                    )
                    .unwrap();
                }
            } else if is_ret_direct {
                writeln!(s, "{}intro ls hls", indent).unwrap();
                writeln!(s, "{}injection hls with hls; subst hls", indent).unwrap();
                writeln!(s, "{}dsimp only [{}HighFuelBlk{}]; rfl", indent, fn_name, target).unwrap();
            } else {
                let rem_next = if d - 1 == 0 {
                    "rem".to_string()
                } else {
                    format!("rem + {}", d - 1)
                };
                writeln!(s, "{}intro ls hls", indent).unwrap();
                writeln!(s, "{}injection hls with hls; subst hls", indent).unwrap();
                writeln!(s, "{}exact ⟨{}, by omega, rfl⟩", indent, rem_next).unwrap();
            }
        };

        match &blk.term {
            Term::Jump { target, .. } => emit_leaf_branch(s, "  ", *target),
            Term::CondBr { t_bid, f_bid, .. } => {
                writeln!(
                    s,
                    "  refine (show ∀ {{p : Prop}} [Decidable p] {{α β : Type}} {{tL fL : Option α}} {{tR fR : β}} (P : α → β → Prop), (∀ ls, tL = some ls → P ls tR) → (∀ ls, fL = some ls → P ls fR) → ∀ ls, (if p then tL else fL) = some ls → P ls (if p then tR else fR) from by intro p _ _ _ _ _ _ _ P ht hf; by_cases h : p <;> simp only [h, ↓reduceIte] <;> assumption) {} ?_ ?_",
                    p_pred
                )
                .unwrap();
                writeln!(s, "  ·").unwrap();
                emit_leaf_branch(s, "    ", *t_bid);
                writeln!(s, "  ·").unwrap();
                emit_leaf_branch(s, "    ", *f_bid);
            }
            Term::Switch { cases, .. } => {
                writeln!(s, "  split").unwrap();
                for &(_, tgt, _) in cases {
                    writeln!(s, "  · try simp only [*]").unwrap();
                    emit_leaf_branch(s, "    ", tgt);
                }
                writeln!(s, "  · intro ls hls; cases hls").unwrap();
            }
            Term::Ret(_) => {
                writeln!(s, "  intro ls hls").unwrap();
                writeln!(s, "  injection hls with hls; subst hls").unwrap();
                if is_ret_direct {
                    writeln!(s, "  rfl").unwrap();
                } else {
                    writeln!(s, "  exact ⟨rem, by omega, rfl⟩").unwrap();
                }
            }
            Term::Unreachable => {
                writeln!(s, "  intro ls hls; cases hls").unwrap();
            }
            other => bail!("--emit-high: unexpected terminator {:?} in loop proof", other),
        }
        writeln!(s).unwrap();
    }

    // Emit the top-level `<fn>HighLoop<suffix>_eq` theorem.
    let mut st_names: Vec<String> = (0..hblk.params.len())
        .map(|pi| format!("s{}", pi))
        .collect();
    if is_state {
        st_names.push("rw".to_string());
    }
    let st_pat = fmt_tuple_pat(&st_names);
    let st_rcases_pat = fmt_rcases_tuple_pat(&st_names);

    let loop_app = fmt_app(&format!("{}HighLoop{}", fn_name, loop_suffix), &ctx_args);
    let step_app = fmt_app(&format!("{}HighLoop{}Step", fn_name, loop_suffix), &ctx_args);
    if let Some(sp) = &split {
        if is_ret_direct {
            let fuel_bound = if exit_fuel == 0 {
                format!("iters * {} ≤ fuel", mb.max_step_fuel)
            } else {
                format!("iters * {} + {} ≤ fuel", mb.max_step_fuel, exit_fuel)
            };
            writeln!(
                s,
                "theorem {}HighLoop{}_eq {}(ctx : {}) {{iters fuel : Nat}} {{init : {}}} {{res : {}}}",
                fn_name, loop_suffix, ctx_bind_str, ctx_ty_name, state_ty, res_ty
            )
            .unwrap();
            writeln!(s, "    (hloop : {} ctx iters init = some res)", loop_app).unwrap();
            writeln!(s, "    (hfuel : {}) :", fuel_bound).unwrap();
            writeln!(s, "    {} = some res := by", fmt_hdr_fuel_call("fuel", "init")).unwrap();
            writeln!(
                s,
                "  refine VDec.High.whileStepFuelCtx_eq_of_rec_le_k ctx (fun n st => {}) ({}) {} {} ?_ hloop hfuel",
                fmt_hdr_fuel_call("n", "st"),
                step_app,
                mb.max_step_fuel,
                exit_fuel
            )
            .unwrap();
            writeln!(s, "  intro f st hge").unwrap();
            writeln!(
                s,
                "  obtain ⟨rem, rfl⟩ : ∃ rem, f = rem + {} := ⟨f - {}, by omega⟩",
                mb.max_step_fuel + exit_fuel,
                mb.max_step_fuel + exit_fuel
            )
            .unwrap();
            let mut hdr_ok_args = ctx_args.clone();
            hdr_ok_args.push("ctx".to_string());
            hdr_ok_args.push("rem".to_string());
            hdr_ok_args.extend(sp.fmt_state_projs("st", is_state));
            writeln!(s, "  refine ⟨fun s' hst => ?_, fun r hst => ?_⟩").unwrap();
            writeln!(
                s,
                "  · obtain ⟨f', hge', heq⟩ := {}HighLoop{}Blk{}_step_ok {} (.cont s') hst",
                fn_name,
                loop_suffix,
                h,
                hdr_ok_args.join(" ")
            )
            .unwrap();
            writeln!(s, "    exact ⟨f', by omega, heq⟩").unwrap();
            writeln!(
                s,
                "  · exact {}HighLoop{}Blk{}_step_ok {} (.done r) hst\n",
                fn_name,
                loop_suffix,
                h,
                hdr_ok_args.join(" ")
            )
            .unwrap();
        } else {
            writeln!(
                s,
                "theorem {}HighLoop{}_eq {}(ctx : {}) {{iters fuel : Nat}} {{init : {}}} {{res : {}}}",
                fn_name, loop_suffix, ctx_bind_str, ctx_ty_name, state_ty, res_ty
            )
            .unwrap();
            writeln!(s, "    (hloop : {} ctx iters init = some res)", loop_app).unwrap();
            writeln!(s, "    (hfuel : iters * {} ≤ fuel) :", mb.max_step_fuel).unwrap();
            writeln!(
                s,
                "    ∃ fuel', fuel - iters * {} ≤ fuel' ∧ {} = {} := by",
                mb.max_step_fuel,
                fmt_hdr_fuel_call("fuel", "init"),
                fmt_exit_dispatch("fuel'", "res")
            )
            .unwrap();
            writeln!(s, "  induction iters generalizing fuel init with").unwrap();
            writeln!(s, "  | zero => cases hloop").unwrap();
            writeln!(s, "  | succ iters ih =>").unwrap();
            writeln!(
                s,
                "    have hmul : (iters + 1) * {} = iters * {} + {} := by rw [Nat.add_mul, Nat.one_mul]",
                mb.max_step_fuel, mb.max_step_fuel, mb.max_step_fuel
            )
            .unwrap();
            writeln!(
                s,
                "    obtain ⟨rem, rfl⟩ : ∃ rem, fuel = rem + {} := ⟨fuel - {}, by omega⟩",
                mb.max_step_fuel, mb.max_step_fuel
            )
            .unwrap();
            writeln!(
                s,
                "    simp only [{}HighLoop{}, VDec.High.whileStepFuelCtx_succ] at hloop",
                fn_name, loop_suffix
            )
            .unwrap();
            let mut hdr_ok_args = ctx_args.clone();
            hdr_ok_args.push("ctx".to_string());
            hdr_ok_args.push("rem".to_string());
            hdr_ok_args.extend(sp.fmt_state_projs("init", is_state));
            writeln!(s, "    cases hst : {} ctx init with", step_app).unwrap();
            writeln!(
                s,
                "    | none => simp only [hst, Option.bind_none] at hloop; cases hloop"
            )
            .unwrap();
            writeln!(s, "    | some ls =>").unwrap();
            writeln!(
                s,
                "      have hok := {}HighLoop{}Blk{}_step_ok {} ls hst",
                fn_name,
                loop_suffix,
                h,
                hdr_ok_args.join(" ")
            )
            .unwrap();
            writeln!(s, "      cases ls with").unwrap();
            writeln!(s, "      | done r' =>").unwrap();
            writeln!(
                s,
                "        simp only [hst, Option.bind_some, Option.some.injEq] at hloop; subst hloop"
            )
            .unwrap();
            writeln!(s, "        obtain ⟨f', hge', heq⟩ := hok").unwrap();
            writeln!(s, "        exact ⟨f', by omega, heq⟩").unwrap();
            writeln!(s, "      | cont s' =>").unwrap();
            writeln!(s, "        simp only [hst, Option.bind_some] at hloop").unwrap();
            writeln!(s, "        obtain ⟨f1, hge1, heq1⟩ := hok").unwrap();
            writeln!(
                s,
                "        obtain ⟨f2, hge2, heq2⟩ := ih (fuel := f1) hloop (by omega)"
            )
            .unwrap();
            writeln!(s, "        exact ⟨f2, by omega, heq1.trans heq2⟩\n").unwrap();
        }
    } else if is_ret_direct {
        let fuel_bound = if exit_fuel == 0 {
            format!("iters * {} ≤ fuel", mb.max_step_fuel)
        } else {
            format!("iters * {} + {} ≤ fuel", mb.max_step_fuel, exit_fuel)
        };
        writeln!(
            s,
            "theorem {}HighLoop{}_eq {}{{iters fuel : Nat}} {{init : {}}} {{res : {}}}",
            fn_name, loop_suffix, ctx_bind_str, state_ty, res_ty
        )
        .unwrap();
        writeln!(s, "    (hloop : {} iters init = some res)", loop_app).unwrap();
        writeln!(s, "    (hfuel : {}) :", fuel_bound).unwrap();
        writeln!(s, "    {} = some res := by", fmt_hdr_fuel_call("fuel", "init")).unwrap();
        let st_lam = if n_hdr_state == 0 { "_st" } else { "st" };
        writeln!(
            s,
            "  refine VDec.High.whileStepFuel_eq_of_rec_le_k (fun n {} => {}) ({}) {} {} ?_ hloop hfuel",
            st_lam,
            fmt_hdr_fuel_call("n", st_lam),
            step_app,
            mb.max_step_fuel,
            exit_fuel
        )
        .unwrap();
        writeln!(s, "  intro f st hge").unwrap();
        writeln!(
            s,
            "  obtain ⟨rem, rfl⟩ : ∃ rem, f = rem + {} := ⟨f - {}, by omega⟩",
            mb.max_step_fuel + exit_fuel,
            mb.max_step_fuel + exit_fuel
        )
        .unwrap();
        if n_hdr_state > 1 {
            writeln!(s, "  rcases st with {}", st_rcases_pat).unwrap();
            let mut hdr_ok_args = ctx_args.clone();
            hdr_ok_args.push("rem".to_string());
            hdr_ok_args.extend(st_names.iter().cloned());
            writeln!(
                s,
                "  refine ⟨fun s' hst => ?_, fun r hst => ?_⟩",
            )
            .unwrap();
            writeln!(
                s,
                "  · obtain ⟨f', hge', heq⟩ := {}HighLoop{}Blk{}_step_ok {} (.cont s') hst",
                fn_name,
                loop_suffix,
                h,
                hdr_ok_args.join(" ")
            )
            .unwrap();
            writeln!(s, "    exact ⟨f', by omega, heq⟩").unwrap();
            writeln!(
                s,
                "  · exact {}HighLoop{}Blk{}_step_ok {} (.done r) hst\n",
                fn_name,
                loop_suffix,
                h,
                hdr_ok_args.join(" ")
            )
            .unwrap();
        } else {
            let mut hdr_ok_args = ctx_args.clone();
            hdr_ok_args.push("rem".to_string());
            if n_hdr_state == 0 {
                writeln!(s, "  rcases st with ()").unwrap();
            } else if n_hdr_state == 1 {
                hdr_ok_args.push("st".to_string());
            }
            writeln!(s, "  refine ⟨fun s' hst => ?_, fun r hst => ?_⟩").unwrap();
            writeln!(
                s,
                "  · obtain ⟨f', hge', heq⟩ := {}HighLoop{}Blk{}_step_ok {} (.cont s') hst",
                fn_name,
                loop_suffix,
                h,
                hdr_ok_args.join(" ")
            )
            .unwrap();
            writeln!(s, "    exact ⟨f', by omega, heq⟩").unwrap();
            writeln!(
                s,
                "  · exact {}HighLoop{}Blk{}_step_ok {} (.done r) hst\n",
                fn_name,
                loop_suffix,
                h,
                hdr_ok_args.join(" ")
            )
            .unwrap();
        }
    } else {
        writeln!(
            s,
            "theorem {}HighLoop{}_eq {}{{iters fuel : Nat}} {{init : {}}} {{res : {}}}",
            fn_name, loop_suffix, ctx_bind_str, state_ty, res_ty
        )
        .unwrap();
        writeln!(s, "    (hloop : {} iters init = some res)", loop_app).unwrap();
        writeln!(s, "    (hfuel : iters * {} ≤ fuel) :", mb.max_step_fuel).unwrap();
        writeln!(
            s,
            "    ∃ fuel', fuel - iters * {} ≤ fuel' ∧ {} = {} := by",
            mb.max_step_fuel,
            fmt_hdr_fuel_call("fuel", "init"),
            fmt_exit_dispatch("fuel'", "res")
        )
        .unwrap();
        writeln!(s, "  induction iters generalizing fuel init with").unwrap();
        writeln!(s, "  | zero => cases hloop").unwrap();
        writeln!(s, "  | succ iters ih =>").unwrap();
        writeln!(
            s,
            "    have hmul : (iters + 1) * {} = iters * {} + {} := by rw [Nat.add_mul, Nat.one_mul]",
            mb.max_step_fuel, mb.max_step_fuel, mb.max_step_fuel
        )
        .unwrap();
        writeln!(
            s,
            "    obtain ⟨rem, rfl⟩ : ∃ rem, fuel = rem + {} := ⟨fuel - {}, by omega⟩",
            mb.max_step_fuel, mb.max_step_fuel
        )
        .unwrap();
        writeln!(
            s,
            "    simp only [{}HighLoop{}, VDec.High.whileStepFuel_succ] at hloop",
            fn_name, loop_suffix
        )
        .unwrap();
        if n_hdr_state > 1 {
            writeln!(s, "    rcases init with {}", st_rcases_pat).unwrap();
        } else if n_hdr_state == 0 {
            writeln!(s, "    rcases init with ()").unwrap();
        }
        let mut hdr_ok_args = ctx_args.clone();
        hdr_ok_args.push("rem".to_string());
        if n_hdr_state > 1 {
            hdr_ok_args.extend(st_names.iter().cloned());
        } else if n_hdr_state == 1 {
            hdr_ok_args.push("init".to_string());
        }
        let init_arg = if n_hdr_state > 1 {
            st_pat.clone()
        } else if n_hdr_state == 0 {
            "()".to_string()
        } else {
            "init".to_string()
        };
        writeln!(s, "    cases hst : {} {} with", step_app, init_arg).unwrap();
        writeln!(s, "    | none => simp only [hst, Option.bind_none] at hloop; cases hloop")
            .unwrap();
        writeln!(s, "    | some ls =>").unwrap();
        writeln!(
            s,
            "      have hok := {}HighLoop{}Blk{}_step_ok {} ls hst",
            fn_name,
            loop_suffix,
            h,
            hdr_ok_args.join(" ")
        )
        .unwrap();
        writeln!(s, "      cases ls with").unwrap();
        writeln!(s, "      | done r' =>").unwrap();
        writeln!(
            s,
            "        simp only [hst, Option.bind_some, Option.some.injEq] at hloop; subst hloop"
        )
        .unwrap();
        writeln!(s, "        obtain ⟨f', hge', heq⟩ := hok").unwrap();
        writeln!(s, "        exact ⟨f', by omega, heq⟩").unwrap();
        writeln!(s, "      | cont s' =>").unwrap();
        writeln!(s, "        simp only [hst, Option.bind_some] at hloop").unwrap();
        writeln!(s, "        obtain ⟨f1, hge1, heq1⟩ := hok").unwrap();
        writeln!(s, "        obtain ⟨f2, hge2, heq2⟩ := ih (fuel := f1) hloop (by omega)").unwrap();
        writeln!(s, "        exact ⟨f2, by omega, heq1.trans heq2⟩\n").unwrap();
    }
    Ok(())
}

fn collect_cyclic_rodata_plan(
    fn_name: &str,
    ir: &IrFn,
    is_state: bool,
    ro_name: &str,
    opts: &HighEmitOptions<'_>,
    per_blk_structs: &[BTreeMap<usize, String>],
) -> Result<RodataPlan> {
    let mut plan = RodataPlan::new();
    if is_state || opts.rodata.is_none() {
        return Ok(plan);
    }
    for (bi, blk) in ir.blocks.iter().enumerate() {
        let analysis = analyze_block(blk);
        let mut env: Vec<HighVal> = blk
            .params
            .iter()
            .enumerate()
            .map(|(pi, &ty)| HighVal::plain(format!("p{}", pi), ty, true, ValOrigin::Param(pi), None))
            .collect();
        let mut dummy_out = String::new();
        let mut dummy_stats = BlockEmitStats::default();
        emit_high_block_ops(
            &mut dummy_out,
            "",
            fn_name,
            blk,
            &analysis,
            &mut env,
            is_state,
            ro_name,
            opts,
            &per_blk_structs[bi],
            Some(&mut plan),
            &mut dummy_stats,
        )?;
    }
    Ok(plan)
}

fn emit_high_cyclic(
    fn_name: &str,
    ir: &IrFn,
    plan: &HighPlan,
    opts: &HighEmitOptions<'_>,
) -> Result<String> {
    let is_state = plan.has_store || plan.ret_shape == RetShape::Void;
    let ro_name = if is_state { "ro" } else { "mem" };
    let ret_ty = match (is_state, plan.ret_shape) {
        (false, RetShape::SingleI64) => "Option (BitVec 64)",
        (false, RetShape::PairI64) => "Option (BitVec 64 × BitVec 64)",
        (true, RetShape::Void) => "Option (List RWRegion)",
        (true, RetShape::SingleI64) => "Option (BitVec 64 × List RWRegion)",
        (true, RetShape::PairI64) => "Option (BitVec 64 × BitVec 64 × List RWRegion)",
        _ => bail!("--emit-high: unsupported cyclic return shape"),
    };

    let param_names = opts.hints.resolve_param_names(ir.params.len());
    let per_blk_structs = propagate_param_structs(ir, &opts.hints.param_structs);
    let sccs = compute_sccs_rev_topo(ir);
    let (dom, loop_forest) = detect_natural_loop_forest(ir);

    let mut rodata_plan =
        collect_cyclic_rodata_plan(fn_name, ir, is_state, ro_name, opts, &per_blk_structs)?;
    let rodata_req_prop = rodata_plan.emit_req_prop("symAddr", ro_name);
    let mut blk_emitted_binds: Vec<Option<usize>> = vec![None; ir.blocks.len()];

    let mut s = String::new();
    writeln!(
        s,
        "/-! ## High-Level Fused View & Structured Loops (`--emit-high`, Non-Mutual Per-SCC) -/\n"
    )
    .unwrap();
    if !rodata_plan.tables.is_empty() {
        s.push_str(&rodata_plan.emit_table_defs(fn_name));
        s.push('\n');
    }

    // 1. Emit structured loop helpers (`whileFuel` for SelfLoop / HeaderBody, `whileStepFuel` for
    //    general multi-block natural loops) from the dominator-tree loop nesting forest.
    let mut loop_idx = 0usize;
    let mut multiblock_loops: Vec<(String, MultiBlockLoopPlan)> = Vec::new();
    for node in &loop_forest {
        if let Some(nat_loop) = classify_natural_loop(ir, &dom, node) {
            let suffix = if loop_idx == 0 {
                String::new()
            } else {
                loop_idx.to_string()
            };
            emit_natural_loop_helper(
                &mut s,
                fn_name,
                &suffix,
                &nat_loop,
                ir,
                plan,
                is_state,
                ro_name,
                opts,
                &per_blk_structs,
                Some(&mut rodata_plan),
                &mut blk_emitted_binds,
            )?;
            if let NaturalLoop::MultiBlock(mb) = nat_loop {
                multiblock_loops.push((suffix, mb));
            }
            loop_idx += 1;
        }
    }

    // 2. Emit flat, non-mutual per-SCC `<fn>HighFuelBlk*` + `<fn>HighFuelBlk*_eq_pure` in reverse
    //    topological order (matching `pure_emit::emit_cyclic_section`, ZERO `mutual` blocks).
    let mut ctx_binders_full = Vec::new();
    let mut ctx_args_full = Vec::new();
    if plan.uses_sym {
        ctx_binders_full.push("(symAddr : SymId → BitVec 64)".to_string());
        ctx_args_full.push("symAddr".to_string());
    }
    if plan.uses_mem {
        ctx_binders_full.push(format!("({} : List ReadRegion)", ro_name));
        ctx_args_full.push(ro_name.to_string());
    }
    let ctx_bind_prefix = if ctx_binders_full.is_empty() {
        String::new()
    } else {
        format!("{} ", ctx_binders_full.join(" "))
    };
    let ctx_arg_prefix = if ctx_args_full.is_empty() {
        String::new()
    } else {
        format!("{} ", ctx_args_full.join(" "))
    };
    let mut thm_ctx_binders = ctx_binders_full.clone();
    let mut thm_ctx_args = ctx_args_full.clone();
    if let Some(ref req) = rodata_req_prop {
        thm_ctx_binders.push(format!("(hro : {})", req));
        thm_ctx_args.push("hro".to_string());
    }
    let thm_ctx_bind_prefix = if thm_ctx_binders.is_empty() {
        String::new()
    } else {
        format!("{} ", thm_ctx_binders.join(" "))
    };
    let thm_ctx_arg_prefix = if thm_ctx_args.is_empty() {
        String::new()
    } else {
        format!("{} ", thm_ctx_args.join(" "))
    };

    let fmt_high_partial_call = |target: usize| -> String {
        let mut parts = vec![format!("{}HighFuelBlk{}", fn_name, target)];
        parts.extend(ctx_args_full.iter().cloned());
        parts.push("fuel".to_string());
        format!("({})", parts.join(" "))
    };
    let fmt_pure_partial_call = |target: usize| -> String {
        let mut parts = vec![format!("{}PureFuelBlk{}", fn_name, target)];
        parts.extend(ctx_args_full.iter().cloned());
        parts.push("fuel".to_string());
        format!("({})", parts.join(" "))
    };

    let mut blk_scc_idx: Vec<Option<(usize, bool)>> = vec![None; ir.blocks.len()];
    let mut cyclic_scc_idx = 0usize;

    for (scc, is_cyclic_scc) in &sccs {
        if !*is_cyclic_scc {
            let bi = scc[0];
            let blk = &ir.blocks[bi];
            let analysis = analyze_block(blk);
            let has_mem = if is_state {
                block_has_mem(blk)
            } else {
                block_has_load(blk)
            };
            let passes_ctx = match &blk.term {
                Term::Jump { .. } | Term::CondBr { .. } => true,
                Term::Switch { cases, .. } => !cases.is_empty(),
                _ => false,
            };

            let fuel_pat = if passes_ctx { "fuel + 1" } else { "_ + 1" };
            let mut succ_pats = vec![fuel_pat.to_string()];
            let mut env: Vec<HighVal> = Vec::with_capacity(analysis.live.len());
            for (pi, &ty) in blk.params.iter().enumerate() {
                let pname = if analysis.live[pi] {
                    format!("p{}", pi)
                } else {
                    format!("_p{}", pi)
                };
                succ_pats.push(pname.clone());
                env.push(HighVal::plain(pname, ty, true, ValOrigin::Param(pi), None));
            }
            if is_state {
                let rw_pat = if matches!(blk.term, Term::Unreachable) && !has_mem {
                    "_rw"
                } else {
                    "rw"
                };
                succ_pats.push(rw_pat.to_string());
            }

            let mut ops_buf = String::new();
            let mut stats = BlockEmitStats::default();
            emit_high_block_ops(
                &mut ops_buf,
                "      ",
                fn_name,
                blk,
                &analysis,
                &mut env,
                is_state,
                ro_name,
                opts,
                &per_blk_structs[bi],
                Some(&mut rodata_plan),
                &mut stats,
            )?;
            blk_emitted_binds[bi] = Some(stats.emitted_binds);

            let fmt_call = |target: usize, args: &[usize], env: &[HighVal]| -> Result<String> {
                let mut parts = ctx_args_full.clone();
                parts.push("fuel".to_string());
                for (&db, &ty) in args.iter().zip(ir.blocks[target].params.iter()) {
                    parts.push(coerce_to(lookup_high(env, db)?, ty));
                }
                if is_state {
                    parts.push("rw".to_string());
                }
                Ok(format!("{}HighFuelBlk{} {}", fn_name, target, parts.join(" ")))
            };

            let mut succs = Vec::new();
            let mut prop_ineq = ops_use_prop_ineq(blk);
            let mut tail_buf = String::new();
            match &blk.term {
                Term::Ret(args) => {
                    let ret_expr = fmt_ret_expr(args, &env, plan.ret_shape, is_state, true)?;
                    writeln!(tail_buf, "      {}", ret_expr).unwrap();
                }
                Term::Jump { target, args } => {
                    succs.push(*target);
                    writeln!(tail_buf, "      {}", fmt_call(*target, args, &env)?).unwrap();
                }
                Term::CondBr {
                    cond,
                    t_bid,
                    t_args,
                    f_bid,
                    f_args,
                } => {
                    succs.push(*t_bid);
                    if f_bid != t_bid {
                        succs.push(*f_bid);
                    }
                    let cond_expr = emit_high_cond_expr(cond, &env, false)?;
                    if cond_uses_prop_ineq(cond, &env) {
                        prop_ineq = true;
                    }
                    writeln!(tail_buf, "      if {} then", cond_expr).unwrap();
                    writeln!(tail_buf, "        {}", fmt_call(*t_bid, t_args, &env)?).unwrap();
                    writeln!(tail_buf, "      else").unwrap();
                    writeln!(tail_buf, "        {}", fmt_call(*f_bid, f_args, &env)?).unwrap();
                }
                Term::Switch { scrut, cases } => {
                    for tgt in switch_unique_targets(cases) {
                        if !succs.contains(&tgt) {
                            succs.push(tgt);
                        }
                    }
                    let scrut_expr = coerce_as64(lookup_high(&env, *scrut)?);
                    writeln!(tail_buf, "      match {} with", scrut_expr).unwrap();
                    for (k, tgt, args) in cases {
                        writeln!(
                            tail_buf,
                            "      | 0x{:x}#64 => {}",
                            k,
                            fmt_call(*tgt, args, &env)?
                        )
                        .unwrap();
                    }
                    writeln!(tail_buf, "      | _ => none").unwrap();
                }
                Term::Unreachable => {
                    writeln!(tail_buf, "      none").unwrap();
                }
                other => bail!("--emit-high: unexpected terminator {:?}", other),
            }
            let pruned_ops = prune_dead_pure_lets(&ops_buf, &tail_buf);
            let mut used_idents = BTreeSet::new();
            collect_ident_tokens(&pruned_ops, &mut used_idents);
            collect_ident_tokens(&tail_buf, &mut used_idents);

            let mut binders = Vec::new();
            if plan.uses_sym {
                let nm = if used_idents.contains("symAddr") {
                    "symAddr"
                } else {
                    "_symAddr"
                };
                binders.push(format!("({} : SymId → BitVec 64)", nm));
            }
            if plan.uses_mem {
                let nm = if used_idents.contains(ro_name) {
                    ro_name.to_string()
                } else {
                    format!("_{}", ro_name)
                };
                binders.push(format!("({} : List ReadRegion)", nm));
            }
            let mut sig_tys: Vec<&str> = vec!["Nat"];
            for &ty in &blk.params {
                sig_tys.push(lean_ty(ty));
            }
            if is_state {
                sig_tys.push("List RWRegion");
            }
            sig_tys.push(ret_ty);

            let bind_prefix = if binders.is_empty() {
                String::new()
            } else {
                format!("{} ", binders.join(" "))
            };
            writeln!(
                s,
                "@[expose] def {}HighFuelBlk{} {}: {}",
                fn_name,
                bi,
                bind_prefix,
                sig_tys.join(" → ")
            )
            .unwrap();
            let zero_pats = vec!["_"; blk.params.len() + usize::from(is_state)];
            if zero_pats.is_empty() {
                writeln!(s, "  | 0 => none").unwrap();
            } else {
                writeln!(s, "  | 0, {} => none", zero_pats.join(", ")).unwrap();
            }
            let do_suffix = if has_mem { " do" } else { "" };
            writeln!(s, "  | {} =>{}", succ_pats.join(", "), do_suffix).unwrap();
            s.push_str(&pruned_ops);
            s.push_str(&tail_buf);
            writeln!(s).unwrap();

            // Standalone per-block equivalence lemma `<fn>HighFuelBlk<bi>_eq_pure`.
            let mut thm_binders = thm_ctx_binders.clone();
            thm_binders.push("(fuel : Nat)".to_string());
            let mut call_args = ctx_args_full.clone();
            call_args.push("fuel".to_string());
            for (pi, &ty) in blk.params.iter().enumerate() {
                let nm = format!("p{}", pi);
                thm_binders.push(format!("({} : {})", nm, lean_ty(ty)));
                call_args.push(nm);
            }
            if is_state {
                thm_binders.push("(rw : List RWRegion)".to_string());
                call_args.push("rw".to_string());
            }
            writeln!(
                s,
                "private theorem {}HighFuelBlk{}_eq_pure {} :",
                fn_name,
                bi,
                thm_binders.join(" ")
            )
            .unwrap();
            writeln!(
                s,
                "    {}HighFuelBlk{} {} = {}PureFuelBlk{} {} := by",
                fn_name,
                bi,
                call_args.join(" "),
                fn_name,
                bi,
                call_args.join(" ")
            )
            .unwrap();
            writeln!(s, "  cases fuel with").unwrap();
            writeln!(s, "  | zero => rfl").unwrap();
            writeln!(s, "  | succ fuel =>").unwrap();
            writeln!(
                s,
                "    dsimp only [{}HighFuelBlk{}, {}PureFuelBlk{}]",
                fn_name, bi, fn_name, bi
            )
            .unwrap();
            fmt_high_block_eq_tactics(&mut s, "    ", &stats, prop_ineq);
            if !succs.is_empty() {
                let succ_lemmas: Vec<String> = succs
                    .iter()
                    .map(|&tgt| {
                        if rodata_req_prop.is_some() {
                            format!(
                                "{}HighFuelBlk{}_eq_pure {}",
                                fn_name,
                                tgt,
                                thm_ctx_args.join(" ")
                            )
                        } else {
                            format!("{}HighFuelBlk{}_eq_pure", fn_name, tgt)
                        }
                    })
                    .collect();
                writeln!(s, "    simp only [{}]", succ_lemmas.join(", ")).unwrap();
            }
            writeln!(s, "    try rfl\n").unwrap();
            continue;
        }

        // Cyclic SCC: emit non-mutual CPS `<fn>HighBlk<bi>Step` + `<fn>HighBlk<bi>Step_eq_pure`
        // per block, followed by a non-mutual `Nat.rec` dispatcher (ZERO `mutual` blocks!).
        let scc_set: BTreeSet<usize> = scc.iter().copied().collect();
        let is_multi = scc.len() > 1;
        for &bi in scc {
            blk_scc_idx[bi] = Some((cyclic_scc_idx, is_multi));
        }

        let mut scc_used_rodata: BTreeMap<usize, bool> = BTreeMap::new();
        for &bi in scc {
            let blk = &ir.blocks[bi];
            let analysis = analyze_block(blk);
            let has_mem = if is_state {
                block_has_mem(blk)
            } else {
                block_has_load(blk)
            };
            let blk_has_load = block_has_load(blk);
            let blk_uses_sym = block_uses_sym(blk, &analysis.live);

            let mut step_ctx_args = Vec::new();
            if blk_uses_sym {
                step_ctx_args.push("symAddr".to_string());
            }
            if blk_has_load {
                step_ctx_args.push(ro_name.to_string());
            }
            let mut cont_binders = Vec::new();
            match &blk.term {
                Term::Jump { target, .. } => {
                    cont_binders.push(format!(
                        "(k : {})",
                        fmt_cont_ty(&ir.blocks[*target].params, is_state, ret_ty)
                    ));
                }
                Term::CondBr { t_bid, f_bid, .. } => {
                    cont_binders.push(format!(
                        "(kt : {})",
                        fmt_cont_ty(&ir.blocks[*t_bid].params, is_state, ret_ty)
                    ));
                    cont_binders.push(format!(
                        "(kf : {})",
                        fmt_cont_ty(&ir.blocks[*f_bid].params, is_state, ret_ty)
                    ));
                }
                Term::Switch { cases, .. } => {
                    for tgt in switch_unique_targets(cases) {
                        cont_binders.push(format!(
                            "(k_b{} : {})",
                            tgt,
                            fmt_cont_ty(&ir.blocks[tgt].params, is_state, ret_ty)
                        ));
                    }
                }
                other => bail!("--emit-high: unexpected terminator {:?} in cyclic SCC", other),
            }

            let mut env: Vec<HighVal> = Vec::with_capacity(analysis.live.len());
            let mut param_binders = Vec::new();
            for (pi, &ty) in blk.params.iter().enumerate() {
                let pname = if analysis.live[pi] {
                    format!("p{}", pi)
                } else {
                    format!("_p{}", pi)
                };
                param_binders.push(format!("({} : {})", pname, lean_ty(ty)));
                env.push(HighVal::plain(pname, ty, true, ValOrigin::Param(pi), None));
            }
            if is_state {
                param_binders.push("(rw : List RWRegion)".to_string());
            }

            let mut ops_buf = String::new();
            let mut stats = BlockEmitStats::default();
            emit_high_block_ops(
                &mut ops_buf,
                "  ",
                fn_name,
                blk,
                &analysis,
                &mut env,
                is_state,
                ro_name,
                opts,
                &per_blk_structs[bi],
                Some(&mut rodata_plan),
                &mut stats,
            )?;
            scc_used_rodata.insert(bi, stats.used_rodata);
            blk_emitted_binds[bi] = Some(stats.emitted_binds);

            let fmt_cps = |k_name: &str, target: usize, args: &[usize], env: &[HighVal]| -> Result<String> {
                let mut parts = Vec::new();
                for (&db, &ty) in args.iter().zip(ir.blocks[target].params.iter()) {
                    parts.push(coerce_to(lookup_high(env, db)?, ty));
                }
                if is_state {
                    parts.push("rw".to_string());
                }
                Ok(fmt_app(k_name, &parts))
            };

            let mut prop_ineq = ops_use_prop_ineq(blk);
            let mut tail_buf = String::new();
            match &blk.term {
                Term::Jump { target, args } => {
                    writeln!(tail_buf, "  {}", fmt_cps("k", *target, args, &env)?).unwrap();
                }
                Term::CondBr {
                    cond,
                    t_bid,
                    t_args,
                    f_bid,
                    f_args,
                } => {
                    let cond_expr = emit_high_cond_expr(cond, &env, false)?;
                    if cond_uses_prop_ineq(cond, &env) {
                        prop_ineq = true;
                    }
                    writeln!(tail_buf, "  if {} then", cond_expr).unwrap();
                    writeln!(tail_buf, "    {}", fmt_cps("kt", *t_bid, t_args, &env)?).unwrap();
                    writeln!(tail_buf, "  else").unwrap();
                    writeln!(tail_buf, "    {}", fmt_cps("kf", *f_bid, f_args, &env)?).unwrap();
                }
                Term::Switch { scrut, cases } => {
                    let scrut_expr = coerce_as64(lookup_high(&env, *scrut)?);
                    writeln!(tail_buf, "  match {} with", scrut_expr).unwrap();
                    for (k, tgt, args) in cases {
                        let kname = format!("k_b{}", tgt);
                        writeln!(
                            tail_buf,
                            "  | 0x{:x}#64 => {}",
                            k,
                            fmt_cps(&kname, *tgt, args, &env)?
                        )
                        .unwrap();
                    }
                    writeln!(tail_buf, "  | _ => none").unwrap();
                }
                _ => unreachable!(),
            }
            let pruned_ops = prune_dead_pure_lets(&ops_buf, &tail_buf);
            let mut used_idents = BTreeSet::new();
            collect_ident_tokens(&pruned_ops, &mut used_idents);
            collect_ident_tokens(&tail_buf, &mut used_idents);

            let mut step_binders = Vec::new();
            if blk_uses_sym {
                let nm = if used_idents.contains("symAddr") {
                    "symAddr"
                } else {
                    "_symAddr"
                };
                step_binders.push(format!("({} : SymId → BitVec 64)", nm));
            }
            if blk_has_load {
                let nm = if used_idents.contains(ro_name) {
                    ro_name.to_string()
                } else {
                    format!("_{}", ro_name)
                };
                step_binders.push(format!("({} : List ReadRegion)", nm));
            }
            step_binders.extend(cont_binders);
            step_binders.extend(param_binders);

            let do_suffix = if has_mem { " do" } else { "" };
            writeln!(
                s,
                "@[expose] def {}HighBlk{}Step {} : {} :={}",
                fn_name,
                bi,
                step_binders.join(" "),
                ret_ty,
                do_suffix
            )
            .unwrap();
            s.push_str(&pruned_ops);
            s.push_str(&tail_buf);
            writeln!(s).unwrap();

            // Standalone per-block step-equivalence lemma `<fn>HighBlk<bi>Step_eq_pure`.
            let fmt_k_eq_ty = |k1: &str, k2: &str, target: usize| -> String {
                let tparams = &ir.blocks[target].params;
                let mut qbinders = Vec::new();
                let mut qargs = Vec::new();
                for (qi, &ty) in tparams.iter().enumerate() {
                    let qn = format!("q{}", qi);
                    qbinders.push(format!("({} : {})", qn, lean_ty(ty)));
                    qargs.push(qn);
                }
                if is_state {
                    qbinders.push("(rw : List RWRegion)".to_string());
                    qargs.push("rw".to_string());
                }
                let lhs = fmt_app(k1, &qargs);
                let rhs = fmt_app(k2, &qargs);
                if qbinders.is_empty() {
                    format!("{} = {}", lhs, rhs)
                } else {
                    format!("∀ {}, {} = {}", qbinders.join(" "), lhs, rhs)
                }
            };

            let mut eq_binders = Vec::new();
            if blk_uses_sym {
                eq_binders.push("(symAddr : SymId → BitVec 64)".to_string());
            }
            if blk_has_load {
                eq_binders.push(format!("({} : List ReadRegion)", ro_name));
            }
            if stats.used_rodata
                && let Some(ref req) = rodata_req_prop
            {
                eq_binders.push(format!("(hro : {})", req));
            }
            let mut lhs_args = step_ctx_args.clone();
            let mut rhs_args = step_ctx_args.clone();
            let mut hk_names = Vec::new();
            match &blk.term {
                Term::Jump { target, .. } => {
                    let kty = fmt_cont_ty(&ir.blocks[*target].params, is_state, ret_ty);
                    eq_binders.push(format!("(k1 k2 : {})", kty));
                    eq_binders.push(format!("(hk : {})", fmt_k_eq_ty("k1", "k2", *target)));
                    lhs_args.push("k1".to_string());
                    rhs_args.push("k2".to_string());
                    hk_names.push("hk".to_string());
                }
                Term::CondBr { t_bid, f_bid, .. } => {
                    let kt_ty = fmt_cont_ty(&ir.blocks[*t_bid].params, is_state, ret_ty);
                    let kf_ty = fmt_cont_ty(&ir.blocks[*f_bid].params, is_state, ret_ty);
                    eq_binders.push(format!("(kt1 kt2 : {})", kt_ty));
                    eq_binders.push(format!("(hkt : {})", fmt_k_eq_ty("kt1", "kt2", *t_bid)));
                    eq_binders.push(format!("(kf1 kf2 : {})", kf_ty));
                    eq_binders.push(format!("(hkf : {})", fmt_k_eq_ty("kf1", "kf2", *f_bid)));
                    lhs_args.push("kt1".to_string());
                    lhs_args.push("kf1".to_string());
                    rhs_args.push("kt2".to_string());
                    rhs_args.push("kf2".to_string());
                    hk_names.push("hkt".to_string());
                    hk_names.push("hkf".to_string());
                }
                Term::Switch { cases, .. } => {
                    for tgt in switch_unique_targets(cases) {
                        let k1 = format!("k_b{}_1", tgt);
                        let k2 = format!("k_b{}_2", tgt);
                        let hk = format!("hk_b{}", tgt);
                        let kty = fmt_cont_ty(&ir.blocks[tgt].params, is_state, ret_ty);
                        eq_binders.push(format!("({} {} : {})", k1, k2, kty));
                        eq_binders.push(format!("({} : {})", hk, fmt_k_eq_ty(&k1, &k2, tgt)));
                        lhs_args.push(k1);
                        rhs_args.push(k2);
                        hk_names.push(hk);
                    }
                }
                _ => unreachable!(),
            }
            for (pi, &ty) in blk.params.iter().enumerate() {
                let nm = format!("p{}", pi);
                eq_binders.push(format!("({} : {})", nm, lean_ty(ty)));
                lhs_args.push(nm.clone());
                rhs_args.push(nm);
            }
            if is_state {
                eq_binders.push("(rw : List RWRegion)".to_string());
                lhs_args.push("rw".to_string());
                rhs_args.push("rw".to_string());
            }

            writeln!(
                s,
                "private theorem {}HighBlk{}Step_eq_pure {} :",
                fn_name,
                bi,
                eq_binders.join(" ")
            )
            .unwrap();
            writeln!(
                s,
                "    {}HighBlk{}Step {} = {}Blk{}Step {} := by",
                fn_name,
                bi,
                lhs_args.join(" "),
                fn_name,
                bi,
                rhs_args.join(" ")
            )
            .unwrap();
            writeln!(
                s,
                "  dsimp only [{}HighBlk{}Step, {}Blk{}Step]",
                fn_name, bi, fn_name, bi
            )
            .unwrap();
            fmt_high_block_eq_tactics(&mut s, "  ", &stats, prop_ineq);
            writeln!(s, "  simp only [{}]", hk_names.join(", ")).unwrap();
            writeln!(s, "  try rfl\n").unwrap();
        }

        // Emit non-mutual SCC dispatcher + O(|SCC|) `induction fuel` equivalence theorem.
        if !is_multi {
            let bi = scc[0];
            let blk = &ir.blocks[bi];
            let analysis = analyze_block(blk);
            let blk_has_load = block_has_load(blk);
            let blk_uses_sym = block_uses_sym(blk, &analysis.live);
            let p = blk.params.len();

            let mut ty_parts: Vec<&str> = vec!["Nat"];
            for &ty in &blk.params {
                ty_parts.push(lean_ty(ty));
            }
            if is_state {
                ty_parts.push("List RWRegion");
            }
            ty_parts.push(ret_ty);

            // Standalone recursive `def` (no `mutual` block!).
            writeln!(
                s,
                "@[expose] def {}HighFuelBlk{} {}: {}",
                fn_name,
                bi,
                ctx_bind_prefix,
                ty_parts.join(" → ")
            )
            .unwrap();
            let zero_pats = vec!["_"; p + usize::from(is_state)];
            if zero_pats.is_empty() {
                writeln!(s, "  | 0 => none").unwrap();
            } else {
                writeln!(s, "  | 0, {} => none", zero_pats.join(", ")).unwrap();
            }
            let mut succ_pats = vec!["fuel + 1".to_string()];
            let mut step_args = Vec::new();
            if blk_uses_sym {
                step_args.push("symAddr".to_string());
            }
            if blk_has_load {
                step_args.push(ro_name.to_string());
            }
            match &blk.term {
                Term::Jump { target, .. } => step_args.push(fmt_high_partial_call(*target)),
                Term::CondBr { t_bid, f_bid, .. } => {
                    step_args.push(fmt_high_partial_call(*t_bid));
                    step_args.push(fmt_high_partial_call(*f_bid));
                }
                Term::Switch { cases, .. } => {
                    for tgt in switch_unique_targets(cases) {
                        step_args.push(fmt_high_partial_call(tgt));
                    }
                }
                _ => unreachable!(),
            }
            for pi in 0..p {
                let nm = format!("p{}", pi);
                succ_pats.push(nm.clone());
                step_args.push(nm);
            }
            if is_state {
                succ_pats.push("rw".to_string());
                step_args.push("rw".to_string());
            }
            writeln!(
                s,
                "  | {} => {}HighBlk{}Step {}\n",
                succ_pats.join(", "),
                fn_name,
                bi,
                step_args.join(" ")
            )
            .unwrap();

            // `induction fuel` equivalence theorem for this 1-block cyclic SCC.
            let mut thm_binders = thm_ctx_binders.clone();
            thm_binders.push("(fuel : Nat)".to_string());
            let mut pbinders = Vec::new();
            let mut pargs = Vec::new();
            for (pi, &ty) in blk.params.iter().enumerate() {
                let nm = format!("p{}", pi);
                pbinders.push(format!("({} : {})", nm, lean_ty(ty)));
                pargs.push(nm);
            }
            if is_state {
                pbinders.push("(rw : List RWRegion)".to_string());
                pargs.push("rw".to_string());
            }
            let mut full_call = ctx_args_full.clone();
            full_call.push("fuel".to_string());
            full_call.extend(pargs.iter().cloned());

            let mut thm_full_call = thm_ctx_args.clone();
            thm_full_call.push("fuel".to_string());
            thm_full_call.extend(pargs.iter().cloned());

            let scc_thm = format!("{}HighFuelScc{}_eq_pure", fn_name, cyclic_scc_idx);
            let prop = if pbinders.is_empty() {
                format!(
                    "{}HighFuelBlk{} {} = {}PureFuelBlk{} {}",
                    fn_name,
                    bi,
                    full_call.join(" "),
                    fn_name,
                    bi,
                    full_call.join(" ")
                )
            } else {
                format!(
                    "∀ {}, {}HighFuelBlk{} {} = {}PureFuelBlk{} {}",
                    pbinders.join(" "),
                    fn_name,
                    bi,
                    full_call.join(" "),
                    fn_name,
                    bi,
                    full_call.join(" ")
                )
            };
            writeln!(
                s,
                "private theorem {} {} :",
                scc_thm,
                thm_binders.join(" ")
            )
            .unwrap();
            writeln!(s, "    {} := by", prop).unwrap();
            writeln!(s, "  induction fuel with").unwrap();
            if pargs.is_empty() {
                writeln!(s, "  | zero => rfl").unwrap();
            } else {
                writeln!(
                    s,
                    "  | zero => exact fun {} => rfl",
                    vec!["_"; pargs.len()].join(" ")
                )
                .unwrap();
            }
            writeln!(s, "  | succ fuel ih =>").unwrap();
            if !pargs.is_empty() {
                writeln!(s, "    intro {}", pargs.join(" ")).unwrap();
            }
            writeln!(
                s,
                "    rw [{}HighFuelBlk{}.eq_2, {}PureFuelBlk{}.eq_2]",
                fn_name, bi, fn_name, bi
            )
            .unwrap();
            let fmt_k_ih = |tgt: usize| -> String {
                if tgt == bi {
                    "ih".to_string()
                } else {
                    format!(
                        "({}HighFuelBlk{}_eq_pure {}fuel)",
                        fn_name, tgt, thm_ctx_arg_prefix
                    )
                }
            };
            let mut eq_args = Vec::new();
            if blk_uses_sym {
                eq_args.push("symAddr".to_string());
            }
            if blk_has_load {
                eq_args.push(ro_name.to_string());
            }
            if scc_used_rodata.get(&bi).copied().unwrap_or(false) && rodata_req_prop.is_some() {
                eq_args.push("hro".to_string());
            }
            match &blk.term {
                Term::Jump { target, .. } => {
                    eq_args.push(fmt_high_partial_call(*target));
                    eq_args.push(fmt_pure_partial_call(*target));
                    eq_args.push(fmt_k_ih(*target));
                }
                Term::CondBr { t_bid, f_bid, .. } => {
                    eq_args.push(fmt_high_partial_call(*t_bid));
                    eq_args.push(fmt_pure_partial_call(*t_bid));
                    eq_args.push(fmt_k_ih(*t_bid));
                    eq_args.push(fmt_high_partial_call(*f_bid));
                    eq_args.push(fmt_pure_partial_call(*f_bid));
                    eq_args.push(fmt_k_ih(*f_bid));
                }
                Term::Switch { cases, .. } => {
                    for tgt in switch_unique_targets(cases) {
                        eq_args.push(fmt_high_partial_call(tgt));
                        eq_args.push(fmt_pure_partial_call(tgt));
                        eq_args.push(fmt_k_ih(tgt));
                    }
                }
                _ => unreachable!(),
            }
            eq_args.extend(pargs.iter().cloned());
            writeln!(
                s,
                "    exact {}HighBlk{}Step_eq_pure {}\n",
                fn_name,
                bi,
                eq_args.join(" ")
            )
            .unwrap();

            // Expose `<fn>HighFuelBlk<bi>_eq_pure` with uniform binders.
            let mut blk_thm_binders = thm_binders;
            blk_thm_binders.extend(pbinders);
            writeln!(
                s,
                "private theorem {}HighFuelBlk{}_eq_pure {} :",
                fn_name,
                bi,
                blk_thm_binders.join(" ")
            )
            .unwrap();
            writeln!(
                s,
                "    {}HighFuelBlk{} {} = {}PureFuelBlk{} {} :=",
                fn_name,
                bi,
                full_call.join(" "),
                fn_name,
                bi,
                full_call.join(" ")
            )
            .unwrap();
            writeln!(s, "  {} {}\n", scc_thm, thm_full_call.join(" ")).unwrap();
        } else {
            // Multi-block cyclic SCC: flat `Nat.rec` record dispatcher (ZERO `mutual`!).
            let scc_fns_name = format!("{}HighScc{}Fns", fn_name, cyclic_scc_idx);
            let scc_run_name = format!("{}HighScc{}Run", fn_name, cyclic_scc_idx);
            let pure_scc_run_name = format!("{}Scc{}Run", fn_name, cyclic_scc_idx);
            let scc_inv_name = format!("{}HighScc{}Inv", fn_name, cyclic_scc_idx);
            let scc_thm_name = format!("{}HighFuelScc{}_eq_pure", fn_name, cyclic_scc_idx);

            writeln!(s, "structure {} where", scc_fns_name).unwrap();
            for &bi in scc {
                writeln!(
                    s,
                    "  f{} : {}",
                    bi,
                    fmt_cont_ty(&ir.blocks[bi].params, is_state, ret_ty)
                )
                .unwrap();
            }
            writeln!(s).unwrap();

            writeln!(
                s,
                "@[expose] def {} {}: Nat → {}",
                scc_run_name, ctx_bind_prefix, scc_fns_name
            )
            .unwrap();
            writeln!(s, "  | 0 => {{").unwrap();
            for &bi in scc {
                let nb = ir.blocks[bi].params.len() + usize::from(is_state);
                if nb == 0 {
                    writeln!(s, "      f{} := none", bi).unwrap();
                } else {
                    writeln!(s, "      f{} := fun {} => none", bi, vec!["_"; nb].join(" "))
                        .unwrap();
                }
            }
            writeln!(s, "    }}").unwrap();
            writeln!(s, "  | fuel + 1 =>").unwrap();
            writeln!(s, "    let prev := {} {}fuel", scc_run_name, ctx_arg_prefix).unwrap();
            writeln!(s, "    {{").unwrap();
            let fmt_high_scc_cont = |tgt: usize| -> String {
                if scc_set.contains(&tgt) {
                    format!("prev.f{}", tgt)
                } else {
                    fmt_high_partial_call(tgt)
                }
            };
            for &bi in scc {
                let blk = &ir.blocks[bi];
                let analysis = analyze_block(blk);
                let blk_has_load = block_has_load(blk);
                let blk_uses_sym = block_uses_sym(blk, &analysis.live);
                let mut step_args = Vec::new();
                if blk_uses_sym {
                    step_args.push("symAddr".to_string());
                }
                if blk_has_load {
                    step_args.push(ro_name.to_string());
                }
                match &blk.term {
                    Term::Jump { target, .. } => step_args.push(fmt_high_scc_cont(*target)),
                    Term::CondBr { t_bid, f_bid, .. } => {
                        step_args.push(fmt_high_scc_cont(*t_bid));
                        step_args.push(fmt_high_scc_cont(*f_bid));
                    }
                    Term::Switch { cases, .. } => {
                        for tgt in switch_unique_targets(cases) {
                            step_args.push(fmt_high_scc_cont(tgt));
                        }
                    }
                    _ => unreachable!(),
                }
                writeln!(
                    s,
                    "      f{} := {}HighBlk{}Step {}",
                    bi,
                    fn_name,
                    bi,
                    step_args.join(" ")
                )
                .unwrap();
            }
            writeln!(s, "    }}\n").unwrap();

            for &bi in scc {
                writeln!(
                    s,
                    "@[expose] def {}HighFuelBlk{} {}(fuel : Nat) := ({} {}fuel).f{}",
                    fn_name, bi, ctx_bind_prefix, scc_run_name, ctx_arg_prefix, bi
                )
                .unwrap();
            }
            writeln!(s).unwrap();

            // Flat `Prop` structure for O(|SCC|) induction without right-nested `And` chains.
            writeln!(
                s,
                "private structure {} {}(fuel : Nat) : Prop where",
                scc_inv_name, ctx_bind_prefix
            )
            .unwrap();
            for &bi in scc {
                let blk = &ir.blocks[bi];
                let mut pbinders = Vec::new();
                let mut pargs = Vec::new();
                for (pi, &ty) in blk.params.iter().enumerate() {
                    let nm = format!("p{}", pi);
                    pbinders.push(format!("({} : {})", nm, lean_ty(ty)));
                    pargs.push(nm);
                }
                if is_state {
                    pbinders.push("(rw : List RWRegion)".to_string());
                    pargs.push("rw".to_string());
                }
                let lhs = fmt_app(
                    &format!("({} {}fuel).f{}", scc_run_name, ctx_arg_prefix, bi),
                    &pargs,
                );
                let rhs = fmt_app(
                    &format!("({} {}fuel).f{}", pure_scc_run_name, ctx_arg_prefix, bi),
                    &pargs,
                );
                if pbinders.is_empty() {
                    writeln!(s, "  h{} : {} = {}", bi, lhs, rhs).unwrap();
                } else {
                    writeln!(s, "  h{} : ∀ {}, {} = {}", bi, pbinders.join(" "), lhs, rhs)
                        .unwrap();
                }
            }
            writeln!(s).unwrap();

            writeln!(
                s,
                "private theorem {} {}(fuel : Nat) :",
                scc_thm_name, thm_ctx_bind_prefix
            )
            .unwrap();
            writeln!(s, "    {} {}fuel := by", scc_inv_name, ctx_arg_prefix).unwrap();
            writeln!(s, "  induction fuel with").unwrap();
            writeln!(s, "  | zero =>").unwrap();
            writeln!(s, "    exact {{").unwrap();
            for &bi in scc {
                let nb = ir.blocks[bi].params.len() + usize::from(is_state);
                if nb == 0 {
                    writeln!(s, "      h{} := rfl", bi).unwrap();
                } else {
                    writeln!(s, "      h{} := fun {} => rfl", bi, vec!["_"; nb].join(" "))
                        .unwrap();
                }
            }
            writeln!(s, "    }}").unwrap();
            writeln!(s, "  | succ fuel ih =>").unwrap();
            writeln!(s, "    exact {{").unwrap();
            let fmt_high_rec_cont = |tgt: usize| -> String {
                if scc_set.contains(&tgt) {
                    format!("({} {}fuel).f{}", scc_run_name, ctx_arg_prefix, tgt)
                } else {
                    fmt_high_partial_call(tgt)
                }
            };
            let fmt_pure_rec_cont = |tgt: usize| -> String {
                if scc_set.contains(&tgt) {
                    format!("({} {}fuel).f{}", pure_scc_run_name, ctx_arg_prefix, tgt)
                } else {
                    fmt_pure_partial_call(tgt)
                }
            };
            let fmt_rec_ih = |tgt: usize| -> String {
                if scc_set.contains(&tgt) {
                    format!("ih.h{}", tgt)
                } else {
                    format!(
                        "({}HighFuelBlk{}_eq_pure {}fuel)",
                        fn_name, tgt, thm_ctx_arg_prefix
                    )
                }
            };
            for &bi in scc {
                let blk = &ir.blocks[bi];
                let analysis = analyze_block(blk);
                let blk_has_load = block_has_load(blk);
                let blk_uses_sym = block_uses_sym(blk, &analysis.live);
                let mut pargs: Vec<String> =
                    (0..blk.params.len()).map(|pi| format!("p{}", pi)).collect();
                if is_state {
                    pargs.push("rw".to_string());
                }
                let mut eq_args = Vec::new();
                if blk_uses_sym {
                    eq_args.push("symAddr".to_string());
                }
                if blk_has_load {
                    eq_args.push(ro_name.to_string());
                }
                if scc_used_rodata.get(&bi).copied().unwrap_or(false) && rodata_req_prop.is_some() {
                    eq_args.push("hro".to_string());
                }
                match &blk.term {
                    Term::Jump { target, .. } => {
                        eq_args.push(fmt_high_rec_cont(*target));
                        eq_args.push(fmt_pure_rec_cont(*target));
                        eq_args.push(fmt_rec_ih(*target));
                    }
                    Term::CondBr { t_bid, f_bid, .. } => {
                        eq_args.push(fmt_high_rec_cont(*t_bid));
                        eq_args.push(fmt_pure_rec_cont(*t_bid));
                        eq_args.push(fmt_rec_ih(*t_bid));
                        eq_args.push(fmt_high_rec_cont(*f_bid));
                        eq_args.push(fmt_pure_rec_cont(*f_bid));
                        eq_args.push(fmt_rec_ih(*f_bid));
                    }
                    Term::Switch { cases, .. } => {
                        for tgt in switch_unique_targets(cases) {
                            eq_args.push(fmt_high_rec_cont(tgt));
                            eq_args.push(fmt_pure_rec_cont(tgt));
                            eq_args.push(fmt_rec_ih(tgt));
                        }
                    }
                    _ => unreachable!(),
                }
                eq_args.extend(pargs.iter().cloned());
                let body = format!("{}HighBlk{}Step_eq_pure {}", fn_name, bi, eq_args.join(" "));
                if pargs.is_empty() {
                    writeln!(s, "      h{} := {}", bi, body).unwrap();
                } else {
                    writeln!(s, "      h{} := fun {} => {}", bi, pargs.join(" "), body).unwrap();
                }
            }
            writeln!(s, "    }}\n").unwrap();

            // Project individual `<fn>HighFuelBlk<bi>_eq_pure`.
            for &bi in scc {
                let blk = &ir.blocks[bi];
                let mut blk_binders = thm_ctx_binders.clone();
                blk_binders.push("(fuel : Nat)".to_string());
                let mut call_args = ctx_args_full.clone();
                call_args.push("fuel".to_string());
                let mut pargs = Vec::new();
                for (pi, &ty) in blk.params.iter().enumerate() {
                    let nm = format!("p{}", pi);
                    blk_binders.push(format!("({} : {})", nm, lean_ty(ty)));
                    call_args.push(nm.clone());
                    pargs.push(nm);
                }
                if is_state {
                    blk_binders.push("(rw : List RWRegion)".to_string());
                    call_args.push("rw".to_string());
                    pargs.push("rw".to_string());
                }
                writeln!(
                    s,
                    "private theorem {}HighFuelBlk{}_eq_pure {} :",
                    fn_name,
                    bi,
                    blk_binders.join(" ")
                )
                .unwrap();
                writeln!(
                    s,
                    "    {}HighFuelBlk{} {} = {}PureFuelBlk{} {} :=",
                    fn_name,
                    bi,
                    call_args.join(" "),
                    fn_name,
                    bi,
                    call_args.join(" ")
                )
                .unwrap();
                let proj = format!("({} {}fuel).h{}", scc_thm_name, thm_ctx_arg_prefix, bi);
                writeln!(s, "  {}\n", fmt_app(&proj, &pargs)).unwrap();
            }
        }

        cyclic_scc_idx += 1;
    }

    // 3. Top-level `<fn>HighFuel` and `<fn>High_eq_pure` with DWARF parameter names.
    let mut top_binders = ctx_binders_full.clone();
    let mut top_args = ctx_args_full.clone();
    top_binders.push("(fuel : Nat)".to_string());
    top_args.push("fuel".to_string());
    for (ai, &ty) in ir.params.iter().enumerate() {
        top_binders.push(format!("({} : {})", param_names[ai], lean_ty(ty)));
        top_args.push(param_names[ai].clone());
    }
    if is_state {
        top_binders.push("(rw : List RWRegion)".to_string());
        top_args.push("rw".to_string());
    }

    writeln!(
        s,
        "@[expose] def {}HighFuel {} : {} :=",
        fn_name,
        top_binders.join(" "),
        ret_ty
    )
    .unwrap();
    writeln!(s, "  {}HighFuelBlk{} {}\n", fn_name, ir.entry, top_args.join(" ")).unwrap();

    let mut top_thm_binders = top_binders.clone();
    if let Some(ref req) = rodata_req_prop {
        top_thm_binders.push(format!("(hro : {})", req));
    }
    let n_ctx = ctx_args_full.len();
    let mut entry_thm_args = Vec::new();
    entry_thm_args.extend(top_args[..n_ctx].iter().cloned());
    if rodata_req_prop.is_some() {
        entry_thm_args.push("hro".to_string());
    }
    entry_thm_args.extend(top_args[n_ctx..].iter().cloned());

    writeln!(
        s,
        "theorem {}High_eq_pure {} :",
        fn_name,
        top_thm_binders.join(" ")
    )
    .unwrap();
    writeln!(
        s,
        "    {}HighFuel {} = {}PureFuel {} :=",
        fn_name,
        top_args.join(" "),
        fn_name,
        top_args.join(" ")
    )
    .unwrap();
    writeln!(
        s,
        "  {}HighFuelBlk{}_eq_pure {}\n",
        fn_name,
        ir.entry,
        entry_thm_args.join(" ")
    )
    .unwrap();

    // 4. Auto-proved equivalence theorems for multi-block `whileStepFuel` natural loops.
    for (suffix, mb) in &multiblock_loops {
        emit_multiblock_loop_eq(
            &mut s,
            fn_name,
            suffix,
            mb,
            ir,
            plan,
            is_state,
            ro_name,
            &blk_scc_idx,
            &blk_emitted_binds,
        )?;
    }

    Ok(s)
}

/// Emit the `--emit-high` section layered above `--emit-pure`.
pub fn emit_high_section(fn_name: &str, ir: &IrFn, opts: &HighEmitOptions<'_>) -> Result<String> {
    let plan = validate_high_ir(ir)?;
    if plan.is_cyclic {
        emit_high_cyclic(fn_name, ir, &plan, opts)
    } else {
        emit_high_acyclic(fn_name, ir, &plan, opts)
    }
}

// ---------------------------------------------------------------------------
// Unified Monadic HighIR emission (`emit_monadic_high_section`)
// ---------------------------------------------------------------------------

/// Returns `true` iff `ir` is eligible for unified Monadic HighIR emission
/// (`emit_monadic_high_section`), covering all monadic-eligible `IrFn`s including
/// escaped stack `allocas`, `AllocaAddr`, direct/indirect calls, tail calls,
/// `Undef64`, `Unreachable`, and full AAPCS64 `argCount ≤ 8`.
pub fn can_emit_monadic_high(ir: &IrFn) -> bool {
    crate::monadic_emit::validate_monadic_ir(ir).is_ok()
}

fn is_monadic_high_internal_name(name: &str) -> bool {
    if matches!(name, "allocaBase" | "symAddr" | "fuel" | "ro" | "rw" | "env") {
        return true;
    }
    for prefix in ["v", "bs", "rv", "f", "p", "s", "q", "j"] {
        if let Some(rest) = name.strip_prefix(prefix) {
            if !rest.is_empty() && rest.chars().all(|c| c.is_ascii_digit()) {
                return true;
            }
        }
    }
    false
}

fn resolve_monadic_high_param_names(hints: &DwarfHints, count: usize) -> Vec<String> {
    let raw = hints.resolve_param_names(count);
    let mut used: BTreeSet<String> = BTreeSet::new();
    let mut out = Vec::with_capacity(count);
    for name in raw {
        let mut cand = if is_monadic_high_internal_name(&name) {
            format!("p_{}", name)
        } else {
            name
        };
        while !used.insert(cand.clone()) {
            cand.push('_');
        }
        out.push(cand);
    }
    out
}

fn monadic_block_has_call(blk: &BasicBlock) -> bool {
    blk.ops
        .iter()
        .any(|op| matches!(op, Op::Call { .. } | Op::CallIndirect { .. }))
}

fn monadic_block_has_effect(blk: &BasicBlock) -> bool {
    blk.ops.iter().any(|op| !matches!(op, Op::Pure(_, _)))
}

fn monadic_block_uses_sym_directly(blk: &BasicBlock, live: &[bool]) -> bool {
    let mut id = blk.params.len();
    for op in &blk.ops {
        match op {
            Op::Pure(PureOp::SymAddr(_, _), _) => {
                if live[id] {
                    return true;
                }
                id += 1;
            }
            Op::Pure(_, _)
            | Op::Undef64
            | Op::Load { .. }
            | Op::LoadD { .. }
            | Op::LoadQ { .. }
            | Op::LoadAtomic { .. }
            | Op::AtomicRmw { .. }
            | Op::Cas { .. }
            | Op::Stxr { .. } => id += 1,
            Op::LoadPair64 { .. } | Op::LoadPairQ { .. } => id += 2,
            Op::LoadVecN { n, .. } => id += *n,
            Op::Store { .. }
            | Op::StoreD { .. }
            | Op::StoreQ { .. }
            | Op::StorePair64 { .. }
            | Op::StorePairQ { .. }
            | Op::StoreVecN { .. }
            | Op::StoreAtomic { .. } => {}
            Op::Call { ret_count, .. } | Op::CallIndirect { ret_count, .. } => id += *ret_count,
        }
    }
    false
}

fn monadic_block_uses_alloca_directly(blk: &BasicBlock, live: &[bool]) -> bool {
    let mut id = blk.params.len();
    for op in &blk.ops {
        match op {
            Op::Pure(PureOp::AllocaAddr(_, _), _) => {
                if live[id] {
                    return true;
                }
                id += 1;
            }
            Op::Pure(_, _)
            | Op::Undef64
            | Op::Load { .. }
            | Op::LoadD { .. }
            | Op::LoadQ { .. }
            | Op::LoadAtomic { .. }
            | Op::AtomicRmw { .. }
            | Op::Cas { .. }
            | Op::Stxr { .. } => id += 1,
            Op::LoadPair64 { .. } | Op::LoadPairQ { .. } => id += 2,
            Op::LoadVecN { n, .. } => id += *n,
            Op::Store { .. }
            | Op::StoreD { .. }
            | Op::StoreQ { .. }
            | Op::StorePair64 { .. }
            | Op::StorePairQ { .. }
            | Op::StoreVecN { .. }
            | Op::StoreAtomic { .. } => {}
            Op::Call { ret_count, .. } | Op::CallIndirect { ret_count, .. } => id += *ret_count,
        }
    }
    false
}

fn fmt_high_val_ctor(v: &HighVal) -> String {
    match v.ty {
        ParamTy::I32 => format!(".i32 {}", coerce_as32(v)),
        ParamTy::I64 => format!(".i64 {}", coerce_as64(v)),
        ParamTy::V128 => format!(".v128 {}", coerce_as128(v)),
        ParamTy::Flags => format!(".flags {}", coerce_as_flags(v)),
    }
}

fn fmt_high_val_args(idxs: &[usize], env: &[HighVal]) -> Result<String> {
    let mut elems = Vec::with_capacity(idxs.len());
    for &db in idxs {
        elems.push(fmt_high_val_ctor(lookup_high(env, db)?));
    }
    Ok(format!("[{}]", elems.join(", ")))
}

fn fmt_high_lean_env_list(env: &[HighVal]) -> String {
    let elems: Vec<String> = env.iter().rev().map(fmt_high_val_ctor).collect();
    format!("[{}]", elems.join(", "))
}

fn fmt_ir_cond_expr_high(c: &Cond) -> String {
    match *c {
        Cond::Flags(cc, idx) => format!(".flags {} {}", fmt_cond(cc), idx),
        Cond::EqZero32(idx) => format!(".eqZero32 {}", idx),
        Cond::NeZero32(idx) => format!(".neZero32 {}", idx),
        Cond::EqZero64(idx) => format!(".eqZero64 {}", idx),
        Cond::NeZero64(idx) => format!(".neZero64 {}", idx),
        Cond::BitZero64(idx, bit) => format!(".bitZero64 {} {}", idx, bit),
        Cond::BitOne64(idx, bit) => format!(".bitOne64 {} {}", idx, bit),
    }
}

fn fmt_monadic_fallback_term_cont(
    fn_name: &str,
    blk: &BasicBlock,
    sym_expr: &str,
    ab_expr: &str,
) -> String {
    let ir_expr = format!("{}IR", fn_name);
    match &blk.term {
        Term::Ret(vals) => {
            let idxs: Vec<String> = vals.iter().map(|i| i.to_string()).collect();
            format!("fun env => .ret (envGetList env [{}])", idxs.join(", "))
        }
        Term::Jump { target, args } => {
            let idxs: Vec<String> = args.iter().map(|i| i.to_string()).collect();
            format!(
                "fun env => evalMonadicFuel {} {} {} fuel {} (envGetList env [{}])",
                ir_expr,
                sym_expr,
                ab_expr,
                target,
                idxs.join(", ")
            )
        }
        Term::CondBr {
            cond,
            t_bid,
            t_args,
            f_bid,
            f_args,
        } => {
            let t_idxs: Vec<String> = t_args.iter().map(|i| i.to_string()).collect();
            let f_idxs: Vec<String> = f_args.iter().map(|i| i.to_string()).collect();
            let cond_ir = fmt_ir_cond_expr_high(cond);
            format!(
                "fun env => if evalCond env ({}) then evalMonadicFuel {} {} {} fuel {} (envGetList env [{}]) else evalMonadicFuel {} {} {} fuel {} (envGetList env [{}])",
                cond_ir,
                ir_expr,
                sym_expr,
                ab_expr,
                t_bid,
                t_idxs.join(", "),
                ir_expr,
                sym_expr,
                ab_expr,
                f_bid,
                f_idxs.join(", ")
            )
        }
        Term::TailCall { sym_id, args } => {
            let idxs: Vec<String> = args.iter().map(|i| i.to_string()).collect();
            format!(
                "fun env => .tailCall {} (envGetList env [{}])",
                sym_id,
                idxs.join(", ")
            )
        }
        Term::CallNoRet { sym, args } => {
            let idxs: Vec<String> = args.iter().map(|i| i.to_string()).collect();
            format!(
                "fun env => .callNoRet {} (envGetList env [{}])",
                sym,
                idxs.join(", ")
            )
        }
        Term::TailCallIndirect { target, args, .. } => {
            let idxs: Vec<String> = args.iter().map(|i| i.to_string()).collect();
            format!(
                "fun env => .tailCallIndirect (envGet env {}).as64 (envGetList env [{}])",
                target,
                idxs.join(", ")
            )
        }
        Term::Switch { scrut, cases } => {
            let entries: Vec<String> = cases
                .iter()
                .map(|(k, tgt, args)| {
                    let idxs: Vec<String> = args.iter().map(|i| i.to_string()).collect();
                    format!("(0x{:x}#64, {}, [{}])", k, tgt, idxs.join(", "))
                })
                .collect();
            format!(
                "fun env => match VDec.Extract.lookupSwitch (envGet env {}).as64 [{}] with | some (tgt, jargs) => evalMonadicFuel {} {} {} fuel tgt (envGetList env jargs) | none => .fail",
                scrut,
                entries.join(", "),
                ir_expr,
                sym_expr,
                ab_expr
            )
        }
        Term::Unreachable => "fun _ => .fail".to_string(),
    }
}

fn fmt_monadic_cont_ty(params: &[ParamTy]) -> String {
    let mut parts: Vec<&str> = params.iter().map(|&t| lean_ty(t)).collect();
    parts.push("MProg (List Val)");
    parts.join(" → ")
}

fn fmt_monadic_lens_unfold_tactic(out: &mut String, indent: &str, used_lenses: &[UsedLens]) {
    if used_lenses.is_empty() {
        return;
    }
    let mut simp_items: Vec<String> = Vec::new();
    let mut has_read = false;
    let mut has_write = false;
    let mut has_u8_read = false;
    let mut lens_names: BTreeSet<String> = BTreeSet::new();
    let mut width_ctors: BTreeSet<&'static str> = BTreeSet::new();
    for ul in used_lenses {
        if ul.is_write {
            has_write = true;
        } else {
            has_read = true;
            if ul.fm.bits == 8 {
                has_u8_read = true;
            }
        }
        lens_names.insert(ul.fm.lens_expr());
        width_ctors.insert(match ul.fm.bits {
            8 => "VDec.High.FieldLens.u8",
            16 => "VDec.High.FieldLens.u16",
            32 => "VDec.High.FieldLens.u32",
            _ => "VDec.High.FieldLens.u64",
        });
    }
    if has_read {
        writeln!(
            out,
            "{}have hbindMapM : ∀ {{α β γ : Type}} (m : MProg α) (f : α → β) (k : β → MProg γ), (do let x ← m.map f; k x) = (do let a ← m; k (f a)) := fun m f k => by simp only [Bind.bind, MProg.map, MProg.bind_assoc, MProg.ret_bind]",
            indent
        )
        .unwrap();
        simp_items.push("VDec.Transfer.readFieldM".to_string());
    }
    if has_write {
        simp_items.push("VDec.Transfer.writeFieldM".to_string());
    }
    for name in lens_names {
        simp_items.push(name);
    }
    for ctor in width_ctors {
        simp_items.push(ctor.to_string());
    }
    if has_read {
        simp_items.push("hbindMapM".to_string());
    }
    if has_u8_read {
        writeln!(
            out,
            "{}have hgetD0 : ∀ bs : List (BitVec 8), bs.getD 0 0#8 = bs.headD 0#8 := fun bs => by cases bs <;> rfl",
            indent
        )
        .unwrap();
        simp_items.push("hgetD0".to_string());
    }
    writeln!(out, "{}simp only [{}]", indent, simp_items.join(", ")).unwrap();
}

/// Emit the tactic proof body equating a `MonadicHigh*` block to its `Monadic*` counterpart.
///
/// For blocks containing `Op::Call` / `Op::CallIndirect`, peels outer `MProg.bind` steps and
/// `match _rv` arms BEFORE running `vdec_fuse` / `vdec_norm` / `simp`, isolating the fallback
/// `(evalMonadicOps ... (<fn>_ir_<bi>.ops.drop K) ...).bind ...` arm behind `congrArg` so
/// Lean never reduces `ops.drop` or unfolds `<fn>IR` via `whnf`.
fn emit_monadic_high_eq_tactics(
    s: &mut String,
    base_indent: &str,
    blk: &BasicBlock,
    succ_lemmas: &[String],
    is_diamond: bool,
) {
    let emit_tail = |out: &mut String, ind: &str| {
        writeln!(out, "{}all_goals try vdec_fuse", ind).unwrap();
        writeln!(out, "{}all_goals try vdec_norm", ind).unwrap();
        writeln!(out, "{}all_goals try vdec_fuse", ind).unwrap();
        writeln!(out, "{}all_goals try simp only [decide_eq_true_eq]", ind).unwrap();
        writeln!(out, "{}all_goals try simp only [BitVec.reduceAdd]", ind).unwrap();
        if !succ_lemmas.is_empty() {
            writeln!(out, "{}all_goals simp only [{}]", ind, succ_lemmas.join(", ")).unwrap();
        }
        if is_diamond {
            writeln!(out, "{}all_goals (split <;> simp only [*, Bool.false_eq_true, ↓reduceIte])", ind).unwrap();
        }
        writeln!(out, "{}all_goals try rfl", ind).unwrap();
    };

    let last_call_idx = blk
        .ops
        .iter()
        .rposition(|op| matches!(op, Op::Call { .. } | Op::CallIndirect { .. }));
    let Some(last_call) = last_call_idx else {
        emit_tail(s, base_indent);
        return;
    };

    let close_fallback = |out: &mut String, ind: &str, has_rem_ops: bool| {
        writeln!(out, "{}all_goals try dsimp (config := {{ zeta := false }}) only", ind).unwrap();
        if has_rem_ops {
            writeln!(
                out,
                "{}all_goals try (refine congrArg (fun _e => (evalMonadicOps _ _ _ _e).bind _) ?_)",
                ind
            )
            .unwrap();
        }
        writeln!(out, "{}all_goals try vdec_fuse", ind).unwrap();
        writeln!(out, "{}all_goals try vdec_norm", ind).unwrap();
        writeln!(out, "{}all_goals try vdec_fuse", ind).unwrap();
        writeln!(out, "{}all_goals try simp only [decide_eq_true_eq]", ind).unwrap();
        writeln!(out, "{}all_goals try simp only [BitVec.reduceAdd]", ind).unwrap();
        writeln!(out, "{}all_goals try rfl", ind).unwrap();
    };

    writeln!(
        s,
        "{}try dsimp (config := {{ zeta := false }}) only [Bind.bind, SeqRight.seqRight]",
        base_indent
    )
    .unwrap();

    let mut cur_indent = base_indent.to_string();
    for (op_idx, op) in blk.ops[..=last_call].iter().enumerate() {
        match op {
            Op::Pure(_, _) => {}
            Op::Call { ret_count, .. } | Op::CallIndirect { ret_count, .. } => {
                let rv = format!("_rv{}", op_idx);
                let has_rem = op_idx + 1 < blk.ops.len();
                writeln!(
                    s,
                    "{}refine congr (congrArg MProg.bind ?_) (funext fun {} => ?_)",
                    cur_indent, rv
                )
                .unwrap();
                writeln!(
                    s,
                    "{}· (try vdec_fuse); (try vdec_norm); (try vdec_fuse); (try simp only [decide_eq_true_eq]); (try simp only [BitVec.reduceAdd]); try rfl",
                    cur_indent
                )
                .unwrap();
                // Destructure `_rv` into `ret_count` `.i64 _` elements; close every mismatch arm
                // immediately behind `congrArg` without unfolding `ops.drop` or `<fn>IR`.
                let mut tail_var = rv;
                let mut val_vars = Vec::with_capacity(*ret_count);
                for k in 0..*ret_count {
                    let vk = format!("_v{}_{}", op_idx, k);
                    let tk = format!("_t{}_{}", op_idx, k);
                    let fb_ind = format!("{}  ", cur_indent);
                    writeln!(s, "{}cases {} with", cur_indent, tail_var).unwrap();
                    writeln!(s, "{}| nil =>", cur_indent).unwrap();
                    close_fallback(s, &fb_ind, has_rem);
                    writeln!(s, "{}| cons {} {} =>", cur_indent, vk, tk).unwrap();
                    cur_indent.push_str("  ");
                    val_vars.push(vk);
                    tail_var = tk;
                }
                let fb_ind = format!("{}  ", cur_indent);
                writeln!(s, "{}cases {} with", cur_indent, tail_var).unwrap();
                writeln!(s, "{}| cons _ _ =>", cur_indent).unwrap();
                close_fallback(s, &fb_ind, has_rem);
                writeln!(s, "{}| nil =>", cur_indent).unwrap();
                cur_indent.push_str("  ");
                for vk in val_vars {
                    let vfb_ind = format!("{}  ", cur_indent);
                    writeln!(s, "{}cases {} with", cur_indent, vk).unwrap();
                    writeln!(s, "{}| i32 _ =>", cur_indent).unwrap();
                    close_fallback(s, &vfb_ind, has_rem);
                    writeln!(s, "{}| v128 _ =>", cur_indent).unwrap();
                    close_fallback(s, &vfb_ind, has_rem);
                    writeln!(s, "{}| flags _ =>", cur_indent).unwrap();
                    close_fallback(s, &vfb_ind, has_rem);
                    writeln!(s, "{}| i64 _ =>", cur_indent).unwrap();
                    cur_indent.push_str("  ");
                }
                writeln!(
                    s,
                    "{}all_goals try dsimp (config := {{ zeta := false }}) only",
                    cur_indent
                )
                .unwrap();
                writeln!(
                    s,
                    "{}all_goals try dsimp (config := {{ zeta := false }}) only [Bind.bind, SeqRight.seqRight]",
                    cur_indent
                )
                .unwrap();
                writeln!(s, "{}all_goals", cur_indent).unwrap();
                cur_indent.push_str("  ");
            }
            _ => {
                writeln!(
                    s,
                    "{}refine congr (congrArg MProg.bind ?_) (funext fun _ => ?_)",
                    cur_indent
                )
                .unwrap();
                writeln!(
                    s,
                    "{}· (try vdec_fuse); (try vdec_norm); (try vdec_fuse); (try simp only [decide_eq_true_eq]); (try simp only [BitVec.reduceAdd]); try rfl",
                    cur_indent
                )
                .unwrap();
            }
        }
    }
    emit_tail(s, &cur_indent);
}

/// Emit the tactic proof body showing `VDec.Extract.MProgTypedRefines` between a `MonadicHigh*`
/// block (using clean `VDec.Extract.doCall{0,1,2}` without `ops.drop` fallback arms) and its
/// `Monadic*` counterpart.
fn emit_monadic_high_refines_tactics(
    s: &mut String,
    base_indent: &str,
    blk: &BasicBlock,
    succ_refines: &BTreeMap<usize, String>,
    diamond_join: Option<usize>,
) {
    let norm_eq_line = "(try vdec_fuse); (try vdec_norm); (try vdec_fuse); (try simp only [decide_eq_true_eq]); (try simp only [BitVec.reduceAdd]); try rfl";
    let norm_cond_line = "(try vdec_fuse); (try vdec_norm); (try vdec_fuse); (try simp only [decide_eq_true_eq]); (try simp only [BitVec.reduceAdd])";

    let emit_succ_branch = |out: &mut String, ind: &str, tgt: usize| {
        if let Some(ref_expr) = succ_refines.get(&tgt) {
            writeln!(
                out,
                "{}refine (VDec.Extract.MProgTypedRefines.of_eq ?_).trans ({})",
                ind, ref_expr
            )
            .unwrap();
            writeln!(out, "{}{}", ind, norm_eq_line).unwrap();
        } else {
            writeln!(out, "{}refine VDec.Extract.MProgTypedRefines.of_eq ?_", ind).unwrap();
            writeln!(out, "{}{}", ind, norm_eq_line).unwrap();
        }
    };

    let emit_term = |out: &mut String, ind: &str| match &blk.term {
        Term::Ret(_)
        | Term::TailCall { .. }
        | Term::CallNoRet { .. }
        | Term::TailCallIndirect { .. } => {
            writeln!(out, "{}refine VDec.Extract.MProgTypedRefines.of_eq ?_", ind).unwrap();
            writeln!(out, "{}{}", ind, norm_eq_line).unwrap();
        }
        Term::Unreachable => {
            writeln!(out, "{}exact VDec.Extract.MProgTypedRefines.refl _", ind).unwrap();
        }
        Term::Jump { target, .. } => {
            emit_succ_branch(out, ind, *target);
        }
        Term::CondBr { t_bid, f_bid, .. } => {
            writeln!(out, "{}{}", ind, norm_cond_line).unwrap();
            if let Some(join_bid) = diamond_join {
                writeln!(out, "{}split", ind).unwrap();
                let sub = format!("{}  ", ind);
                for _ in 0..2 {
                    writeln!(out, "{}· simp only [*, Bool.false_eq_true, ↓reduceIte]", ind).unwrap();
                    emit_succ_branch(out, &sub, join_bid);
                }
            } else {
                writeln!(
                    out,
                    "{}refine VDec.Extract.MProgTypedRefines.ite_congr (fun _ => ?_) (fun _ => ?_)",
                    ind
                )
                .unwrap();
                let sub = format!("{}  ", ind);
                writeln!(out, "{}·", ind).unwrap();
                emit_succ_branch(out, &sub, *t_bid);
                writeln!(out, "{}·", ind).unwrap();
                emit_succ_branch(out, &sub, *f_bid);
            }
        }
        Term::Switch { cases, .. } => {
            writeln!(out, "{}{}", ind, norm_cond_line).unwrap();
            writeln!(out, "{}split", ind).unwrap();
            let sub = format!("{}  ", ind);
            for &(_, tgt, _) in cases {
                writeln!(out, "{}·", ind).unwrap();
                emit_succ_branch(out, &sub, tgt);
            }
            writeln!(out, "{}· exact VDec.Extract.MProgTypedRefines.refl _", ind).unwrap();
        }
    };

    let close_fallback = |out: &mut String, ind: &str, has_rem_ops: bool| {
        writeln!(out, "{}all_goals refine VDec.Extract.MProgTypedRefines.of_eq ?_", ind).unwrap();
        writeln!(out, "{}all_goals try dsimp (config := {{ zeta := false }}) only", ind).unwrap();
        if has_rem_ops {
            writeln!(
                out,
                "{}all_goals try (refine congrArg (fun _e => (evalMonadicOps _ _ _ _e).bind _) ?_)",
                ind
            )
            .unwrap();
        }
        writeln!(out, "{}all_goals try vdec_fuse", ind).unwrap();
        writeln!(out, "{}all_goals try vdec_norm", ind).unwrap();
        writeln!(out, "{}all_goals try vdec_fuse", ind).unwrap();
        writeln!(out, "{}all_goals try simp only [decide_eq_true_eq]", ind).unwrap();
        writeln!(out, "{}all_goals try simp only [BitVec.reduceAdd]", ind).unwrap();
        writeln!(out, "{}all_goals try rfl", ind).unwrap();
    };

    writeln!(
        s,
        "{}try dsimp (config := {{ zeta := false }}) only [Bind.bind, SeqRight.seqRight]",
        base_indent
    )
    .unwrap();

    let mut cur_indent = base_indent.to_string();
    for (op_idx, op) in blk.ops.iter().enumerate() {
        match op {
            Op::Pure(_, _) => {}
            Op::Call { ret_count, .. } if *ret_count <= 2 => {
                let (ctor, match_thm, lam) = match *ret_count {
                    0 => ("doCall0", "call0_match", "?_"),
                    1 => ("doCall1", "call1_match", "fun _ => ?_"),
                    2 => ("doCall2", "call2_match", "fun _ _ => ?_"),
                    _ => unreachable!(),
                };
                writeln!(s, "{}rw [MProg.doCall_bind]", cur_indent).unwrap();
                writeln!(
                    s,
                    "{}refine (VDec.Extract.MProgTypedRefines.of_eq (congrArg (fun _a => (VDec.Extract.{} _ _a).bind _) ?_)).trans (VDec.Extract.MProgTypedRefines.{} {})",
                    cur_indent, ctor, match_thm, lam
                )
                .unwrap();
                writeln!(s, "{}· {}", cur_indent, norm_eq_line).unwrap();
                if *ret_count == 2 {
                    writeln!(s, "{}try dsimp only", cur_indent).unwrap();
                }
                writeln!(
                    s,
                    "{}try dsimp (config := {{ zeta := false }}) only [Bind.bind, SeqRight.seqRight]",
                    cur_indent
                )
                .unwrap();
            }
            Op::Call { ret_count, .. } | Op::CallIndirect { ret_count, .. } => {
                let rv = format!("_rv{}", op_idx);
                let has_rem = op_idx + 1 < blk.ops.len();
                writeln!(
                    s,
                    "{}refine VDec.Extract.MProgTypedRefines.bind_congr (VDec.Extract.MProgTypedRefines.of_eq ?_) fun {} => ?_",
                    cur_indent, rv
                )
                .unwrap();
                writeln!(s, "{}· {}", cur_indent, norm_eq_line).unwrap();
                let mut tail_var = rv;
                let mut val_vars = Vec::with_capacity(*ret_count);
                for k in 0..*ret_count {
                    let vk = format!("_v{}_{}", op_idx, k);
                    let tk = format!("_t{}_{}", op_idx, k);
                    let fb_ind = format!("{}  ", cur_indent);
                    writeln!(s, "{}cases {} with", cur_indent, tail_var).unwrap();
                    writeln!(s, "{}| nil =>", cur_indent).unwrap();
                    close_fallback(s, &fb_ind, has_rem);
                    writeln!(s, "{}| cons {} {} =>", cur_indent, vk, tk).unwrap();
                    cur_indent.push_str("  ");
                    val_vars.push(vk);
                    tail_var = tk;
                }
                let fb_ind = format!("{}  ", cur_indent);
                writeln!(s, "{}cases {} with", cur_indent, tail_var).unwrap();
                writeln!(s, "{}| cons _ _ =>", cur_indent).unwrap();
                close_fallback(s, &fb_ind, has_rem);
                writeln!(s, "{}| nil =>", cur_indent).unwrap();
                cur_indent.push_str("  ");
                for vk in val_vars {
                    let vfb_ind = format!("{}  ", cur_indent);
                    writeln!(s, "{}cases {} with", cur_indent, vk).unwrap();
                    writeln!(s, "{}| i32 _ =>", cur_indent).unwrap();
                    close_fallback(s, &vfb_ind, has_rem);
                    writeln!(s, "{}| v128 _ =>", cur_indent).unwrap();
                    close_fallback(s, &vfb_ind, has_rem);
                    writeln!(s, "{}| flags _ =>", cur_indent).unwrap();
                    close_fallback(s, &vfb_ind, has_rem);
                    writeln!(s, "{}| i64 _ =>", cur_indent).unwrap();
                    cur_indent.push_str("  ");
                }
                writeln!(
                    s,
                    "{}all_goals try dsimp (config := {{ zeta := false }}) only",
                    cur_indent
                )
                .unwrap();
                writeln!(
                    s,
                    "{}all_goals try dsimp (config := {{ zeta := false }}) only [Bind.bind, SeqRight.seqRight]",
                    cur_indent
                )
                .unwrap();
                writeln!(s, "{}all_goals", cur_indent).unwrap();
                cur_indent.push_str("  ");
            }
            _ => {
                writeln!(
                    s,
                    "{}refine VDec.Extract.MProgTypedRefines.bind_congr (VDec.Extract.MProgTypedRefines.of_eq ?_) fun _ => ?_",
                    cur_indent
                )
                .unwrap();
                writeln!(s, "{}· {}", cur_indent, norm_eq_line).unwrap();
            }
        }
    }
    emit_term(s, &cur_indent);
}

/// Emit a structural `MProgTypedRefines` monotonicity proof comparing the same `MonadicHigh*`
/// block body against itself with monotone continuation hypotheses `succ_mono`.
fn emit_monadic_high_mono_tactics(
    s: &mut String,
    base_indent: &str,
    blk: &BasicBlock,
    succ_mono: &BTreeMap<usize, String>,
) {
    writeln!(
        s,
        "{}try dsimp (config := {{ zeta := false }}) only [Bind.bind, SeqRight.seqRight]",
        base_indent
    )
    .unwrap();
    for op in &blk.ops {
        if !matches!(op, Op::Pure(_, _)) {
            writeln!(
                s,
                "{}refine VDec.Extract.MProgTypedRefines.bind_congr (.refl _) fun _ => ?_",
                base_indent
            )
            .unwrap();
        }
    }
    match &blk.term {
        Term::Ret(_)
        | Term::TailCall { .. }
        | Term::CallNoRet { .. }
        | Term::TailCallIndirect { .. }
        | Term::Unreachable => {
            writeln!(s, "{}exact VDec.Extract.MProgTypedRefines.refl _", base_indent).unwrap();
        }
        Term::Jump { target, .. } => {
            writeln!(s, "{}exact {}", base_indent, succ_mono[target]).unwrap();
        }
        Term::CondBr { t_bid, f_bid, .. } => {
            writeln!(
                s,
                "{}refine VDec.Extract.MProgTypedRefines.ite_congr (fun _ => {}) (fun _ => {})",
                base_indent, succ_mono[t_bid], succ_mono[f_bid]
            )
            .unwrap();
        }
        Term::Switch { cases, .. } => {
            writeln!(s, "{}split", base_indent).unwrap();
            for &(_, tgt, _) in cases {
                writeln!(s, "{}· exact {}", base_indent, succ_mono[&tgt]).unwrap();
            }
            writeln!(s, "{}· exact VDec.Extract.MProgTypedRefines.refl _", base_indent).unwrap();
        }
    }
}

/// Emit fused `do`-notation `MProg` ops and terminator for a block starting at `start_op`,
/// applying flag fusion, cast/const cleanup, `readFieldM`/`writeFieldM` lens rewrites,
/// `MProg.undef64M`, and nested `match rv` continuations for calls.
#[allow(clippy::too_many_arguments)]
fn emit_monadic_high_ops_and_term<FTerm>(
    s: &mut String,
    indent: &str,
    fn_name: &str,
    bi: usize,
    blk: &BasicBlock,
    start_op: usize,
    analysis: &BlockAnalysis,
    env: &mut Vec<HighVal>,
    sym_expr: &str,
    ab_expr: &str,
    opts: &HighEmitOptions<'_>,
    blk_param_structs: &BTreeMap<usize, String>,
    used_lenses: &mut Vec<UsedLens>,
    typed_calls: bool,
    emit_term: &mut FTerm,
) -> Result<()>
where
    FTerm: FnMut(&mut String, &str, &[HighVal]) -> Result<()>,
{
    let resolve_lens =
        |cur_env: &[HighVal], addr_v: &HighVal, width: MemWidth| -> Option<(String, FieldMatch)> {
            if !opts.emit_lenses {
                return None;
            }
            let (pi, off) = match addr_v.origin {
                ValOrigin::Param(pi) => (pi, 0usize),
                ValOrigin::ParamPlusConst(pi, off) => (pi, off),
                _ => return None,
            };
            let sname = blk_param_structs.get(&pi)?;
            let fm = lens_emit::lookup_field(opts.hints, sname, off, width)?;
            let base_expr = cur_env.get(pi)?.expr.clone();
            Some((base_expr, fm))
        };

    let mut ops_buf = String::new();
    for op_idx in start_op..blk.ops.len() {
        let op = &blk.ops[op_idx];
        match op {
            Op::Pure(pure_op, args) => {
                let id = env.len();
                let res = eval_high_pure_op(pure_op, args, env)?;
                if !analysis.live[id] || analysis.flag_fully_fused[id] {
                    env.push(HighVal {
                        expr: res.expr,
                        ty: res.ty,
                        is_atom: res.is_atom,
                        origin: res.origin,
                        flag_def: res.flag_def,
                        rodata_origin: res.rodata_origin,
                        scaled_index: res.scaled_index,
                    });
                } else if res.is_atom {
                    env.push(HighVal {
                        expr: res.expr,
                        ty: res.ty,
                        is_atom: true,
                        origin: res.origin,
                        flag_def: res.flag_def,
                        rodata_origin: res.rodata_origin,
                        scaled_index: res.scaled_index,
                    });
                } else {
                    let vname = format!("v{}", id);
                    writeln!(ops_buf, "{}let {} : {} := {}", indent, vname, lean_ty(res.ty), res.expr)
                        .unwrap();
                    env.push(HighVal {
                        expr: vname,
                        ty: res.ty,
                        is_atom: true,
                        origin: res.origin,
                        flag_def: res.flag_def,
                        rodata_origin: res.rodata_origin,
                        scaled_index: res.scaled_index,
                    });
                }
            }
            Op::Undef64 => {
                let id = env.len();
                let vname = format!("v{}", id);
                if analysis.live[id] {
                    writeln!(ops_buf, "{}let {} ← MProg.undef64M", indent, vname).unwrap();
                    env.push(HighVal {
                        expr: vname,
                        ty: ParamTy::I64,
                        is_atom: true,
                        origin: ValOrigin::Other,
                        flag_def: None,
                        rodata_origin: None,
                        scaled_index: None,
                    });
                } else {
                    writeln!(ops_buf, "{}let _ ← MProg.undef64M", indent).unwrap();
                    env.push(HighVal {
                        expr: "0#64".into(),
                        ty: ParamTy::I64,
                        is_atom: true,
                        origin: ValOrigin::Other,
                        flag_def: None,
                        rodata_origin: None,
                        scaled_index: None,
                    });
                }
            }
            Op::Load {
                width,
                signed,
                out64,
                addr,
            } => {
                let id = env.len();
                let addr_v = lookup_high(env, *addr)?.clone();
                let addr_expr = coerce_as64(&addr_v);
                if !signed {
                    if let Some((base_expr, fm)) = resolve_lens(env, &addr_v, *width) {
                        let lens = fm.lens_expr();
                        let target_bits = if *out64 { 64 } else { 32 };
                        let ty = if *out64 { ParamTy::I64 } else { ParamTy::I32 };
                        let fname = format!("f{}", id);
                        if analysis.live[id] {
                            writeln!(
                                ops_buf,
                                "{}let {} ← VDec.Transfer.readFieldM {} {}",
                                indent, fname, lens, base_expr
                            )
                            .unwrap();
                            used_lenses.push(UsedLens {
                                fm: fm.clone(),
                                is_write: false,
                            });
                            if fm.bits == target_bits {
                                env.push(HighVal {
                                    expr: fname,
                                    ty,
                                    is_atom: true,
                                    origin: ValOrigin::Other,
                                    flag_def: None,
                                    rodata_origin: None,
                                    scaled_index: None,
                                });
                            } else {
                                let vname = format!("v{}", id);
                                writeln!(
                                    ops_buf,
                                    "{}let {} : {} := {}.zeroExtend {}",
                                    indent,
                                    vname,
                                    lean_ty(ty),
                                    fname,
                                    target_bits
                                )
                                .unwrap();
                                env.push(HighVal {
                                    expr: vname,
                                    ty,
                                    is_atom: true,
                                    origin: ValOrigin::ZeroExtend {
                                        inner: fname,
                                        from_bits: fm.bits,
                                        to_bits: target_bits,
                                    },
                                    flag_def: None,
                                    rodata_origin: None,
                                    scaled_index: None,
                                });
                            }
                        } else {
                            writeln!(
                                ops_buf,
                                "{}let _ ← VDec.Transfer.readFieldM {} {}",
                                indent, lens, base_expr
                            )
                            .unwrap();
                            used_lenses.push(UsedLens {
                                fm,
                                is_write: false,
                            });
                            env.push(HighVal {
                                expr: format!("0#{}", target_bits),
                                ty,
                                is_atom: true,
                                origin: ValOrigin::Other,
                                flag_def: None,
                                rodata_origin: None,
                                scaled_index: None,
                            });
                        }
                        continue;
                    }
                }
                let bs_name = format!("bs{}", id);
                let vname = format!("v{}", id);
                let (ty, decode_expr, origin) = emit_decode_load(*width, *signed, *out64, &bs_name);
                if analysis.live[id] {
                    writeln!(
                        ops_buf,
                        "{}let {} ← MProg.load {} {}",
                        indent,
                        bs_name,
                        addr_expr,
                        fmt_mem_width(*width)
                    )
                    .unwrap();
                    writeln!(
                        ops_buf,
                        "{}let {} : {} := {}",
                        indent,
                        vname,
                        lean_ty(ty),
                        decode_expr
                    )
                    .unwrap();
                    env.push(HighVal {
                        expr: vname,
                        ty,
                        is_atom: true,
                        origin,
                        flag_def: None,
                        rodata_origin: None,
                        scaled_index: None,
                    });
                } else {
                    writeln!(
                        ops_buf,
                        "{}let _ ← MProg.load {} {}",
                        indent,
                        addr_expr,
                        fmt_mem_width(*width)
                    )
                    .unwrap();
                    env.push(HighVal {
                        expr: if *out64 { "0#64".into() } else { "0#32".into() },
                        ty,
                        is_atom: true,
                        origin: ValOrigin::Other,
                        flag_def: None,
                        rodata_origin: None,
                        scaled_index: None,
                    });
                }
            }
            Op::LoadD { addr } => {
                let id = env.len();
                let addr_expr = coerce_as64(lookup_high(env, *addr)?);
                let bs_name = format!("bs{}", id);
                let vname = format!("v{}", id);
                if analysis.live[id] {
                    writeln!(ops_buf, "{}let {} ← MProg.load {} .X64", indent, bs_name, addr_expr)
                        .unwrap();
                    writeln!(
                        ops_buf,
                        "{}let {} : BitVec 128 := (Arm64.word64OfBytesLE {} 0).zeroExtend 128",
                        indent, vname, bs_name
                    )
                    .unwrap();
                    env.push(HighVal {
                        expr: vname,
                        ty: ParamTy::V128,
                        is_atom: true,
                        origin: ValOrigin::Other,
                        flag_def: None,
                        rodata_origin: None,
                        scaled_index: None,
                    });
                } else {
                    writeln!(ops_buf, "{}let _ ← MProg.load {} .X64", indent, addr_expr).unwrap();
                    env.push(HighVal {
                        expr: "0#128".into(),
                        ty: ParamTy::V128,
                        is_atom: true,
                        origin: ValOrigin::Other,
                        flag_def: None,
                        rodata_origin: None,
                        scaled_index: None,
                    });
                }
            }
            Op::LoadQ { addr } => {
                let id = env.len();
                let addr_expr = coerce_as64(lookup_high(env, *addr)?);
                let bs_name = format!("bs{}", id);
                let vname = format!("v{}", id);
                if analysis.live[id] {
                    writeln!(ops_buf, "{}let {} ← MProg.load16 {}", indent, bs_name, addr_expr)
                        .unwrap();
                    writeln!(
                        ops_buf,
                        "{}let {} : BitVec 128 := Arm64.word128OfBytesLE {} 0",
                        indent, vname, bs_name
                    )
                    .unwrap();
                    env.push(HighVal {
                        expr: vname,
                        ty: ParamTy::V128,
                        is_atom: true,
                        origin: ValOrigin::Other,
                        flag_def: None,
                        rodata_origin: None,
                        scaled_index: None,
                    });
                } else {
                    writeln!(ops_buf, "{}let _ ← MProg.load16 {}", indent, addr_expr).unwrap();
                    env.push(HighVal {
                        expr: "0#128".into(),
                        ty: ParamTy::V128,
                        is_atom: true,
                        origin: ValOrigin::Other,
                        flag_def: None,
                        rodata_origin: None,
                        scaled_index: None,
                    });
                }
            }
            Op::LoadPair64 { addr } => {
                let id = env.len();
                let addr_expr = coerce_as64(lookup_high(env, *addr)?);
                let lo_name = format!("v{}", id);
                let hi_name = format!("v{}", id + 1);
                if analysis.live[id] || analysis.live[id + 1] {
                    let bs_name = format!("bs{}", id);
                    writeln!(ops_buf, "{}let {} ← MProg.load16 {}", indent, bs_name, addr_expr)
                        .unwrap();
                    if analysis.live[id] {
                        writeln!(
                            ops_buf,
                            "{}let {} : BitVec 64 := Arm64.word64OfBytesLE ({}.take 8) 0",
                            indent, lo_name, bs_name
                        )
                        .unwrap();
                    }
                    if analysis.live[id + 1] {
                        writeln!(
                            ops_buf,
                            "{}let {} : BitVec 64 := Arm64.word64OfBytesLE ({}.drop 8) 0",
                            indent, hi_name, bs_name
                        )
                        .unwrap();
                    }
                } else {
                    writeln!(ops_buf, "{}let _ ← MProg.load16 {}", indent, addr_expr).unwrap();
                }
                env.push(HighVal {
                    expr: if analysis.live[id] { lo_name } else { "0#64".into() },
                    ty: ParamTy::I64,
                    is_atom: true,
                    origin: ValOrigin::Other,
                    flag_def: None,
                    rodata_origin: None,
                    scaled_index: None,
                });
                env.push(HighVal {
                    expr: if analysis.live[id + 1] {
                        hi_name
                    } else {
                        "0#64".into()
                    },
                    ty: ParamTy::I64,
                    is_atom: true,
                    origin: ValOrigin::Other,
                    flag_def: None,
                    rodata_origin: None,
                    scaled_index: None,
                });
            }
            Op::LoadPairQ { addr } => {
                let id = env.len();
                let addr_expr = coerce_as64(lookup_high(env, *addr)?);
                let lo_name = format!("v{}", id);
                let hi_name = format!("v{}", id + 1);
                if analysis.live[id] || analysis.live[id + 1] {
                    let bs_name = format!("bs{}", id);
                    writeln!(ops_buf, "{}let {} ← MProg.load32 {}", indent, bs_name, addr_expr)
                        .unwrap();
                    if analysis.live[id] {
                        writeln!(
                            ops_buf,
                            "{}let {} : BitVec 128 := Arm64.word128OfBytesLE ({}.take 16) 0",
                            indent, lo_name, bs_name
                        )
                        .unwrap();
                    }
                    if analysis.live[id + 1] {
                        writeln!(
                            ops_buf,
                            "{}let {} : BitVec 128 := Arm64.word128OfBytesLE ({}.drop 16) 0",
                            indent, hi_name, bs_name
                        )
                        .unwrap();
                    }
                } else {
                    writeln!(ops_buf, "{}let _ ← MProg.load32 {}", indent, addr_expr).unwrap();
                }
                env.push(HighVal {
                    expr: if analysis.live[id] {
                        lo_name
                    } else {
                        "0#128".into()
                    },
                    ty: ParamTy::V128,
                    is_atom: true,
                    origin: ValOrigin::Other,
                    flag_def: None,
                    rodata_origin: None,
                    scaled_index: None,
                });
                env.push(HighVal {
                    expr: if analysis.live[id + 1] {
                        hi_name
                    } else {
                        "0#128".into()
                    },
                    ty: ParamTy::V128,
                    is_atom: true,
                    origin: ValOrigin::Other,
                    flag_def: None,
                    rodata_origin: None,
                    scaled_index: None,
                });
            }
            Op::LoadVecN { q, n, addr } => {
                let id = env.len();
                let addr_expr = coerce_as64(lookup_high(env, *addr)?);
                let step = if *q { 16 } else { 8 };
                let total = n * step;
                let any_live = (0..*n).any(|k| analysis.live[id + k]);
                if any_live {
                    let bs_name = format!("bs{}", id);
                    writeln!(
                        ops_buf,
                        "{}let {} ← MProg.loadN {} {}",
                        indent, bs_name, addr_expr, total
                    )
                    .unwrap();
                    for k in 0..*n {
                        if analysis.live[id + k] {
                            let vname = format!("v{}", id + k);
                            if *q {
                                writeln!(
                                    ops_buf,
                                    "{}let {} : BitVec 128 := Arm64.word128OfBytesLE {} {}",
                                    indent,
                                    vname,
                                    bs_name,
                                    k * 16
                                )
                                .unwrap();
                            } else {
                                writeln!(
                                    ops_buf,
                                    "{}let {} : BitVec 128 := (Arm64.word64OfBytesLE {} {}).zeroExtend 128",
                                    indent,
                                    vname,
                                    bs_name,
                                    k * 8
                                )
                                .unwrap();
                            }
                        }
                    }
                } else {
                    writeln!(
                        ops_buf,
                        "{}let _ ← MProg.loadN {} {}",
                        indent, addr_expr, total
                    )
                    .unwrap();
                }
                for k in 0..*n {
                    env.push(HighVal {
                        expr: if analysis.live[id + k] {
                            format!("v{}", id + k)
                        } else {
                            "0#128".into()
                        },
                        ty: ParamTy::V128,
                        is_atom: true,
                        origin: ValOrigin::Other,
                        flag_def: None,
                        rodata_origin: None,
                        scaled_index: None,
                    });
                }
            }
            Op::Store { width, addr, val } => {
                let addr_v = lookup_high(env, *addr)?.clone();
                let val_v = lookup_high(env, *val)?.clone();
                if let Some((base_expr, fm)) = resolve_lens(env, &addr_v, *width) {
                    let lens = fm.lens_expr();
                    let v_expr = emit_store_lens_val(*width, &val_v);
                    writeln!(
                        ops_buf,
                        "{}VDec.Transfer.writeFieldM {} {} {}",
                        indent, lens, base_expr, v_expr
                    )
                    .unwrap();
                    used_lenses.push(UsedLens {
                        fm,
                        is_write: true,
                    });
                } else {
                    let addr_expr = coerce_as64(&addr_v);
                    let enc = emit_encode_store(*width, &val_v);
                    writeln!(ops_buf, "{}MProg.store {} {}", indent, addr_expr, enc).unwrap();
                }
            }
            Op::StoreD { addr, val } => {
                let addr_expr = coerce_as64(lookup_high(env, *addr)?);
                let v128 = coerce_as128(lookup_high(env, *val)?);
                writeln!(
                    ops_buf,
                    "{}MProg.store {} (Arm64.leBytes64 ({}.truncate 64))",
                    indent,
                    addr_expr,
                    dot_recv(&v128)
                )
                .unwrap();
            }
            Op::StoreQ { addr, val } => {
                let addr_expr = coerce_as64(lookup_high(env, *addr)?);
                let v128 = coerce_as128(lookup_high(env, *val)?);
                writeln!(
                    ops_buf,
                    "{}MProg.store {} (Arm64.leBytes128 {})",
                    indent, addr_expr, v128
                )
                .unwrap();
            }
            Op::StorePair64 { addr, val1, val2 } => {
                let addr_expr = coerce_as64(lookup_high(env, *addr)?);
                let v1 = coerce_as64(lookup_high(env, *val1)?);
                let v2 = coerce_as64(lookup_high(env, *val2)?);
                writeln!(
                    ops_buf,
                    "{}MProg.store {} (Arm64.leBytes64 {} ++ Arm64.leBytes64 {})",
                    indent, addr_expr, v1, v2
                )
                .unwrap();
            }
            Op::StorePairQ { addr, val1, val2 } => {
                let addr_expr = coerce_as64(lookup_high(env, *addr)?);
                let v1 = coerce_as128(lookup_high(env, *val1)?);
                let v2 = coerce_as128(lookup_high(env, *val2)?);
                writeln!(
                    ops_buf,
                    "{}MProg.store {} (Arm64.leBytes128 {} ++ Arm64.leBytes128 {})",
                    indent, addr_expr, v1, v2
                )
                .unwrap();
            }
            Op::StoreVecN { q, addr, vals } => {
                let addr_expr = coerce_as64(lookup_high(env, *addr)?);
                let mut val_items = Vec::with_capacity(vals.len());
                for &vdb in vals {
                    val_items.push(fmt_high_val_ctor(lookup_high(env, vdb)?));
                }
                writeln!(
                    ops_buf,
                    "{}MProg.store {} (encodeVecN {} [{}])",
                    indent,
                    addr_expr,
                    q,
                    val_items.join(", ")
                )
                .unwrap();
            }
            Op::LoadAtomic { width, out64, addr } => {
                let id = env.len();
                let addr_expr = coerce_as64(lookup_high(env, *addr)?);
                let ty = if *out64 { ParamTy::I64 } else { ParamTy::I32 };
                let vname = format!("v{}", id);
                if analysis.live[id] {
                    let bs_name = format!("bs{}", id);
                    writeln!(
                        ops_buf,
                        "{}let {} ← MProg.loadAtomic {} {}",
                        indent,
                        bs_name,
                        addr_expr,
                        fmt_mem_width(*width)
                    )
                    .unwrap();
                    let (_, dec) = crate::pure_emit::emit_decode_load(*width, false, *out64, &bs_name);
                    writeln!(
                        ops_buf,
                        "{}let {} : {} := {}",
                        indent,
                        vname,
                        lean_ty(ty),
                        dec
                    )
                    .unwrap();
                    env.push(HighVal {
                        expr: vname,
                        ty,
                        is_atom: true,
                        origin: ValOrigin::Other,
                        flag_def: None,
                        rodata_origin: None,
                        scaled_index: None,
                    });
                } else {
                    writeln!(
                        ops_buf,
                        "{}let _ ← MProg.loadAtomic {} {}",
                        indent,
                        addr_expr,
                        fmt_mem_width(*width)
                    )
                    .unwrap();
                    env.push(HighVal {
                        expr: if *out64 { "0#64".into() } else { "0#32".into() },
                        ty,
                        is_atom: true,
                        origin: ValOrigin::Other,
                        flag_def: None,
                        rodata_origin: None,
                        scaled_index: None,
                    });
                }
            }
            Op::StoreAtomic { width, addr, val } => {
                let addr_expr = coerce_as64(lookup_high(env, *addr)?);
                let val_v = lookup_high(env, *val)?.clone();
                let enc = emit_encode_store(*width, &val_v);
                writeln!(
                    ops_buf,
                    "{}MProg.storeAtomic {} {} {}",
                    indent,
                    addr_expr,
                    fmt_mem_width(*width),
                    enc
                )
                .unwrap();
            }
            Op::AtomicRmw {
                op,
                width,
                out64,
                addr,
                val,
            } => {
                let id = env.len();
                let addr_expr = coerce_as64(lookup_high(env, *addr)?);
                let val_expr = coerce_as64(lookup_high(env, *val)?);
                let ty = if *out64 { ParamTy::I64 } else { ParamTy::I32 };
                let vname = format!("v{}", id);
                if analysis.live[id] {
                    let bs_name = format!("bs{}", id);
                    writeln!(
                        ops_buf,
                        "{}let {} ← MProg.atomicRmw {} {} {} {}",
                        indent,
                        bs_name,
                        fmt_atomic_op(*op),
                        fmt_mem_width(*width),
                        addr_expr,
                        val_expr
                    )
                    .unwrap();
                    let (_, dec) = crate::pure_emit::emit_decode_load(*width, false, *out64, &bs_name);
                    writeln!(
                        ops_buf,
                        "{}let {} : {} := {}",
                        indent,
                        vname,
                        lean_ty(ty),
                        dec
                    )
                    .unwrap();
                    env.push(HighVal {
                        expr: vname,
                        ty,
                        is_atom: true,
                        origin: ValOrigin::Other,
                        flag_def: None,
                        rodata_origin: None,
                        scaled_index: None,
                    });
                } else {
                    writeln!(
                        ops_buf,
                        "{}let _ ← MProg.atomicRmw {} {} {} {}",
                        indent,
                        fmt_atomic_op(*op),
                        fmt_mem_width(*width),
                        addr_expr,
                        val_expr
                    )
                    .unwrap();
                    env.push(HighVal {
                        expr: if *out64 { "0#64".into() } else { "0#32".into() },
                        ty,
                        is_atom: true,
                        origin: ValOrigin::Other,
                        flag_def: None,
                        rodata_origin: None,
                        scaled_index: None,
                    });
                }
            }
            Op::Cas {
                width,
                out64,
                addr,
                cmp,
                new_val,
            } => {
                let id = env.len();
                let addr_expr = coerce_as64(lookup_high(env, *addr)?);
                let cmp_expr = coerce_as64(lookup_high(env, *cmp)?);
                let new_expr = coerce_as64(lookup_high(env, *new_val)?);
                let ty = if *out64 { ParamTy::I64 } else { ParamTy::I32 };
                let vname = format!("v{}", id);
                if analysis.live[id] {
                    let bs_name = format!("bs{}", id);
                    writeln!(
                        ops_buf,
                        "{}let {} ← MProg.cas {} {} {} {}",
                        indent,
                        bs_name,
                        fmt_mem_width(*width),
                        addr_expr,
                        cmp_expr,
                        new_expr
                    )
                    .unwrap();
                    let (_, dec) = crate::pure_emit::emit_decode_load(*width, false, *out64, &bs_name);
                    writeln!(
                        ops_buf,
                        "{}let {} : {} := {}",
                        indent,
                        vname,
                        lean_ty(ty),
                        dec
                    )
                    .unwrap();
                    env.push(HighVal {
                        expr: vname,
                        ty,
                        is_atom: true,
                        origin: ValOrigin::Other,
                        flag_def: None,
                        rodata_origin: None,
                        scaled_index: None,
                    });
                } else {
                    writeln!(
                        ops_buf,
                        "{}let _ ← MProg.cas {} {} {} {}",
                        indent,
                        fmt_mem_width(*width),
                        addr_expr,
                        cmp_expr,
                        new_expr
                    )
                    .unwrap();
                    env.push(HighVal {
                        expr: if *out64 { "0#64".into() } else { "0#32".into() },
                        ty,
                        is_atom: true,
                        origin: ValOrigin::Other,
                        flag_def: None,
                        rodata_origin: None,
                        scaled_index: None,
                    });
                }
            }
            Op::Stxr { width, addr, val } => {
                let id = env.len();
                let addr_expr = coerce_as64(lookup_high(env, *addr)?);
                let val_v = lookup_high(env, *val)?.clone();
                let enc = emit_encode_store(*width, &val_v);
                let vname = format!("v{}", id);
                if analysis.live[id] {
                    writeln!(
                        ops_buf,
                        "{}let {} ← MProg.stxr {} {} {}",
                        indent,
                        vname,
                        fmt_mem_width(*width),
                        addr_expr,
                        enc
                    )
                    .unwrap();
                    env.push(HighVal {
                        expr: vname,
                        ty: ParamTy::I32,
                        is_atom: true,
                        origin: ValOrigin::Other,
                        flag_def: None,
                        rodata_origin: None,
                        scaled_index: None,
                    });
                } else {
                    writeln!(
                        ops_buf,
                        "{}let _ ← MProg.stxr {} {} {}",
                        indent,
                        fmt_mem_width(*width),
                        addr_expr,
                        enc
                    )
                    .unwrap();
                    env.push(HighVal {
                        expr: "0#32".into(),
                        ty: ParamTy::I32,
                        is_atom: true,
                        origin: ValOrigin::Other,
                        flag_def: None,
                        rodata_origin: None,
                        scaled_index: None,
                    });
                }
            }
            Op::Call {
                sym,
                args,
                ret_count,
                vret_count: 0,
            } if typed_calls && *ret_count <= 2 => {
                let arg_vals = fmt_high_val_args(args, env)?;
                match *ret_count {
                    0 => {
                        writeln!(
                            ops_buf,
                            "{}let _ ← VDec.Extract.doCall0 {} {}",
                            indent, sym, arg_vals
                        )
                        .unwrap();
                    }
                    1 => {
                        let id = env.len();
                        let vname = format!("v{}", id);
                        if analysis.live[id] {
                            writeln!(
                                ops_buf,
                                "{}let {} ← VDec.Extract.doCall1 {} {}",
                                indent, vname, sym, arg_vals
                            )
                            .unwrap();
                        } else {
                            writeln!(
                                ops_buf,
                                "{}let _ ← VDec.Extract.doCall1 {} {}",
                                indent, sym, arg_vals
                            )
                            .unwrap();
                        }
                        env.push(HighVal {
                            expr: if analysis.live[id] {
                                vname
                            } else {
                                "0#64".into()
                            },
                            ty: ParamTy::I64,
                            is_atom: true,
                            origin: ValOrigin::Other,
                            flag_def: None,
                            rodata_origin: None,
                            scaled_index: None,
                        });
                    }
                    2 => {
                        let base_id = env.len();
                        let live0 = analysis.live[base_id];
                        let live1 = analysis.live[base_id + 1];
                        if live0 || live1 {
                            let rname = format!("_r{}", op_idx);
                            writeln!(
                                ops_buf,
                                "{}let {} ← VDec.Extract.doCall2 {} {}",
                                indent, rname, sym, arg_vals
                            )
                            .unwrap();
                            if live0 {
                                writeln!(
                                    ops_buf,
                                    "{}let v{} : BitVec 64 := {}.1",
                                    indent, base_id, rname
                                )
                                .unwrap();
                            }
                            if live1 {
                                writeln!(
                                    ops_buf,
                                    "{}let v{} : BitVec 64 := {}.2",
                                    indent,
                                    base_id + 1,
                                    rname
                                )
                                .unwrap();
                            }
                        } else {
                            writeln!(
                                ops_buf,
                                "{}let _ ← VDec.Extract.doCall2 {} {}",
                                indent, sym, arg_vals
                            )
                            .unwrap();
                        }
                        env.push(HighVal {
                            expr: if live0 {
                                format!("v{}", base_id)
                            } else {
                                "0#64".into()
                            },
                            ty: ParamTy::I64,
                            is_atom: true,
                            origin: ValOrigin::Other,
                            flag_def: None,
                            rodata_origin: None,
                            scaled_index: None,
                        });
                        env.push(HighVal {
                            expr: if live1 {
                                format!("v{}", base_id + 1)
                            } else {
                                "0#64".into()
                            },
                            ty: ParamTy::I64,
                            is_atom: true,
                            origin: ValOrigin::Other,
                            flag_def: None,
                            rodata_origin: None,
                            scaled_index: None,
                        });
                    }
                    _ => unreachable!(),
                }
            }
            Op::Call {
                sym: _,
                args,
                ret_count,
                ..
            }
            | Op::CallIndirect {
                target: _,
                args,
                ret_count,
                ..
            } => {
                let rv_name = format!("rv{}", op_idx);
                let arg_vals = fmt_high_val_args(args, env)?;
                let mut rest_buf = String::new();
                match op {
                    Op::Call { sym, .. } => {
                        writeln!(
                            rest_buf,
                            "{}let {} ← MProg.doCall {} {} {}",
                            indent, rv_name, sym, arg_vals, ret_count
                        )
                        .unwrap();
                    }
                    Op::CallIndirect {
                        target, is_sret, ..
                    } => {
                        let tgt_expr = coerce_as64(lookup_high(env, *target)?);
                        let call_fn = if *is_sret {
                            "MProg.doCallIndirectSret"
                        } else {
                            "MProg.doCallIndirect"
                        };
                        writeln!(
                            rest_buf,
                            "{}let {} ← {} {} {} {}",
                            indent, rv_name, call_fn, tgt_expr, arg_vals, ret_count
                        )
                        .unwrap();
                    }
                    _ => unreachable!(),
                }
                let pre_env_lean = fmt_high_lean_env_list(env);
                let base_id = env.len();
                let mut pat_elems = Vec::with_capacity(*ret_count);
                for r in 0..*ret_count {
                    let id = base_id + r;
                    let vname = format!("v{}", id);
                    if analysis.live[id] {
                        pat_elems.push(format!(".i64 {}", vname));
                    } else {
                        pat_elems.push(".i64 _".to_string());
                    }
                    env.push(HighVal {
                        expr: vname,
                        ty: ParamTy::I64,
                        is_atom: true,
                        origin: ValOrigin::Other,
                        flag_def: None,
                        rodata_origin: None,
                        scaled_index: None,
                    });
                }
                writeln!(rest_buf, "{}match {} with", indent, rv_name).unwrap();
                writeln!(rest_buf, "{}| [{}] => do", indent, pat_elems.join(", ")).unwrap();
                let inner_indent = format!("{}    ", indent);
                emit_monadic_high_ops_and_term(
                    &mut rest_buf,
                    &inner_indent,
                    fn_name,
                    bi,
                    blk,
                    op_idx + 1,
                    analysis,
                    env,
                    sym_expr,
                    ab_expr,
                    opts,
                    blk_param_structs,
                    used_lenses,
                    typed_calls,
                    emit_term,
                )?;
                let rem_k = op_idx + 1;
                let term_cont = fmt_monadic_fallback_term_cont(fn_name, blk, sym_expr, ab_expr);
                if rem_k == blk.ops.len() {
                    writeln!(
                        rest_buf,
                        "{}| _ => ({}) ({}.reverse ++ {})",
                        indent, term_cont, rv_name, pre_env_lean
                    )
                    .unwrap();
                } else {
                    writeln!(
                        rest_buf,
                        "{}| _ => (evalMonadicOps {} {} ({}_ir_{}.ops.drop {}) ({}.reverse ++ {})).bind ({})",
                        indent, sym_expr, ab_expr, fn_name, bi, rem_k, rv_name, pre_env_lean, term_cont
                    )
                    .unwrap();
                }
                s.push_str(&prune_dead_pure_lets(&ops_buf, &rest_buf));
                s.push_str(&rest_buf);
                return Ok(());
            }
        }
    }

    let mut tail_buf = String::new();
    emit_term(&mut tail_buf, indent, env)?;
    s.push_str(&prune_dead_pure_lets(&ops_buf, &tail_buf));
    s.push_str(&tail_buf);
    Ok(())
}

/// Emit a structured `VDec.Transfer.whileStepM` loop helper for a call-free natural loop in
/// Monadic HighIR.
#[allow(clippy::too_many_arguments)]
fn emit_monadic_high_loop_helper(
    s: &mut String,
    fn_name: &str,
    loop_suffix: &str,
    mb: &MultiBlockLoopPlan,
    ir: &IrFn,
    plan: &crate::monadic_emit::MonadicPlan,
    opts: &HighEmitOptions<'_>,
    per_blk_structs: &[BTreeMap<usize, String>],
) -> Result<()> {
    let h = mb.header;
    let hblk = &ir.blocks[h];
    let split = analyze_loop_ctx_split(ir, mb, false);
    let ctx_ty_name = format!("{}MonadicHighLoop{}Ctx", fn_name, loop_suffix);
    let st_ty_name = format!("{}MonadicHighLoop{}State", fn_name, loop_suffix);
    if let Some(sp) = &split {
        sp.emit_structs(s, &ctx_ty_name, &st_ty_name, hblk, false);
    }
    let state_ty = if split.is_some() {
        st_ty_name.clone()
    } else {
        loop_state_tuple_type(&hblk.params, false)
    };
    let res_ty = match &mb.exit_kind {
        LoopExitKind::RetDirect { .. } => "List Val".to_string(),
        LoopExitKind::SingleExitBlock(e) => loop_state_tuple_type(&ir.blocks[*e].params, false),
        LoopExitKind::MultiExit {
            has_ret,
            exit_blocks,
        } => {
            let exit_ty_name = format!("{}MonadicHighLoop{}Exit", fn_name, loop_suffix);
            writeln!(s, "inductive {} where", exit_ty_name).unwrap();
            if *has_ret {
                writeln!(s, "  | ret (v : List Val)").unwrap();
            }
            for &e in exit_blocks {
                writeln!(
                    s,
                    "  | exit{} (st : {})",
                    e,
                    loop_state_tuple_type(&ir.blocks[e].params, false)
                )
                .unwrap();
            }
            writeln!(s).unwrap();
            exit_ty_name
        }
    };
    let step_ret_ty = format!("MProg (VDec.High.LoopStep ({}) ({}))", state_ty, res_ty);

    let mut ctx_binders = Vec::new();
    let mut ctx_args = Vec::new();
    if plan.pass_sym {
        ctx_binders.push("(symAddr : SymId → BitVec 64)".to_string());
        ctx_args.push("symAddr".to_string());
    }
    if plan.pass_alloca {
        ctx_binders.push("(allocaBase : AllocaId → BitVec 64)".to_string());
        ctx_args.push("allocaBase".to_string());
    }
    let ctx_bind_str = if ctx_binders.is_empty() {
        String::new()
    } else {
        format!("{} ", ctx_binders.join(" "))
    };
    let sym_expr = if plan.pass_sym {
        "symAddr"
    } else {
        "(fun _ => 0#64)"
    };
    let ab_expr = if plan.pass_alloca {
        "allocaBase"
    } else {
        "(fun _ => 0#64)"
    };

    for &bi in &mb.internal_rev_topo {
        let blk = &ir.blocks[bi];
        let analysis = analyze_block_with_mode(blk, true);
        let calls_internal = match &blk.term {
            Term::Jump { target, .. } => *target != h && mb.body.contains(target),
            Term::CondBr { t_bid, f_bid, .. } => {
                (*t_bid != h && mb.body.contains(t_bid))
                    || (*f_bid != h && mb.body.contains(f_bid))
            }
            Term::Switch { cases, .. } => cases
                .iter()
                .any(|&(_, tgt, _)| tgt != h && mb.body.contains(&tgt)),
            _ => false,
        };
        let uses_sym = monadic_block_uses_sym_directly(blk, &analysis.live) || calls_internal;
        let uses_alloca =
            monadic_block_uses_alloca_directly(blk, &analysis.live) || calls_internal;

        let mut binders = Vec::new();
        if plan.pass_sym {
            binders.push(format!(
                "({} : SymId → BitVec 64)",
                if uses_sym { "symAddr" } else { "_symAddr" }
            ));
        }
        if plan.pass_alloca {
            binders.push(format!(
                "({} : AllocaId → BitVec 64)",
                if uses_alloca {
                    "allocaBase"
                } else {
                    "_allocaBase"
                }
            ));
        }
        let mut env: Vec<HighVal> = Vec::with_capacity(analysis.live.len());
        let mut param_binders = Vec::new();
        for (pi, &ty) in blk.params.iter().enumerate() {
            if let Some(hi) = split.as_ref().and_then(|sp| sp.inv_header_for(bi, pi)) {
                env.push(HighVal {
                    expr: format!("ctx.p{}", hi),
                    ty,
                    is_atom: true,
                    origin: ValOrigin::Param(pi),
                    flag_def: None,
                    rodata_origin: None,
                    scaled_index: None,
                });
            } else {
                let pname = if analysis.live[pi] {
                    format!("p{}", pi)
                } else {
                    format!("_p{}", pi)
                };
                param_binders.push(format!("({} : {})", pname, lean_ty(ty)));
                env.push(HighVal {
                    expr: pname,
                    ty,
                    is_atom: true,
                    origin: ValOrigin::Param(pi),
                    flag_def: None,
                    rodata_origin: None,
                    scaled_index: None,
                });
            }
        }

        let fmt_edge = |target: usize, args: &[usize], env: &[HighVal]| -> Result<String> {
            if target == h {
                if let Some(sp) = &split {
                    let vals: Vec<String> = sp
                        .mut_params
                        .iter()
                        .map(|&hj| Ok(coerce_to(lookup_high(env, args[hj])?, hblk.params[hj])))
                        .collect::<Result<Vec<_>>>()?;
                    Ok(format!("pure (.cont {})", LoopCtxSplit::fmt_state_ctor(&vals)))
                } else {
                    let vals: Vec<String> = args
                        .iter()
                        .zip(hblk.params.iter())
                        .map(|(&db, &ty)| Ok(coerce_to(lookup_high(env, db)?, ty)))
                        .collect::<Result<Vec<_>>>()?;
                    Ok(format!("pure (.cont {})", fmt_tuple_pat(&vals)))
                }
            } else if mb.body.contains(&target) {
                let mut parts = ctx_args.clone();
                if split.is_some() {
                    parts.push("ctx".to_string());
                }
                for (pi, (&db, &ty)) in
                    args.iter().zip(ir.blocks[target].params.iter()).enumerate()
                {
                    if split
                        .as_ref()
                        .and_then(|sp| sp.inv_header_for(target, pi))
                        .is_some()
                    {
                        continue;
                    }
                    parts.push(coerce_to(lookup_high(env, db)?, ty));
                }
                Ok(fmt_app(
                    &format!("{}MonadicHighLoop{}Blk{}", fn_name, loop_suffix, target),
                    &parts,
                ))
            } else {
                match &mb.exit_kind {
                    LoopExitKind::RetDirect { .. } => {
                        let eblk = &ir.blocks[target];
                        let Term::Ret(ret_dbs) = &eblk.term else {
                            bail!("expected trivial Ret exit block {}", target);
                        };
                        let k = eblk.params.len();
                        let mapped: Vec<usize> =
                            ret_dbs.iter().map(|&db| args[k - 1 - db]).collect();
                        let rv = fmt_high_val_args(&mapped, env)?;
                        Ok(format!("pure (.done {})", rv))
                    }
                    LoopExitKind::SingleExitBlock(_) => {
                        let vals: Vec<String> = args
                            .iter()
                            .zip(ir.blocks[target].params.iter())
                            .map(|(&db, &ty)| Ok(coerce_to(lookup_high(env, db)?, ty)))
                            .collect::<Result<Vec<_>>>()?;
                        Ok(format!("pure (.done {})", fmt_tuple_pat(&vals)))
                    }
                    LoopExitKind::MultiExit { .. } => {
                        let vals: Vec<String> = args
                            .iter()
                            .zip(ir.blocks[target].params.iter())
                            .map(|(&db, &ty)| Ok(coerce_to(lookup_high(env, db)?, ty)))
                            .collect::<Result<Vec<_>>>()?;
                        Ok(format!(
                            "pure (.done (.exit{} {}))",
                            target,
                            fmt_tuple_pat(&vals)
                        ))
                    }
                }
            }
        };

        let mut used_lenses = Vec::new();
        let mut body_buf = String::new();
        emit_monadic_high_ops_and_term(
            &mut body_buf,
            "  ",
            fn_name,
            bi,
            blk,
            0,
            &analysis,
            &mut env,
            sym_expr,
            ab_expr,
            opts,
            &per_blk_structs[bi],
            &mut used_lenses,
            true,
            &mut |out, indent, env| match &blk.term {
                Term::Ret(args) => {
                    let rv = fmt_high_val_args(args, env)?;
                    match &mb.exit_kind {
                        LoopExitKind::MultiExit { .. } => {
                            writeln!(out, "{}pure (.done (.ret {}))", indent, rv).unwrap();
                        }
                        _ => {
                            writeln!(out, "{}pure (.done {})", indent, rv).unwrap();
                        }
                    }
                    Ok(())
                }
                Term::Jump { target, args } => {
                    writeln!(out, "{}{}", indent, fmt_edge(*target, args, env)?).unwrap();
                    Ok(())
                }
                Term::CondBr {
                    cond,
                    t_bid,
                    t_args,
                    f_bid,
                    f_args,
                } => {
                    let cond_expr = emit_high_cond_expr(cond, env, false)?;
                    writeln!(out, "{}if {} then", indent, cond_expr).unwrap();
                    writeln!(out, "{}  {}", indent, fmt_edge(*t_bid, t_args, env)?).unwrap();
                    writeln!(out, "{}else", indent).unwrap();
                    writeln!(out, "{}  {}", indent, fmt_edge(*f_bid, f_args, env)?).unwrap();
                    Ok(())
                }
                Term::Switch { scrut, cases } => {
                    let scrut_expr = coerce_as64(lookup_high(env, *scrut)?);
                    writeln!(out, "{}match {} with", indent, scrut_expr).unwrap();
                    for (k, tgt, args) in cases {
                        writeln!(
                            out,
                            "{}| 0x{:x}#64 => {}",
                            indent,
                            k,
                            fmt_edge(*tgt, args, env)?
                        )
                        .unwrap();
                    }
                    writeln!(out, "{}| _ => MProg.fail", indent).unwrap();
                    Ok(())
                }
                Term::TailCall { .. }
                | Term::CallNoRet { .. }
                | Term::TailCallIndirect { .. } => {
                    bail!(
                        "--emit-high (monadic): tail call in structured whileStepM loop block {} is unsupported",
                        bi
                    );
                }
                Term::Unreachable => {
                    writeln!(out, "{}MProg.fail", indent).unwrap();
                    Ok(())
                }
            },
        )?;
        if split.is_some() {
            let uses_ctx = body_buf.contains("ctx");
            binders.push(format!(
                "({} : {})",
                if uses_ctx { "ctx" } else { "_ctx" },
                ctx_ty_name
            ));
        }
        binders.extend(param_binders);
        if binders.is_empty() {
            writeln!(
                s,
                "@[expose] def {}MonadicHighLoop{}Blk{} : {} := do",
                fn_name, loop_suffix, bi, step_ret_ty
            )
            .unwrap();
        } else {
            writeln!(
                s,
                "@[expose] def {}MonadicHighLoop{}Blk{} {} : {} := do",
                fn_name,
                loop_suffix,
                bi,
                binders.join(" "),
                step_ret_ty
            )
            .unwrap();
        }
        s.push_str(&body_buf);
        writeln!(s).unwrap();
    }

    if let Some(sp) = &split {
        let mut hdr_call_args = ctx_args.clone();
        hdr_call_args.push("ctx".to_string());
        hdr_call_args.extend(sp.fmt_state_projs("st", false));
        writeln!(
            s,
            "/-- Structured `VDec.Transfer.whileStepMCtx` loop step for natural loop at header {} ({} blocks, {} invariant / {} mutable fields). -/",
            h,
            mb.body.len(),
            sp.inv_params.len(),
            sp.mut_params.len()
        )
        .unwrap();
        writeln!(
            s,
            "@[expose] def {}MonadicHighLoop{}Step {}(ctx : {}) (st : {}) : {} :=",
            fn_name, loop_suffix, ctx_bind_str, ctx_ty_name, state_ty, step_ret_ty
        )
        .unwrap();
        writeln!(
            s,
            "  {}\n",
            fmt_app(
                &format!("{}MonadicHighLoop{}Blk{}", fn_name, loop_suffix, h),
                &hdr_call_args
            )
        )
        .unwrap();

        let step_app = fmt_app(
            &format!("{}MonadicHighLoop{}Step", fn_name, loop_suffix),
            &ctx_args,
        );
        writeln!(
            s,
            "@[expose] def {}MonadicHighLoop{} {}(ctx : {}) (fuel : Nat) (init : {}) : MProg ({}) :=",
            fn_name, loop_suffix, ctx_bind_str, ctx_ty_name, state_ty, res_ty
        )
        .unwrap();
        writeln!(
            s,
            "  VDec.Transfer.whileStepMCtx ctx ({}) fuel init\n",
            step_app
        )
        .unwrap();
    } else {
        let st_names: Vec<String> = (0..hblk.params.len()).map(|pi| format!("s{}", pi)).collect();
        let st_pat = fmt_tuple_pat(&st_names);
        let mut hdr_call_args = ctx_args.clone();
        hdr_call_args.extend(st_names.iter().cloned());

        writeln!(
            s,
            "/-- Structured `VDec.Transfer.whileStepM` loop step for natural loop at header {} ({} blocks). -/",
            h,
            mb.body.len()
        )
        .unwrap();
        writeln!(
            s,
            "@[expose] def {}MonadicHighLoop{}Step {}: ({}) → {}",
            fn_name, loop_suffix, ctx_bind_str, state_ty, step_ret_ty
        )
        .unwrap();
        writeln!(
            s,
            "  | {} => {}\n",
            st_pat,
            fmt_app(
                &format!("{}MonadicHighLoop{}Blk{}", fn_name, loop_suffix, h),
                &hdr_call_args
            )
        )
        .unwrap();

        let step_app = fmt_app(
            &format!("{}MonadicHighLoop{}Step", fn_name, loop_suffix),
            &ctx_args,
        );
        writeln!(
            s,
            "@[expose] def {}MonadicHighLoop{} {}(fuel : Nat) (init : {}) : MProg ({}) :=",
            fn_name, loop_suffix, ctx_bind_str, state_ty, res_ty
        )
        .unwrap();
        writeln!(s, "  VDec.Transfer.whileStepM ({}) fuel init\n", step_app).unwrap();
    }
    Ok(())
}

/// Emit `private theorem <fn>EvalMonadicFuel_mono`: fuel monotonicity of `evalMonadicFuel <fn>IR`
/// under `VDec.Extract.MProgTypedRefines`.
fn emit_eval_monadic_fuel_mono(s: &mut String, fn_name: &str) {
    writeln!(
        s,
        r#"private theorem {fn_name}EvalMonadicFuel_mono {{symAddr : SymId → BitVec 64}}
    {{allocaBase : AllocaId → BitVec 64}} {{f1 f2 : Nat}} {{bid : BlockId}} {{args : List Val}}
    (hle : f1 ≤ f2) :
    VDec.Extract.MProgTypedRefines
      (evalMonadicFuel {fn_name}IR symAddr allocaBase f1 bid args)
      (evalMonadicFuel {fn_name}IR symAddr allocaBase f2 bid args) := by
  induction f1 generalizing f2 bid args with
  | zero => exact .fail_left _
  | succ f1 ih =>
      cases f2 with
      | zero => omega
      | succ f2 =>
          have hle' : f1 ≤ f2 := Nat.le_of_succ_le_succ hle
          rw [evalMonadicFuel_succ, evalMonadicFuel_succ]
          cases {fn_name}IR.blocks[bid]? with
          | none => exact .refl _
          | some blk =>
              dsimp only
              refine VDec.Extract.MProgTypedRefines.bind_congr (.refl _) fun env => ?_
              cases blk.term with
              | ret _ => exact .refl _
              | jump _ _ => exact ih hle'
              | condBr c _ _ _ _ =>
                  dsimp only
                  by_cases hc : evalCond env c = true <;> simp only [hc, ↓reduceIte] <;> exact ih hle'
              | switch scrut cases =>
                  dsimp only
                  cases lookupSwitch (envGet env scrut).as64 cases with
                  | none => exact .refl _
                  | some _ => exact ih hle'
              | tailCall _ _ => exact .refl _
              | tailCallIndirect _ _ vc vr => cases vc <;> cases vr <;> exact .refl _
              | callNoRet _ _ => exact .refl _
              | unreachable => exact .refl _
"#,
        fn_name = fn_name
    )
    .unwrap();
}

/// Emit `private theorem <fn>MonadicHighFuelBlk<bi>_mono`: fuel monotonicity of
/// `<fn>MonadicHighFuelBlk<bi>` under `VDec.Extract.MProgTypedRefines`.
fn emit_monadic_high_fuel_blk_mono(
    s: &mut String,
    fn_name: &str,
    bi: usize,
    ir: &IrFn,
    plan: &crate::monadic_emit::MonadicPlan,
) {
    let blk = &ir.blocks[bi];
    let mut binders = Vec::new();
    let mut ctx_args = Vec::new();
    if plan.pass_sym {
        binders.push("{symAddr : SymId → BitVec 64}".to_string());
        ctx_args.push("symAddr".to_string());
    }
    if plan.pass_alloca {
        binders.push("{allocaBase : AllocaId → BitVec 64}".to_string());
        ctx_args.push("allocaBase".to_string());
    }
    binders.push("{f1 f2 : Nat}".to_string());
    let mut pargs = Vec::with_capacity(blk.params.len());
    for (pi, &ty) in blk.params.iter().enumerate() {
        let nm = format!("p{}", pi);
        binders.push(format!("{{{} : {}}}", nm, lean_ty(ty)));
        pargs.push(nm);
    }
    binders.push("(hle : f1 ≤ f2)".to_string());

    let mut lhs_args = ctx_args.clone();
    lhs_args.push("f1".to_string());
    lhs_args.extend(pargs.iter().cloned());
    let mut rhs_args = ctx_args;
    rhs_args.push("f2".to_string());
    rhs_args.extend(pargs);

    let sym_e = if plan.pass_sym {
        "symAddr"
    } else {
        "(fun _ => 0#64)"
    };
    let ab_e = if plan.pass_alloca {
        "allocaBase"
    } else {
        "(fun _ => 0#64)"
    };

    writeln!(
        s,
        "private theorem {}MonadicHighFuelBlk{}_mono {} :",
        fn_name,
        bi,
        binders.join(" ")
    )
    .unwrap();
    writeln!(s, "    VDec.Extract.MProgTypedRefines").unwrap();
    writeln!(
        s,
        "      ({}MonadicHighFuelBlk{} {})",
        fn_name,
        bi,
        lhs_args.join(" ")
    )
    .unwrap();
    writeln!(
        s,
        "      ({}MonadicHighFuelBlk{} {}) := by",
        fn_name,
        bi,
        rhs_args.join(" ")
    )
    .unwrap();
    writeln!(
        s,
        "  rw [{}MonadicHighFuelBlk{}_eq, {}MonadicHighFuelBlk{}_eq,",
        fn_name, bi, fn_name, bi
    )
    .unwrap();
    writeln!(
        s,
        "      ← {}MonadicFuelBlk{}_eq {} {},",
        fn_name, bi, sym_e, ab_e
    )
    .unwrap();
    writeln!(
        s,
        "      ← {}MonadicFuelBlk{}_eq {} {}]",
        fn_name, bi, sym_e, ab_e
    )
    .unwrap();
    writeln!(s, "  exact {}EvalMonadicFuel_mono hle\n", fn_name).unwrap();
}

/// Emit kernel-checked per-block `_step_refines` lemmas and the public
/// `<fn>MonadicHighLoop<suffix>_refines_blk<H>` bridge theorem connecting
/// `<fn>MonadicHighLoop<suffix>` (`VDec.Transfer.whileStepM`) to `<fn>MonadicHighFuelBlk<H>`
/// under `VDec.Extract.MProgTypedRefines` (supporting both call-free and call-containing loops).
#[allow(clippy::too_many_arguments)]
fn emit_monadic_high_loop_refines(
    s: &mut String,
    fn_name: &str,
    loop_suffix: &str,
    mb: &MultiBlockLoopPlan,
    ir: &IrFn,
    plan: &crate::monadic_emit::MonadicPlan,
    blk_scc_idx: &[Option<usize>],
    rhs_typed_calls: bool,
) -> Result<()> {
    let h = mb.header;
    let hblk = &ir.blocks[h];
    let n_hdr = hblk.params.len();
    let split = analyze_loop_ctx_split(ir, mb, false);
    let ctx_ty_name = format!("{}MonadicHighLoop{}Ctx", fn_name, loop_suffix);
    let st_ty_name = format!("{}MonadicHighLoop{}State", fn_name, loop_suffix);
    let state_ty = if split.is_some() {
        st_ty_name.clone()
    } else {
        loop_state_tuple_type(&hblk.params, false)
    };
    let (exit_fuel, is_ret_direct) = match &mb.exit_kind {
        LoopExitKind::RetDirect { exit_fuel } => (*exit_fuel, true),
        LoopExitKind::SingleExitBlock(_) => (0, false),
        LoopExitKind::MultiExit { .. } => (0, false),
    };

    let mut ctx_binders = Vec::new();
    let mut ctx_args = Vec::new();
    if plan.pass_sym {
        ctx_binders.push("(symAddr : SymId → BitVec 64)".to_string());
        ctx_args.push("symAddr".to_string());
    }
    if plan.pass_alloca {
        ctx_binders.push("(allocaBase : AllocaId → BitVec 64)".to_string());
        ctx_args.push("allocaBase".to_string());
    }
    let ctx_bind_str = if ctx_binders.is_empty() {
        String::new()
    } else {
        format!("{} ", ctx_binders.join(" "))
    };
    let ctx_arg_str = if ctx_args.is_empty() {
        String::new()
    } else {
        format!("{} ", ctx_args.join(" "))
    };

    let fmt_hdr_fuel_call = |fuel_expr: &str, st_var: &str| -> String {
        let mut parts = ctx_args.clone();
        parts.push(fuel_expr.to_string());
        if let Some(sp) = &split {
            parts.extend(sp.fmt_hdr_args_from_ctx_state(hblk, "ctx", st_var, false));
        } else {
            parts.extend(fmt_tuple_projs(st_var, n_hdr));
        }
        fmt_app(&format!("{}MonadicHighFuelBlk{}", fn_name, h), &parts)
    };

    let fmt_exit_cont = |fuel_var: &str| -> String {
        match &mb.exit_kind {
            LoopExitKind::RetDirect { .. } => "fun r => MProg.ret r".to_string(),
            LoopExitKind::SingleExitBlock(e) => {
                let ne = ir.blocks[*e].params.len();
                let mut parts = ctx_args.clone();
                parts.push(fuel_var.to_string());
                if ne == 0 {
                    format!(
                        "fun _ => {}",
                        fmt_app(&format!("{}MonadicHighFuelBlk{}", fn_name, e), &parts)
                    )
                } else {
                    let anames: Vec<String> = (0..ne).map(|i| format!("a{}", i)).collect();
                    parts.extend(anames.iter().cloned());
                    format!(
                        "fun {} => {}",
                        fmt_tuple_pat(&anames),
                        fmt_app(&format!("{}MonadicHighFuelBlk{}", fn_name, e), &parts)
                    )
                }
            }
            LoopExitKind::MultiExit {
                has_ret,
                exit_blocks,
            } => {
                let mut arms = Vec::new();
                if *has_ret {
                    arms.push("| .ret v => MProg.ret v".to_string());
                }
                for &e in exit_blocks {
                    let ne = ir.blocks[e].params.len();
                    let mut parts = ctx_args.clone();
                    parts.push(fuel_var.to_string());
                    if ne == 0 {
                        arms.push(format!(
                            "| .exit{} _ => {}",
                            e,
                            fmt_app(&format!("{}MonadicHighFuelBlk{}", fn_name, e), &parts)
                        ));
                    } else {
                        let anames: Vec<String> = (0..ne).map(|i| format!("a{}", i)).collect();
                        parts.extend(anames.iter().cloned());
                        arms.push(format!(
                            "| .exit{} {} => {}",
                            e,
                            fmt_tuple_pat(&anames),
                            fmt_app(&format!("{}MonadicHighFuelBlk{}", fn_name, e), &parts)
                        ));
                    }
                }
                format!("fun ex => match ex with {}", arms.join(" "))
            }
        }
    };

    let fmt_done_arm = |fuel_var: &str, r_var: &str| -> String {
        match &mb.exit_kind {
            LoopExitKind::RetDirect { .. } => format!("MProg.ret {}", r_var),
            LoopExitKind::SingleExitBlock(e) => {
                let ne = ir.blocks[*e].params.len();
                let mut parts = ctx_args.clone();
                parts.push(fuel_var.to_string());
                parts.extend(fmt_tuple_projs(r_var, ne));
                fmt_app(&format!("{}MonadicHighFuelBlk{}", fn_name, e), &parts)
            }
            LoopExitKind::MultiExit { .. } => format!("({}) {}", fmt_exit_cont(fuel_var), r_var),
        }
    };

    // 1. Emit per-block `_step_refines` lemmas in reverse topological order of the internal DAG.
    for &bi in &mb.internal_rev_topo {
        let blk = &ir.blocks[bi];
        let d = mb.dist[&bi];
        let fuel_add = d + exit_fuel;

        let mut pbinders = Vec::new();
        let mut loop_pargs = Vec::new();
        let mut fuel_pargs = Vec::new();
        for (pi, &ty) in blk.params.iter().enumerate() {
            if let Some(hi) = split.as_ref().and_then(|sp| sp.inv_header_for(bi, pi)) {
                fuel_pargs.push(format!("ctx.p{}", hi));
            } else {
                let nm = format!("p{}", pi);
                pbinders.push(format!("({} : {})", nm, lean_ty(ty)));
                loop_pargs.push(nm.clone());
                fuel_pargs.push(nm);
            }
        }
        let mut loop_blk_args = ctx_args.clone();
        if split.is_some() {
            loop_blk_args.push("ctx".to_string());
        }
        loop_blk_args.extend(loop_pargs.iter().cloned());
        let mut fuel_blk_args = ctx_args.clone();
        fuel_blk_args.push(format!("(rem + {})", fuel_add));
        fuel_blk_args.extend(fuel_pargs.iter().cloned());

        let hdr_le_rhs = if exit_fuel == 0 {
            "rem".to_string()
        } else {
            format!("rem + {}", exit_fuel)
        };
        let hdr_s_lam = if n_hdr == 0 { "_s'" } else { "s'" };
        let uses_h_ex_le = match &blk.term {
            Term::Jump { target, .. } => *target != h,
            Term::CondBr { t_bid, f_bid, .. } => *t_bid != h || *f_bid != h,
            Term::Switch { cases, .. } => cases.iter().any(|&(_, tgt, _)| tgt != h),
            _ => false,
        };
        let h_ex_le_name = if uses_h_ex_le { "h_ex_le" } else { "_h_ex_le" };
        let k_cont_binders = if is_ret_direct {
            format!(
                "(rem f_hdr : Nat) (h_hdr_le : f_hdr ≤ {})\n    (k_cont : ({}) → MProg (List Val))\n    (hk_cont : ∀ {} : {}, VDec.Extract.MProgTypedRefines (k_cont {}) ({}))",
                hdr_le_rhs,
                state_ty,
                hdr_s_lam,
                state_ty,
                hdr_s_lam,
                fmt_hdr_fuel_call("f_hdr", hdr_s_lam)
            )
        } else {
            format!(
                "(rem f_hdr f_ex : Nat) (h_hdr_le : f_hdr ≤ rem) ({} : f_ex ≤ rem)\n    (k_cont : ({}) → MProg (List Val))\n    (hk_cont : ∀ {} : {}, VDec.Extract.MProgTypedRefines (k_cont {}) ({}))",
                h_ex_le_name,
                state_ty,
                hdr_s_lam,
                state_ty,
                hdr_s_lam,
                fmt_hdr_fuel_call("f_hdr", hdr_s_lam)
            )
        };
        let done_pat = if matches!(
            &mb.exit_kind,
            LoopExitKind::SingleExitBlock(e) if ir.blocks[*e].params.is_empty()
        ) {
            "_r"
        } else {
            "r"
        };

        let loop_ctx_bind = if split.is_some() {
            format!("(ctx : {}) ", ctx_ty_name)
        } else {
            String::new()
        };
        let pb_sep = if pbinders.is_empty() { "" } else { " " };
        writeln!(
            s,
            "private theorem {}MonadicHighLoop{}Blk{}_step_refines {}{}{}{}{} :",
            fn_name,
            loop_suffix,
            bi,
            ctx_bind_str,
            loop_ctx_bind,
            k_cont_binders,
            pb_sep,
            pbinders.join(" ")
        )
        .unwrap();
        writeln!(s, "    VDec.Extract.MProgTypedRefines").unwrap();
        writeln!(
            s,
            "      (({}).bind fun",
            fmt_app(
                &format!("{}MonadicHighLoop{}Blk{}", fn_name, loop_suffix, bi),
                &loop_blk_args
            )
        )
        .unwrap();
        writeln!(s, "        | .cont s' => k_cont s'").unwrap();
        writeln!(
            s,
            "        | .done {} => {})",
            done_pat,
            fmt_done_arm("f_ex", done_pat)
        )
        .unwrap();
        writeln!(
            s,
            "      ({}) := by",
            fmt_app(&format!("{}MonadicHighFuelBlk{}", fn_name, bi), &fuel_blk_args)
        )
        .unwrap();

        if let Some(scc_idx) = blk_scc_idx[bi] {
            writeln!(s, "  dsimp only [{}MonadicHighFuelBlk{}]", fn_name, bi).unwrap();
            if fuel_add > 1 {
                writeln!(
                    s,
                    "  rw [show rem + {} = (rem + {}) + 1 from rfl, {}MonadicHighScc{}Run.eq_2]",
                    fuel_add,
                    fuel_add - 1,
                    fn_name,
                    scc_idx
                )
                .unwrap();
            } else {
                writeln!(s, "  rw [{}MonadicHighScc{}Run.eq_2]", fn_name, scc_idx).unwrap();
            }
            writeln!(
                s,
                "  dsimp only [{}MonadicHighLoop{}Blk{}, {}MonadicHighBlk{}Step]",
                fn_name, loop_suffix, bi, fn_name, bi
            )
            .unwrap();
        } else {
            if fuel_add > 1 {
                writeln!(
                    s,
                    "  rw [show rem + {} = (rem + {}) + 1 from rfl, {}MonadicHighFuelBlk{}.eq_2]",
                    fuel_add,
                    fuel_add - 1,
                    fn_name,
                    bi
                )
                .unwrap();
            } else {
                writeln!(s, "  rw [{}MonadicHighFuelBlk{}.eq_2]", fn_name, bi).unwrap();
            }
            writeln!(
                s,
                "  dsimp only [{}MonadicHighLoop{}Blk{}]",
                fn_name, loop_suffix, bi
            )
            .unwrap();
        }

        let effect_ops: Vec<&Op> = blk
            .ops
            .iter()
            .filter(|op| !matches!(op, Op::Pure(_, _)))
            .collect();
        if !effect_ops.is_empty() {
            writeln!(s, "  simp only [MProg.bind_eq]").unwrap();
            for op in effect_ops {
                match op {
                    Op::Call { ret_count: 0, .. } if !rhs_typed_calls => {
                        writeln!(s, "  rw [MProg.bind_assoc, MProg.doCall_bind]").unwrap();
                        writeln!(s, "  refine VDec.Extract.MProgTypedRefines.call0_match ?_")
                            .unwrap();
                    }
                    Op::Call { ret_count: 1, .. } if !rhs_typed_calls => {
                        writeln!(s, "  rw [MProg.bind_assoc, MProg.doCall_bind]").unwrap();
                        writeln!(
                            s,
                            "  refine VDec.Extract.MProgTypedRefines.call1_match fun _ => ?_"
                        )
                        .unwrap();
                    }
                    Op::Call { ret_count: 2, .. } if !rhs_typed_calls => {
                        writeln!(s, "  rw [MProg.bind_assoc, MProg.doCall_bind]").unwrap();
                        writeln!(
                            s,
                            "  refine VDec.Extract.MProgTypedRefines.call2_match fun _ _ => ?_"
                        )
                        .unwrap();
                        writeln!(s, "  try dsimp only").unwrap();
                    }
                    _ => {
                        writeln!(s, "  rw [MProg.bind_assoc]").unwrap();
                        writeln!(
                            s,
                            "  refine VDec.Extract.MProgTypedRefines.bind_congr (.refl _) fun _ => ?_"
                        )
                        .unwrap();
                    }
                }
            }
        }

        let emit_leaf_branch = |out: &mut String, indent: &str, target: usize| {
            if target == h {
                writeln!(out, "{}rw [MProg.pure_eq, MProg.ret_bind]", indent).unwrap();
                writeln!(
                    out,
                    "{}exact (hk_cont _).trans ({}MonadicHighFuelBlk{}_mono (by omega))",
                    indent, fn_name, h
                )
                .unwrap();
            } else if mb.body.contains(&target) {
                let slack = (d - 1) - mb.dist[&target];
                let rem_arg = if slack == 0 {
                    "rem".to_string()
                } else {
                    format!("(rem + {})", slack)
                };
                if slack > 0 {
                    writeln!(
                        out,
                        "{}rw [show rem + {} = (rem + {}) + {} from by omega]",
                        indent,
                        d - 1 + exit_fuel,
                        slack,
                        mb.dist[&target] + exit_fuel
                    )
                    .unwrap();
                }
                let ntgt = if let Some(sp) = &split {
                    sp.mut_param_count(ir, target)
                } else {
                    ir.blocks[target].params.len()
                };
                let wilds = if ntgt == 0 {
                    String::new()
                } else {
                    format!(" {}", vec!["_"; ntgt].join(" "))
                };
                let loop_ctx_arg = if split.is_some() { "ctx " } else { "" };
                if is_ret_direct {
                    writeln!(
                        out,
                        "{}exact {}MonadicHighLoop{}Blk{}_step_refines {}{}{} f_hdr (by omega) k_cont hk_cont{}",
                        indent, fn_name, loop_suffix, target, ctx_arg_str, loop_ctx_arg, rem_arg, wilds
                    )
                    .unwrap();
                } else {
                    writeln!(
                        out,
                        "{}exact {}MonadicHighLoop{}Blk{}_step_refines {}{}{} f_hdr f_ex (by omega) (by omega) k_cont hk_cont{}",
                        indent, fn_name, loop_suffix, target, ctx_arg_str, loop_ctx_arg, rem_arg, wilds
                    )
                    .unwrap();
                }
            } else if is_ret_direct {
                writeln!(out, "{}dsimp only [{}MonadicHighFuelBlk{}]", indent, fn_name, target)
                    .unwrap();
                writeln!(out, "{}simp only [MProg.pure_eq, MProg.ret_bind]", indent).unwrap();
                writeln!(out, "{}exact .refl _", indent).unwrap();
            } else {
                writeln!(out, "{}rw [MProg.pure_eq, MProg.ret_bind]", indent).unwrap();
                writeln!(
                    out,
                    "{}exact {}MonadicHighFuelBlk{}_mono (by omega)",
                    indent, fn_name, target
                )
                .unwrap();
            }
        };

        match &blk.term {
            Term::Jump { target, .. } => emit_leaf_branch(s, "  ", *target),
            Term::CondBr { t_bid, f_bid, .. } => {
                writeln!(
                    s,
                    "  refine (show ∀ {{p : Prop}} [Decidable p] {{α β : Type}} {{tL fL : MProg α}} {{k : α → MProg β}} {{tR fR : MProg β}}, VDec.Extract.MProgTypedRefines (tL.bind k) tR → VDec.Extract.MProgTypedRefines (fL.bind k) fR → VDec.Extract.MProgTypedRefines ((if p then tL else fL).bind k) (if p then tR else fR) from by intro p _ _ _ _ _ _ _ _ ht hf; by_cases h : p <;> simp only [h, ↓reduceIte] <;> assumption) ?_ ?_"
                )
                .unwrap();
                writeln!(s, "  ·").unwrap();
                emit_leaf_branch(s, "    ", *t_bid);
                writeln!(s, "  ·").unwrap();
                emit_leaf_branch(s, "    ", *f_bid);
            }
            Term::Switch { cases, .. } => {
                writeln!(s, "  split").unwrap();
                for &(_, tgt, _) in cases {
                    writeln!(s, "  ·").unwrap();
                    emit_leaf_branch(s, "    ", tgt);
                }
                writeln!(s, "  · rw [MProg.fail_bind]").unwrap();
                writeln!(s, "    exact .fail_left _").unwrap();
            }
            Term::Ret(_) => {
                writeln!(s, "  simp only [MProg.pure_eq, MProg.ret_bind]").unwrap();
                writeln!(s, "  exact .refl _").unwrap();
            }
            Term::Unreachable => {
                writeln!(s, "  rw [MProg.fail_bind]").unwrap();
                writeln!(s, "  exact .fail_left _").unwrap();
            }
            other => bail!(
                "--emit-high (monadic): unexpected terminator {:?} in whileStepM bridge",
                other
            ),
        }
        writeln!(s).unwrap();
    }

    // 2. Emit public `<fn>MonadicHighLoop<suffix>_refines_blk<H>`.
    let mut hdr_pbinders = Vec::new();
    let mut hdr_pargs = Vec::new();
    let mut rhs_hdr_args = Vec::with_capacity(n_hdr);
    for (pi, &ty) in hblk.params.iter().enumerate() {
        if let Some(hi) = split.as_ref().and_then(|sp| sp.inv_header_for(h, pi)) {
            rhs_hdr_args.push(format!("ctx.p{}", hi));
        } else {
            let nm = format!("p{}", pi);
            hdr_pbinders.push(format!("({} : {})", nm, lean_ty(ty)));
            hdr_pargs.push(nm.clone());
            rhs_hdr_args.push(nm);
        }
    }
    let init_pat = if split.is_some() {
        LoopCtxSplit::fmt_state_ctor(&hdr_pargs)
    } else {
        fmt_tuple_pat(&hdr_pargs)
    };
    let k = mb.max_step_fuel;
    let loop_app = if split.is_some() {
        let mut parts = ctx_args.clone();
        parts.push("ctx".to_string());
        fmt_app(&format!("{}MonadicHighLoop{}", fn_name, loop_suffix), &parts)
    } else {
        fmt_app(
            &format!("{}MonadicHighLoop{}", fn_name, loop_suffix),
            &ctx_args,
        )
    };
    let rhs_fuel_expr = if exit_fuel == 0 {
        format!("n * {} + fuel", k)
    } else {
        format!("n * {} + fuel + {}", k, exit_fuel)
    };
    let mut rhs_call_args = ctx_args.clone();
    rhs_call_args.push(format!("({})", rhs_fuel_expr));
    rhs_call_args.extend(rhs_hdr_args.iter().cloned());

    let hdr_pb_str = if hdr_pbinders.is_empty() {
        String::new()
    } else {
        format!(" {}", hdr_pbinders.join(" "))
    };
    let gen_clause = if hdr_pargs.is_empty() {
        String::new()
    } else {
        format!(" generalizing {}", hdr_pargs.join(" "))
    };
    let ih_lam = if let Some(sp) = &split {
        format!("(fun s' => ih {})", sp.fmt_state_projs("s'", false).join(" "))
    } else if n_hdr == 0 {
        "(fun _ => ih)".to_string()
    } else if n_hdr == 1 {
        "(fun s' => ih s')".to_string()
    } else {
        format!("(fun s' => ih {})", fmt_tuple_projs("s'", n_hdr).join(" "))
    };
    let hdr_pargs_sp = if hdr_pargs.is_empty() {
        String::new()
    } else {
        format!(" {}", hdr_pargs.join(" "))
    };
    let loop_ctx_bind = if split.is_some() {
        format!("(ctx : {}) ", ctx_ty_name)
    } else {
        String::new()
    };
    let loop_ctx_arg = if split.is_some() { "ctx " } else { "" };
    let while_zero_thm = if split.is_some() {
        "VDec.Transfer.whileStepMCtx_zero"
    } else {
        "VDec.Transfer.whileStepM_zero"
    };
    let while_succ_thm = if split.is_some() {
        "VDec.Transfer.whileStepMCtx_succ"
    } else {
        "VDec.Transfer.whileStepM_succ"
    };

    writeln!(
        s,
        "/-- Kernel-checked refinement bridge connecting structured `{}` loop `{}MonadicHighLoop{}` to `{}MonadicHighFuelBlk{}`. -/",
        if split.is_some() { "whileStepMCtx" } else { "whileStepM" },
        fn_name,
        loop_suffix,
        fn_name,
        h
    )
    .unwrap();
    writeln!(
        s,
        "theorem {}MonadicHighLoop{}_refines_blk{} {}{}(n fuel : Nat){} :",
        fn_name, loop_suffix, h, ctx_bind_str, loop_ctx_bind, hdr_pb_str
    )
    .unwrap();
    writeln!(s, "    VDec.Extract.MProgTypedRefines").unwrap();
    if is_ret_direct {
        writeln!(s, "      ({} n {})", loop_app, init_pat).unwrap();
    } else {
        writeln!(
            s,
            "      (({} n {}).bind ({}))",
            loop_app,
            init_pat,
            fmt_exit_cont("fuel")
        )
        .unwrap();
    }
    writeln!(
        s,
        "      ({}) := by",
        fmt_app(&format!("{}MonadicHighFuelBlk{}", fn_name, h), &rhs_call_args)
    )
    .unwrap();
    writeln!(s, "  induction n{} with", gen_clause).unwrap();
    if is_ret_direct {
        writeln!(
            s,
            "  | zero => simp only [{}MonadicHighLoop{}, {}]; exact .fail_left _",
            fn_name, loop_suffix, while_zero_thm
        )
        .unwrap();
        writeln!(s, "  | succ n ih =>").unwrap();
        if exit_fuel == 0 {
            writeln!(
                s,
                "      have hmul : (n + 1) * {} + fuel = (n * {} + fuel) + {} := by omega",
                k, k, k
            )
            .unwrap();
            writeln!(s, "      rw [hmul]").unwrap();
            writeln!(
                s,
                "      simp only [{}MonadicHighLoop{}, {}, {}MonadicHighLoop{}Step]",
                fn_name, loop_suffix, while_succ_thm, fn_name, loop_suffix
            )
            .unwrap();
            writeln!(
                s,
                "      refine VDec.Extract.MProgTypedRefines.trans ?_ ({}MonadicHighLoop{}Blk{}_step_refines {}{}(n * {} + fuel) (n * {} + fuel) (Nat.le_refl _) (fun s' => {} n s') {}{})",
                fn_name, loop_suffix, h, ctx_arg_str, loop_ctx_arg, k, k, loop_app, ih_lam, hdr_pargs_sp
            )
            .unwrap();
            writeln!(
                s,
                "      refine VDec.Extract.MProgTypedRefines.bind_congr (.refl _) fun r => by"
            )
            .unwrap();
            writeln!(s, "        cases r with").unwrap();
            writeln!(s, "        | cont _ => exact .refl _").unwrap();
            writeln!(s, "        | done _ => exact .refl _\n").unwrap();
        } else {
            writeln!(
                s,
                "      have hmul : (n + 1) * {} + fuel + {} = (n * {} + fuel) + {} := by omega",
                k,
                exit_fuel,
                k,
                k + exit_fuel
            )
            .unwrap();
            writeln!(s, "      rw [hmul]").unwrap();
            writeln!(
                s,
                "      simp only [{}MonadicHighLoop{}, {}, {}MonadicHighLoop{}Step]",
                fn_name, loop_suffix, while_succ_thm, fn_name, loop_suffix
            )
            .unwrap();
            writeln!(
                s,
                "      refine VDec.Extract.MProgTypedRefines.trans ?_ ({}MonadicHighLoop{}Blk{}_step_refines {}{}(n * {} + fuel) (n * {} + fuel + {}) (Nat.le_refl _) (fun s' => {} n s') {}{})",
                fn_name, loop_suffix, h, ctx_arg_str, loop_ctx_arg, k, k, exit_fuel, loop_app, ih_lam, hdr_pargs_sp
            )
            .unwrap();
            writeln!(
                s,
                "      refine VDec.Extract.MProgTypedRefines.bind_congr (.refl _) fun r => by"
            )
            .unwrap();
            writeln!(s, "        cases r with").unwrap();
            writeln!(s, "        | cont _ => exact .refl _").unwrap();
            writeln!(s, "        | done _ => exact .refl _\n").unwrap();
        }
    } else {
        let exit_cont_fuel = fmt_exit_cont("fuel");
        writeln!(
            s,
            "  | zero => simp only [{}MonadicHighLoop{}, {}, MProg.fail_bind]; exact .fail_left _",
            fn_name, loop_suffix, while_zero_thm
        )
        .unwrap();
        writeln!(s, "  | succ n ih =>").unwrap();
        writeln!(
            s,
            "      have hmul : (n + 1) * {} + fuel = (n * {} + fuel) + {} := by omega",
            k, k, k
        )
        .unwrap();
        writeln!(s, "      rw [hmul]").unwrap();
        writeln!(
            s,
            "      simp only [{}MonadicHighLoop{}, {}, {}MonadicHighLoop{}Step, MProg.bind_assoc]",
            fn_name, loop_suffix, while_succ_thm, fn_name, loop_suffix
        )
        .unwrap();
        writeln!(
            s,
            "      refine VDec.Extract.MProgTypedRefines.trans ?_ ({}MonadicHighLoop{}Blk{}_step_refines {}{}(n * {} + fuel) (n * {} + fuel) fuel (Nat.le_refl _) (Nat.le_add_left _ _) (fun s' => ({} n s').bind ({})) {}{})",
            fn_name,
            loop_suffix,
            h,
            ctx_arg_str,
            loop_ctx_arg,
            k,
            k,
            loop_app,
            exit_cont_fuel,
            ih_lam,
            hdr_pargs_sp
        )
        .unwrap();
        writeln!(
            s,
            "      refine VDec.Extract.MProgTypedRefines.bind_congr (.refl _) fun r => by"
        )
        .unwrap();
        writeln!(s, "        cases r with").unwrap();
        writeln!(s, "        | cont _ => exact .refl _").unwrap();
        writeln!(s, "        | done _ => exact .refl _\n").unwrap();
    }
    Ok(())
}

fn emit_monadic_high_acyclic(
    fn_name: &str,
    ir: &IrFn,
    plan: &crate::monadic_emit::MonadicPlan,
    opts: &HighEmitOptions<'_>,
    sharded: bool,
) -> Result<String> {
    let param_names = resolve_monadic_high_param_names(opts.hints, ir.params.len());
    let per_blk_structs = propagate_param_structs(ir, &opts.hints.param_structs);

    let sym_expr = if plan.pass_sym {
        "symAddr"
    } else {
        "(fun _ => 0#64)"
    };
    let ab_expr = if plan.pass_alloca {
        "allocaBase"
    } else {
        "(fun _ => 0#64)"
    };

    let mut s = String::new();
    writeln!(
        s,
        "/-! ## High-Level Fused Monadic View (`--emit-high`, `MProg`) -/\n"
    )
    .unwrap();

    let mut blk_used_lenses: Vec<Vec<UsedLens>> = vec![Vec::new(); ir.blocks.len()];
    let mut blk_succs: Vec<Vec<usize>> = vec![Vec::new(); ir.blocks.len()];
    let mut blk_prop_ineq: Vec<bool> = vec![false; ir.blocks.len()];
    let mut blk_diamond: Vec<Option<(usize, usize)>> = vec![None; ir.blocks.len()];

    for &bi in &plan.rev_topo {
        let blk = &ir.blocks[bi];
        let analysis = analyze_block_with_mode(blk, true);
        let blk_passes_ctx = match &blk.term {
            Term::Jump { .. } | Term::CondBr { .. } => true,
            Term::Switch { cases, .. } => !cases.is_empty(),
            _ => false,
        };
        let blk_has_call = monadic_block_has_call(blk);
        let blk_has_eff = monadic_block_has_effect(blk);
        let blk_uses_sym = monadic_block_uses_sym_directly(blk, &analysis.live)
            || blk_passes_ctx
            || (blk_has_call && plan.pass_sym);
        let blk_uses_alloca = monadic_block_uses_alloca_directly(blk, &analysis.live)
            || blk_passes_ctx
            || (blk_has_call && plan.pass_alloca);

        let mut binders = Vec::new();
        if plan.pass_sym {
            binders.push(format!(
                "({} : SymId → BitVec 64)",
                if blk_uses_sym { "symAddr" } else { "_symAddr" }
            ));
        }
        if plan.pass_alloca {
            binders.push(format!(
                "({} : AllocaId → BitVec 64)",
                if blk_uses_alloca {
                    "allocaBase"
                } else {
                    "_allocaBase"
                }
            ));
        }
        let mut env: Vec<HighVal> = Vec::with_capacity(analysis.live.len());
        for (pi, &ty) in blk.params.iter().enumerate() {
            let base_nm = if bi == ir.entry {
                param_names[pi].clone()
            } else {
                format!("p{}", pi)
            };
            let pname = if analysis.live[pi] {
                base_nm
            } else {
                format!("_{}", base_nm)
            };
            binders.push(format!("({} : {})", pname, lean_ty(ty)));
            env.push(HighVal {
                expr: pname,
                ty,
                is_atom: true,
                origin: ValOrigin::Param(pi),
                flag_def: None,
                rodata_origin: None,
                scaled_index: None,
            });
        }

        if binders.is_empty() {
            writeln!(
                s,
                "@[expose] def {}MonadicHighBlk{} : MProg (List Val) := do",
                fn_name, bi
            )
            .unwrap();
        } else {
            writeln!(
                s,
                "@[expose] def {}MonadicHighBlk{} {} : MProg (List Val) := do",
                fn_name,
                bi,
                binders.join(" ")
            )
            .unwrap();
        }

        let fmt_call = |target: usize, args: &[usize], env: &[HighVal]| -> Result<String> {
            let mut parts = Vec::new();
            if plan.pass_sym {
                parts.push("symAddr".to_string());
            }
            if plan.pass_alloca {
                parts.push("allocaBase".to_string());
            }
            for (&db, &ty) in args.iter().zip(ir.blocks[target].params.iter()) {
                parts.push(coerce_to(lookup_high(env, db)?, ty));
            }
            Ok(fmt_app(&format!("{}MonadicHighBlk{}", fn_name, target), &parts))
        };

        let mut used_lenses = Vec::new();
        let mut succs = Vec::new();
        let mut prop_ineq = ops_use_prop_ineq(blk);
        let mut diamond_pair: Option<(usize, usize)> = None;

        emit_monadic_high_ops_and_term(
            &mut s,
            "  ",
            fn_name,
            bi,
            blk,
            0,
            &analysis,
            &mut env,
            sym_expr,
            ab_expr,
            opts,
            &per_blk_structs[bi],
            &mut used_lenses,
            opts.typed_calls,
            &mut |out, indent, env| match &blk.term {
                Term::Ret(vals) => {
                    let arg_vals = fmt_high_val_args(vals, env)?;
                    writeln!(out, "{}pure {}", indent, arg_vals).unwrap();
                    Ok(())
                }
                Term::Jump { target, args } => {
                    if !succs.contains(target) {
                        succs.push(*target);
                    }
                    writeln!(out, "{}{}", indent, fmt_call(*target, args, env)?).unwrap();
                    Ok(())
                }
                Term::CondBr {
                    cond,
                    t_bid,
                    t_args,
                    f_bid,
                    f_args,
                } => {
                    let cond_expr = emit_high_cond_expr(cond, env, false)?;
                    if cond_uses_prop_ineq(cond, env) {
                        prop_ineq = true;
                    }
                    let diamond = if !blk_has_eff && !ops_use_prop_ineq(blk) {
                        detect_acyclic_diamond(ir, bi, plan.pass_sym, plan.pass_alloca)
                    } else {
                        None
                    };
                    if let Some(df) = diamond {
                        let join_params = &ir.blocks[df.join_bid].params;
                        let t_expr = eval_diamond_branch_expr(
                            &ir.blocks[df.t_bid],
                            t_args,
                            env,
                            join_params,
                            "dt_",
                        )?;
                        let f_expr = eval_diamond_branch_expr(
                            &ir.blocks[df.f_bid],
                            f_args,
                            env,
                            join_params,
                            "df_",
                        )?;
                        let mut join_parts = Vec::new();
                        if plan.pass_sym {
                            join_parts.push("symAddr".to_string());
                        }
                        if plan.pass_alloca {
                            join_parts.push("allocaBase".to_string());
                        }
                        if join_params.len() == 1 {
                            writeln!(
                                out,
                                "{}let j0 : {} := if {} then {} else {}",
                                indent,
                                lean_ty(join_params[0]),
                                cond_expr,
                                t_expr,
                                f_expr
                            )
                            .unwrap();
                            join_parts.push("j0".to_string());
                        } else {
                            let jnames: Vec<String> =
                                (0..join_params.len()).map(|i| format!("j{}", i)).collect();
                            let jtys: Vec<&str> = join_params.iter().map(|&t| lean_ty(t)).collect();
                            writeln!(
                                out,
                                "{}let ({}) : {} := if {} then {} else {}",
                                indent,
                                jnames.join(", "),
                                jtys.join(" × "),
                                cond_expr,
                                t_expr,
                                f_expr
                            )
                            .unwrap();
                            join_parts.extend(jnames);
                        }
                        writeln!(
                            out,
                            "{}{}",
                            indent,
                            fmt_app(&format!("{}MonadicHighBlk{}", fn_name, df.join_bid), &join_parts)
                        )
                        .unwrap();
                        if !succs.contains(&df.join_bid) {
                            succs.push(df.join_bid);
                        }
                        diamond_pair = Some((df.t_bid, df.f_bid));
                    } else {
                        if !succs.contains(t_bid) {
                            succs.push(*t_bid);
                        }
                        if !succs.contains(f_bid) {
                            succs.push(*f_bid);
                        }
                        writeln!(out, "{}if {} then", indent, cond_expr).unwrap();
                        writeln!(out, "{}  {}", indent, fmt_call(*t_bid, t_args, env)?).unwrap();
                        writeln!(out, "{}else", indent).unwrap();
                        writeln!(out, "{}  {}", indent, fmt_call(*f_bid, f_args, env)?).unwrap();
                    }
                    Ok(())
                }
                Term::Switch { scrut, cases } => {
                    for tgt in switch_unique_targets(cases) {
                        if !succs.contains(&tgt) {
                            succs.push(tgt);
                        }
                    }
                    let scrut_expr = coerce_as64(lookup_high(env, *scrut)?);
                    writeln!(out, "{}match {} with", indent, scrut_expr).unwrap();
                    for (k, tgt, args) in cases {
                        writeln!(
                            out,
                            "{}| 0x{:x}#64 => {}",
                            indent,
                            k,
                            fmt_call(*tgt, args, env)?
                        )
                        .unwrap();
                    }
                    writeln!(out, "{}| _ => MProg.fail", indent).unwrap();
                    Ok(())
                }
                Term::TailCall { sym_id, args } => {
                    let arg_vals = fmt_high_val_args(args, env)?;
                    writeln!(out, "{}MProg.tailCall {} {}", indent, sym_id, arg_vals).unwrap();
                    Ok(())
                }
                Term::CallNoRet { sym, args } => {
                    let arg_vals = fmt_high_val_args(args, env)?;
                    writeln!(out, "{}MProg.callNoRet {} {}", indent, sym, arg_vals).unwrap();
                    Ok(())
                }
                Term::TailCallIndirect { target, args, .. } => {
                    let tgt = coerce_as64(lookup_high(env, *target)?);
                    let arg_vals = fmt_high_val_args(args, env)?;
                    writeln!(out, "{}MProg.tailCallIndirect {} {}", indent, tgt, arg_vals).unwrap();
                    Ok(())
                }
                Term::Unreachable => {
                    writeln!(out, "{}MProg.fail", indent).unwrap();
                    Ok(())
                }
            },
        )?;
        writeln!(s).unwrap();
        blk_used_lenses[bi] = used_lenses;
        blk_succs[bi] = succs;
        blk_prop_ineq[bi] = prop_ineq;
        blk_diamond[bi] = diamond_pair;
    }

    // Top-level `<fn>MonadicHigh` with sanitized DWARF parameter names.
    let mut top_binders = Vec::new();
    let mut top_args = Vec::new();
    if plan.pass_sym {
        top_binders.push("(symAddr : SymId → BitVec 64)".to_string());
        top_args.push("symAddr".to_string());
    }
    if plan.pass_alloca {
        top_binders.push("(allocaBase : AllocaId → BitVec 64)".to_string());
        top_args.push("allocaBase".to_string());
    }
    for (ai, &ty) in ir.params.iter().enumerate() {
        top_binders.push(format!("({} : {})", param_names[ai], lean_ty(ty)));
        top_args.push(param_names[ai].clone());
    }
    if top_binders.is_empty() {
        writeln!(s, "@[expose] def {}MonadicHigh : MProg (List Val) :=", fn_name).unwrap();
    } else {
        writeln!(
            s,
            "@[expose] def {}MonadicHigh {} : MProg (List Val) :=",
            fn_name,
            top_binders.join(" ")
        )
        .unwrap();
    }
    writeln!(
        s,
        "  {}\n",
        fmt_app(&format!("{}MonadicHighBlk{}", fn_name, ir.entry), &top_args)
    )
    .unwrap();

    // Per-block equivalence/refinement theorems bridging `<fn>MonadicHighBlk<bi>` to `<fn>MonadicBlk<bi>`.
    let mut ctx_args_acyc = Vec::new();
    if plan.pass_sym {
        ctx_args_acyc.push("symAddr".to_string());
    }
    if plan.pass_alloca {
        ctx_args_acyc.push("allocaBase".to_string());
    }
    for &bi in &plan.rev_topo {
        let blk = &ir.blocks[bi];
        let mut binders = Vec::new();
        let mut call_args = Vec::new();
        if plan.pass_sym {
            binders.push("(symAddr : SymId → BitVec 64)".to_string());
            call_args.push("symAddr".to_string());
        }
        if plan.pass_alloca {
            binders.push("(allocaBase : AllocaId → BitVec 64)".to_string());
            call_args.push("allocaBase".to_string());
        }
        for (pi, &ty) in blk.params.iter().enumerate() {
            let nm = format!("p{}", pi);
            binders.push(format!("({} : {})", nm, lean_ty(ty)));
            call_args.push(nm);
        }
        let lhs = fmt_app(&format!("{}MonadicHighBlk{}", fn_name, bi), &call_args);
        let rhs = fmt_app(&format!("{}MonadicBlk{}", fn_name, bi), &call_args);
        let thm_suffix = if opts.typed_calls { "refines" } else { "eq" };
        if binders.is_empty() {
            writeln!(s, "private theorem {}MonadicHighBlk{}_{} :", fn_name, bi, thm_suffix).unwrap();
        } else {
            writeln!(
                s,
                "private theorem {}MonadicHighBlk{}_{} {} :",
                fn_name,
                bi,
                thm_suffix,
                binders.join(" ")
            )
            .unwrap();
        }
        if opts.typed_calls {
            writeln!(
                s,
                "    VDec.Extract.MProgTypedRefines ({}) ({}) := by",
                lhs, rhs
            )
            .unwrap();
        } else {
            writeln!(s, "    {} = {} := by", lhs, rhs).unwrap();
        }
        if let Some((tb, fb)) = blk_diamond[bi] {
            if sharded {
                writeln!(
                    s,
                    "  dsimp only [{}MonadicHighBlk{}, {}MonadicBlk{}, {}MonadicBlk{}Step, {}MonadicBlk{}, {}MonadicBlk{}Step, {}MonadicBlk{}, {}MonadicBlk{}Step]",
                    fn_name, bi, fn_name, bi, fn_name, bi, fn_name, tb, fn_name, tb, fn_name, fb, fn_name, fb
                )
                .unwrap();
            } else {
                writeln!(
                    s,
                    "  dsimp only [{}MonadicHighBlk{}, {}MonadicBlk{}, {}MonadicBlk{}, {}MonadicBlk{}]",
                    fn_name, bi, fn_name, bi, fn_name, tb, fn_name, fb
                )
                .unwrap();
            }
        } else if sharded {
            writeln!(
                s,
                "  dsimp only [{}MonadicHighBlk{}, {}MonadicBlk{}, {}MonadicBlk{}Step]",
                fn_name, bi, fn_name, bi, fn_name, bi
            )
            .unwrap();
        } else {
            writeln!(
                s,
                "  dsimp only [{}MonadicHighBlk{}, {}MonadicBlk{}]",
                fn_name, bi, fn_name, bi
            )
            .unwrap();
        }
        fmt_monadic_lens_unfold_tactic(&mut s, "  ", &blk_used_lenses[bi]);
        if opts.typed_calls {
            let mut succ_refines: BTreeMap<usize, String> = BTreeMap::new();
            for &succ in &blk_succs[bi] {
                let mut parts = ctx_args_acyc.clone();
                for _ in 0..ir.blocks[succ].params.len() {
                    parts.push("_".to_string());
                }
                succ_refines.insert(
                    succ,
                    fmt_app(&format!("{}MonadicHighBlk{}_refines", fn_name, succ), &parts),
                );
            }
            let diamond_join = blk_diamond[bi].and_then(|_| blk_succs[bi].first().copied());
            emit_monadic_high_refines_tactics(
                &mut s,
                "  ",
                &ir.blocks[bi],
                &succ_refines,
                diamond_join,
            );
        } else {
            let succ_lemmas: Vec<String> = blk_succs[bi]
                .iter()
                .map(|&succ| format!("{}MonadicHighBlk{}_eq", fn_name, succ))
                .collect();
            emit_monadic_high_eq_tactics(
                &mut s,
                "  ",
                &ir.blocks[bi],
                &succ_lemmas,
                blk_diamond[bi].is_some(),
            );
        }
        writeln!(s).unwrap();
    }

    // Top-level `<fn>MonadicHigh_eq` (or `<fn>MonadicHigh_refines` when `typed_calls = true`).
    let top_lhs = fmt_app(&format!("{}MonadicHigh", fn_name), &top_args);
    let top_rhs = fmt_app(&format!("{}Monadic", fn_name), &top_args);
    if opts.typed_calls {
        if top_binders.is_empty() {
            writeln!(s, "theorem {}MonadicHigh_refines :", fn_name).unwrap();
        } else {
            writeln!(
                s,
                "theorem {}MonadicHigh_refines {} :",
                fn_name,
                top_binders.join(" ")
            )
            .unwrap();
        }
        writeln!(
            s,
            "    VDec.Extract.MProgTypedRefines ({}) ({}) :=",
            top_lhs, top_rhs
        )
        .unwrap();
        writeln!(
            s,
            "  {}\n",
            fmt_app(&format!("{}MonadicHighBlk{}_refines", fn_name, ir.entry), &top_args)
        )
        .unwrap();
    } else {
        if top_binders.is_empty() {
            writeln!(s, "theorem {}MonadicHigh_eq :", fn_name).unwrap();
        } else {
            writeln!(
                s,
                "theorem {}MonadicHigh_eq {} :",
                fn_name,
                top_binders.join(" ")
            )
            .unwrap();
        }
        writeln!(s, "    {} = {} :=", top_lhs, top_rhs).unwrap();
        writeln!(
            s,
            "  {}\n",
            fmt_app(&format!("{}MonadicHighBlk{}_eq", fn_name, ir.entry), &top_args)
        )
        .unwrap();
    }

    // Direct `<fn>MonadicHigh_eval_eq` (or `<fn>MonadicHigh_eval_refines`) bridging directly to
    // `evalMonadicFuel <fn>IR ... <fn>IR.entry [...]`.
    let mut height = vec![1usize; ir.blocks.len()];
    for &bi in &plan.rev_topo {
        height[bi] = match &ir.blocks[bi].term {
            Term::Ret(_)
            | Term::TailCall { .. }
            | Term::CallNoRet { .. }
            | Term::TailCallIndirect { .. }
            | Term::Unreachable => 1,
            Term::Jump { target, .. } => 1 + height[*target],
            Term::CondBr { t_bid, f_bid, .. } => 1 + height[*t_bid].max(height[*f_bid]),
            Term::Switch { cases, .. } => {
                1 + cases.iter().map(|&(_, t, _)| height[t]).max().unwrap_or(0)
            }
        };
    }
    let entry_height = height[ir.entry];
    let mut eval_binders = vec![
        "(symAddr : SymId → BitVec 64)".to_string(),
        "(allocaBase : AllocaId → BitVec 64)".to_string(),
        "(fuel : Nat)".to_string(),
    ];
    let mut mon_eq_args = vec![
        "symAddr".to_string(),
        "allocaBase".to_string(),
        "fuel".to_string(),
    ];
    let mut entry_vals = Vec::with_capacity(ir.params.len());
    for (ai, &ty) in ir.params.iter().enumerate() {
        let aname = &param_names[ai];
        eval_binders.push(format!("({} : {})", aname, lean_ty(ty)));
        mon_eq_args.push(aname.clone());
        entry_vals.push(fmt_val_ctor_high(ty, aname));
    }
    if opts.typed_calls {
        writeln!(
            s,
            "theorem {}MonadicHigh_eval_refines {} :",
            fn_name,
            eval_binders.join(" ")
        )
        .unwrap();
        writeln!(s, "    VDec.Extract.MProgTypedRefines").unwrap();
        writeln!(s, "      ({})", top_lhs).unwrap();
        writeln!(
            s,
            "      (evalMonadicFuel {}IR symAddr allocaBase (fuel + {}) {}IR.entry [{}]) :=",
            fn_name,
            entry_height,
            fn_name,
            entry_vals.join(", ")
        )
        .unwrap();
        writeln!(
            s,
            "  ({}).trans (VDec.Extract.MProgTypedRefines.of_eq ({}Monadic_eq {}).symm)\n",
            fmt_app(&format!("{}MonadicHigh_refines", fn_name), &top_args),
            fn_name,
            mon_eq_args.join(" ")
        )
        .unwrap();
    } else {
        writeln!(
            s,
            "theorem {}MonadicHigh_eval_eq {} :",
            fn_name,
            eval_binders.join(" ")
        )
        .unwrap();
        writeln!(
            s,
            "    evalMonadicFuel {}IR symAddr allocaBase (fuel + {}) {}IR.entry [{}] =",
            fn_name,
            entry_height,
            fn_name,
            entry_vals.join(", ")
        )
        .unwrap();
        writeln!(s, "      {} :=", top_lhs).unwrap();
        writeln!(
            s,
            "  ({}Monadic_eq {}).trans ({}).symm\n",
            fn_name,
            mon_eq_args.join(" "),
            fmt_app(&format!("{}MonadicHigh_eq", fn_name), &top_args)
        )
        .unwrap();
    }

    Ok(s)
}

fn emit_monadic_high_fuel(
    fn_name: &str,
    ir: &IrFn,
    plan: &crate::monadic_emit::MonadicPlan,
    opts: &HighEmitOptions<'_>,
    sharded: bool,
) -> Result<String> {
    let param_names = resolve_monadic_high_param_names(opts.hints, ir.params.len());
    let per_blk_structs = propagate_param_structs(ir, &opts.hints.param_structs);
    let sccs = compute_sccs_rev_topo(ir);
    let (dom, loop_forest) = detect_natural_loop_forest(ir);

    let sym_expr = if plan.pass_sym {
        "symAddr"
    } else {
        "(fun _ => 0#64)"
    };
    let ab_expr = if plan.pass_alloca {
        "allocaBase"
    } else {
        "(fun _ => 0#64)"
    };

    let mut ctx_binders_full = Vec::new();
    let mut ctx_args_full = Vec::new();
    if plan.pass_sym {
        ctx_binders_full.push("(symAddr : SymId → BitVec 64)".to_string());
        ctx_args_full.push("symAddr".to_string());
    }
    if plan.pass_alloca {
        ctx_binders_full.push("(allocaBase : AllocaId → BitVec 64)".to_string());
        ctx_args_full.push("allocaBase".to_string());
    }
    let ctx_bind_prefix = if ctx_binders_full.is_empty() {
        String::new()
    } else {
        format!("{} ", ctx_binders_full.join(" "))
    };
    let ctx_arg_prefix = if ctx_args_full.is_empty() {
        String::new()
    } else {
        format!("{} ", ctx_args_full.join(" "))
    };

    let mut s = String::new();
    writeln!(
        s,
        "/-! ## High-Level Fused Fuel-Indexed Monadic View & Structured Loops (`--emit-high`, `MProg`, Non-Mutual Per-SCC) -/\n"
    )
    .unwrap();

    // 1. Emit structured `VDec.Transfer.whileStepM` helpers for natural loops (both call-free and
    //    direct-call-containing with `ret_count ∈ {0, 1, 2}` and no tail calls).
    let mut loop_idx = 0usize;
    let mut emitted_loops: Vec<(String, MultiBlockLoopPlan)> = Vec::new();
    for node in &loop_forest {
        if let Some(mb) = build_multiblock_loop_plan(ir, &dom, node, false) {
            let calls_supported = mb.body.iter().all(|&bi| {
                ir.blocks[bi].ops.iter().all(|op| match op {
                    Op::Call { ret_count, .. } => *ret_count <= 2,
                    Op::CallIndirect { .. } => false,
                    _ => true,
                })
            });
            if calls_supported {
                let suffix = if loop_idx == 0 {
                    String::new()
                } else {
                    loop_idx.to_string()
                };
                emit_monadic_high_loop_helper(
                    &mut s,
                    fn_name,
                    &suffix,
                    &mb,
                    ir,
                    plan,
                    opts,
                    &per_blk_structs,
                )?;
                emitted_loops.push((suffix, mb));
                loop_idx += 1;
            }
        }
    }

    // 2. Emit non-mutual per-SCC `<fn>MonadicHighFuelBlk*` and `<fn>MonadicHighFuelBlk*_eq`
    //    (ZERO `mutual` blocks).
    let mut blk_scc_idx: Vec<Option<usize>> = vec![None; ir.blocks.len()];
    let mut cyclic_scc_idx = 0usize;

    for (scc, is_cyclic_scc) in &sccs {
        if !*is_cyclic_scc {
            let bi = scc[0];
            let blk = &ir.blocks[bi];
            let analysis = analyze_block_with_mode(blk, true);
            let p = blk.params.len();
            let blk_passes_ctx = match &blk.term {
            Term::Jump { .. } | Term::CondBr { .. } => true,
            Term::Switch { cases, .. } => !cases.is_empty(),
            _ => false,
        };
            let blk_has_call = monadic_block_has_call(blk);
            let blk_uses_sym = monadic_block_uses_sym_directly(blk, &analysis.live)
                || blk_passes_ctx
                || (blk_has_call && plan.pass_sym);
            let blk_uses_alloca = monadic_block_uses_alloca_directly(blk, &analysis.live)
                || blk_passes_ctx
                || (blk_has_call && plan.pass_alloca);

            let mut binders = Vec::new();
            if plan.pass_sym {
                binders.push(format!(
                    "({} : SymId → BitVec 64)",
                    if blk_uses_sym { "symAddr" } else { "_symAddr" }
                ));
            }
            if plan.pass_alloca {
                binders.push(format!(
                    "({} : AllocaId → BitVec 64)",
                    if blk_uses_alloca {
                        "allocaBase"
                    } else {
                        "_allocaBase"
                    }
                ));
            }
            let mut ty_parts: Vec<&str> = vec!["Nat"];
            for &ty in &blk.params {
                ty_parts.push(lean_ty(ty));
            }
            ty_parts.push("MProg (List Val)");

            if binders.is_empty() {
                writeln!(
                    s,
                    "@[expose] def {}MonadicHighFuelBlk{} : {}",
                    fn_name,
                    bi,
                    ty_parts.join(" → ")
                )
                .unwrap();
            } else {
                writeln!(
                    s,
                    "@[expose] def {}MonadicHighFuelBlk{} {} : {}",
                    fn_name,
                    bi,
                    binders.join(" "),
                    ty_parts.join(" → ")
                )
                .unwrap();
            }
            let mut zero_pats = vec!["0".to_string()];
            zero_pats.extend(vec!["_".to_string(); p]);
            writeln!(s, "  | {} => .fail", zero_pats.join(", ")).unwrap();

            let mut succ_pats = vec![if blk_passes_ctx {
                "fuel + 1".to_string()
            } else {
                "_ + 1".to_string()
            }];
            let mut env: Vec<HighVal> = Vec::with_capacity(analysis.live.len());
            for (pi, &ty) in blk.params.iter().enumerate() {
                let pname = if analysis.live[pi] {
                    format!("p{}", pi)
                } else {
                    format!("_p{}", pi)
                };
                succ_pats.push(pname.clone());
                env.push(HighVal {
                    expr: pname,
                    ty,
                    is_atom: true,
                    origin: ValOrigin::Param(pi),
                    flag_def: None,
                    rodata_origin: None,
                    scaled_index: None,
                });
            }
            writeln!(s, "  | {} => do", succ_pats.join(", ")).unwrap();

            let fmt_call = |target: usize, args: &[usize], env: &[HighVal]| -> Result<String> {
                let mut parts = ctx_args_full.clone();
                parts.push("fuel".to_string());
                for (&db, &ty) in args.iter().zip(ir.blocks[target].params.iter()) {
                    parts.push(coerce_to(lookup_high(env, db)?, ty));
                }
                Ok(fmt_app(
                    &format!("{}MonadicHighFuelBlk{}", fn_name, target),
                    &parts,
                ))
            };

            let mut used_lenses = Vec::new();
            let mut succs = Vec::new();
            let mut prop_ineq = ops_use_prop_ineq(blk);
            emit_monadic_high_ops_and_term(
                &mut s,
                "      ",
                fn_name,
                bi,
                blk,
                0,
                &analysis,
                &mut env,
                sym_expr,
                ab_expr,
                opts,
                &per_blk_structs[bi],
                &mut used_lenses,
                opts.typed_calls,
                &mut |out, indent, env| match &blk.term {
                    Term::Ret(vals) => {
                        let arg_vals = fmt_high_val_args(vals, env)?;
                        writeln!(out, "{}pure {}", indent, arg_vals).unwrap();
                        Ok(())
                    }
                    Term::Jump { target, args } => {
                        if !succs.contains(target) {
                            succs.push(*target);
                        }
                        writeln!(out, "{}{}", indent, fmt_call(*target, args, env)?).unwrap();
                        Ok(())
                    }
                    Term::CondBr {
                        cond,
                        t_bid,
                        t_args,
                        f_bid,
                        f_args,
                    } => {
                        if !succs.contains(t_bid) {
                            succs.push(*t_bid);
                        }
                        if !succs.contains(f_bid) {
                            succs.push(*f_bid);
                        }
                        let cond_expr = emit_high_cond_expr(cond, env, false)?;
                        if cond_uses_prop_ineq(cond, env) {
                            prop_ineq = true;
                        }
                        writeln!(out, "{}if {} then", indent, cond_expr).unwrap();
                        writeln!(out, "{}  {}", indent, fmt_call(*t_bid, t_args, env)?).unwrap();
                        writeln!(out, "{}else", indent).unwrap();
                        writeln!(out, "{}  {}", indent, fmt_call(*f_bid, f_args, env)?).unwrap();
                        Ok(())
                    }
                    Term::Switch { scrut, cases } => {
                        for tgt in switch_unique_targets(cases) {
                            if !succs.contains(&tgt) {
                                succs.push(tgt);
                            }
                        }
                        let scrut_expr = coerce_as64(lookup_high(env, *scrut)?);
                        writeln!(out, "{}match {} with", indent, scrut_expr).unwrap();
                        for (k, tgt, args) in cases {
                            writeln!(
                                out,
                                "{}| 0x{:x}#64 => {}",
                                indent,
                                k,
                                fmt_call(*tgt, args, env)?
                            )
                            .unwrap();
                        }
                        writeln!(out, "{}| _ => MProg.fail", indent).unwrap();
                        Ok(())
                    }
                    Term::TailCall { sym_id, args } => {
                        let arg_vals = fmt_high_val_args(args, env)?;
                        writeln!(out, "{}MProg.tailCall {} {}", indent, sym_id, arg_vals).unwrap();
                        Ok(())
                    }
                    Term::CallNoRet { sym, args } => {
                        let arg_vals = fmt_high_val_args(args, env)?;
                        writeln!(out, "{}MProg.callNoRet {} {}", indent, sym, arg_vals).unwrap();
                        Ok(())
                    }
                    Term::TailCallIndirect { target, args, .. } => {
                        let tgt = coerce_as64(lookup_high(env, *target)?);
                        let arg_vals = fmt_high_val_args(args, env)?;
                        writeln!(out, "{}MProg.tailCallIndirect {} {}", indent, tgt, arg_vals)
                            .unwrap();
                        Ok(())
                    }
                    Term::Unreachable => {
                        writeln!(out, "{}MProg.fail", indent).unwrap();
                        Ok(())
                    }
                },
            )?;
            writeln!(s).unwrap();

            // Per-block equivalence/refinement `<fn>MonadicHighFuelBlk<bi>_{eq,refines}`.
            let mut thm_binders = ctx_binders_full.clone();
            thm_binders.push("(fuel : Nat)".to_string());
            let mut call_args = ctx_args_full.clone();
            call_args.push("fuel".to_string());
            for (pi, &ty) in blk.params.iter().enumerate() {
                let nm = format!("p{}", pi);
                thm_binders.push(format!("({} : {})", nm, lean_ty(ty)));
                call_args.push(nm);
            }
            if opts.typed_calls {
                writeln!(
                    s,
                    "private theorem {}MonadicHighFuelBlk{}_refines {} :",
                    fn_name,
                    bi,
                    thm_binders.join(" ")
                )
                .unwrap();
                writeln!(
                    s,
                    "    VDec.Extract.MProgTypedRefines ({}MonadicHighFuelBlk{} {}) ({}MonadicFuelBlk{} {}) := by",
                    fn_name,
                    bi,
                    call_args.join(" "),
                    fn_name,
                    bi,
                    call_args.join(" ")
                )
                .unwrap();
                writeln!(s, "  cases fuel with").unwrap();
                writeln!(s, "  | zero => exact VDec.Extract.MProgTypedRefines.refl _").unwrap();
                writeln!(s, "  | succ fuel =>").unwrap();
                if sharded {
                    writeln!(
                        s,
                        "    dsimp only [{}MonadicHighFuelBlk{}, {}MonadicFuelBlk{}, {}MonadicBlk{}Step]",
                        fn_name, bi, fn_name, bi, fn_name, bi
                    )
                    .unwrap();
                } else {
                    writeln!(
                        s,
                        "    dsimp only [{}MonadicHighFuelBlk{}, {}MonadicFuelBlk{}]",
                        fn_name, bi, fn_name, bi
                    )
                    .unwrap();
                }
                fmt_monadic_lens_unfold_tactic(&mut s, "    ", &used_lenses);
                let mut succ_refines: BTreeMap<usize, String> = BTreeMap::new();
                for &tgt in &succs {
                    let mut parts = ctx_args_full.clone();
                    parts.push("fuel".to_string());
                    for _ in 0..ir.blocks[tgt].params.len() {
                        parts.push("_".to_string());
                    }
                    succ_refines.insert(
                        tgt,
                        fmt_app(&format!("{}MonadicHighFuelBlk{}_refines", fn_name, tgt), &parts),
                    );
                }
                emit_monadic_high_refines_tactics(&mut s, "    ", blk, &succ_refines, None);
                writeln!(s).unwrap();

                if !emitted_loops.is_empty() {
                    let mut m_binders = Vec::new();
                    let mut m_ctx = Vec::new();
                    if plan.pass_sym {
                        m_binders.push("{symAddr : SymId → BitVec 64}".to_string());
                        m_ctx.push("symAddr".to_string());
                    }
                    if plan.pass_alloca {
                        m_binders.push("{allocaBase : AllocaId → BitVec 64}".to_string());
                        m_ctx.push("allocaBase".to_string());
                    }
                    m_binders.push("{f1 f2 : Nat}".to_string());
                    let mut pargs = Vec::with_capacity(blk.params.len());
                    for (pi, &ty) in blk.params.iter().enumerate() {
                        let nm = format!("p{}", pi);
                        m_binders.push(format!("{{{} : {}}}", nm, lean_ty(ty)));
                        pargs.push(nm);
                    }
                    m_binders.push("(hle : f1 ≤ f2)".to_string());
                    let mut lhs_m = m_ctx.clone();
                    lhs_m.push("f1".to_string());
                    lhs_m.extend(pargs.iter().cloned());
                    let mut rhs_m = m_ctx;
                    rhs_m.push("f2".to_string());
                    rhs_m.extend(pargs);
                    writeln!(
                        s,
                        "private theorem {}MonadicHighFuelBlk{}_mono {} :",
                        fn_name,
                        bi,
                        m_binders.join(" ")
                    )
                    .unwrap();
                    writeln!(
                        s,
                        "    VDec.Extract.MProgTypedRefines ({}MonadicHighFuelBlk{} {}) ({}MonadicHighFuelBlk{} {}) := by",
                        fn_name,
                        bi,
                        lhs_m.join(" "),
                        fn_name,
                        bi,
                        rhs_m.join(" ")
                    )
                    .unwrap();
                    writeln!(s, "  cases f1 with").unwrap();
                    writeln!(s, "  | zero => exact .fail_left _").unwrap();
                    writeln!(s, "  | succ f1 =>").unwrap();
                    writeln!(s, "    cases f2 with").unwrap();
                    writeln!(s, "    | zero => omega").unwrap();
                    writeln!(s, "    | succ f2 =>").unwrap();
                    writeln!(s, "      dsimp only [{}MonadicHighFuelBlk{}]", fn_name, bi).unwrap();
                    let mut succ_mono: BTreeMap<usize, String> = BTreeMap::new();
                    for &tgt in &succs {
                        succ_mono.insert(
                            tgt,
                            format!("{}MonadicHighFuelBlk{}_mono (by omega)", fn_name, tgt),
                        );
                    }
                    emit_monadic_high_mono_tactics(&mut s, "      ", blk, &succ_mono);
                    writeln!(s).unwrap();
                }
            } else {
                writeln!(
                    s,
                    "private theorem {}MonadicHighFuelBlk{}_eq {} :",
                    fn_name,
                    bi,
                    thm_binders.join(" ")
                )
                .unwrap();
                writeln!(
                    s,
                    "    {}MonadicHighFuelBlk{} {} = {}MonadicFuelBlk{} {} := by",
                    fn_name,
                    bi,
                    call_args.join(" "),
                    fn_name,
                    bi,
                    call_args.join(" ")
                )
                .unwrap();
                writeln!(s, "  cases fuel with").unwrap();
                writeln!(s, "  | zero => rfl").unwrap();
                writeln!(s, "  | succ fuel =>").unwrap();
                if sharded {
                    writeln!(
                        s,
                        "    dsimp only [{}MonadicHighFuelBlk{}, {}MonadicFuelBlk{}, {}MonadicBlk{}Step]",
                        fn_name, bi, fn_name, bi, fn_name, bi
                    )
                    .unwrap();
                } else {
                    writeln!(
                        s,
                        "    dsimp only [{}MonadicHighFuelBlk{}, {}MonadicFuelBlk{}]",
                        fn_name, bi, fn_name, bi
                    )
                    .unwrap();
                }
                fmt_monadic_lens_unfold_tactic(&mut s, "    ", &used_lenses);
                let succ_lemmas: Vec<String> = succs
                    .iter()
                    .map(|&tgt| format!("{}MonadicHighFuelBlk{}_eq", fn_name, tgt))
                    .collect();
                emit_monadic_high_eq_tactics(&mut s, "    ", blk, &succ_lemmas, false);
                writeln!(s).unwrap();
            }
            continue;
        }

        // Cyclic SCC: non-mutual per-block CPS step + `Nat.rec` record dispatcher.
        let scc_set: BTreeSet<usize> = scc.iter().copied().collect();
        for &bi in scc {
            blk_scc_idx[bi] = Some(cyclic_scc_idx);
        }
        for &bi in scc {
            let blk = &ir.blocks[bi];
            let analysis = analyze_block_with_mode(blk, true);
            let blk_has_call = monadic_block_has_call(blk);
            let step_needs_sym = monadic_block_uses_sym_directly(blk, &analysis.live)
                || (blk_has_call && plan.pass_sym);
            let step_needs_alloca = monadic_block_uses_alloca_directly(blk, &analysis.live)
                || (blk_has_call && plan.pass_alloca);
            let step_needs_fuel = blk_has_call;

            let mut step_binders = Vec::new();
            let mut step_ctx_args = Vec::new();
            if step_needs_sym {
                step_binders.push("(symAddr : SymId → BitVec 64)".to_string());
                step_ctx_args.push("symAddr".to_string());
            }
            if step_needs_alloca {
                step_binders.push("(allocaBase : AllocaId → BitVec 64)".to_string());
                step_ctx_args.push("allocaBase".to_string());
            }
            if step_needs_fuel {
                step_binders.push("(fuel : Nat)".to_string());
                step_ctx_args.push("fuel".to_string());
            }
            match &blk.term {
                Term::Jump { target, .. } => {
                    step_binders.push(format!(
                        "(k : {})",
                        fmt_monadic_cont_ty(&ir.blocks[*target].params)
                    ));
                }
                Term::CondBr { t_bid, f_bid, .. } => {
                    step_binders.push(format!(
                        "(kt : {})",
                        fmt_monadic_cont_ty(&ir.blocks[*t_bid].params)
                    ));
                    step_binders.push(format!(
                        "(kf : {})",
                        fmt_monadic_cont_ty(&ir.blocks[*f_bid].params)
                    ));
                }
                Term::Switch { cases, .. } => {
                    for tgt in switch_unique_targets(cases) {
                        step_binders.push(format!(
                            "(k_b{} : {})",
                            tgt,
                            fmt_monadic_cont_ty(&ir.blocks[tgt].params)
                        ));
                    }
                }
                other => {
                    bail!(
                        "--emit-high (monadic): unexpected terminator {:?} in cyclic SCC",
                        other
                    )
                }
            }
            let mut env: Vec<HighVal> = Vec::with_capacity(analysis.live.len());
            for (pi, &ty) in blk.params.iter().enumerate() {
                let pname = if analysis.live[pi] {
                    format!("p{}", pi)
                } else {
                    format!("_p{}", pi)
                };
                step_binders.push(format!("({} : {})", pname, lean_ty(ty)));
                env.push(HighVal {
                    expr: pname,
                    ty,
                    is_atom: true,
                    origin: ValOrigin::Param(pi),
                    flag_def: None,
                    rodata_origin: None,
                    scaled_index: None,
                });
            }

            writeln!(
                s,
                "@[expose] def {}MonadicHighBlk{}Step {} : MProg (List Val) := do",
                fn_name,
                bi,
                step_binders.join(" ")
            )
            .unwrap();
            let step_sym_expr = if step_needs_sym {
                "symAddr"
            } else {
                "(fun _ => 0#64)"
            };
            let step_ab_expr = if step_needs_alloca {
                "allocaBase"
            } else {
                "(fun _ => 0#64)"
            };

            let fmt_cps = |k_name: &str, target: usize, args: &[usize], env: &[HighVal]| -> Result<String> {
                let mut parts = Vec::new();
                for (&db, &ty) in args.iter().zip(ir.blocks[target].params.iter()) {
                    parts.push(coerce_to(lookup_high(env, db)?, ty));
                }
                Ok(fmt_app(k_name, &parts))
            };

            let mut used_lenses = Vec::new();
            let mut prop_ineq = ops_use_prop_ineq(blk);
            emit_monadic_high_ops_and_term(
                &mut s,
                "  ",
                fn_name,
                bi,
                blk,
                0,
                &analysis,
                &mut env,
                step_sym_expr,
                step_ab_expr,
                opts,
                &per_blk_structs[bi],
                &mut used_lenses,
                opts.typed_calls,
                &mut |out, indent, env| match &blk.term {
                    Term::Jump { target, args } => {
                        writeln!(out, "{}{}", indent, fmt_cps("k", *target, args, env)?).unwrap();
                        Ok(())
                    }
                    Term::CondBr {
                        cond,
                        t_bid,
                        t_args,
                        f_bid,
                        f_args,
                    } => {
                        let cond_expr = emit_high_cond_expr(cond, env, false)?;
                        if cond_uses_prop_ineq(cond, env) {
                            prop_ineq = true;
                        }
                        writeln!(out, "{}if {} then", indent, cond_expr).unwrap();
                        writeln!(out, "{}  {}", indent, fmt_cps("kt", *t_bid, t_args, env)?)
                            .unwrap();
                        writeln!(out, "{}else", indent).unwrap();
                        writeln!(out, "{}  {}", indent, fmt_cps("kf", *f_bid, f_args, env)?)
                            .unwrap();
                        Ok(())
                    }
                    Term::Switch { scrut, cases } => {
                        let scrut_expr = coerce_as64(lookup_high(env, *scrut)?);
                        writeln!(out, "{}match {} with", indent, scrut_expr).unwrap();
                        for (k, tgt, args) in cases {
                            let kname = format!("k_b{}", tgt);
                            writeln!(
                                out,
                                "{}| 0x{:x}#64 => {}",
                                indent,
                                k,
                                fmt_cps(&kname, *tgt, args, env)?
                            )
                            .unwrap();
                        }
                        writeln!(out, "{}| _ => MProg.fail", indent).unwrap();
                        Ok(())
                    }
                    _ => unreachable!(),
                },
            )?;
            writeln!(s).unwrap();

            // Per-block step-equivalence/refinement lemma `<fn>MonadicHighBlk<bi>Step_{eq,refines}`.
            let fmt_k_rel_ty = |k1: &str, k2: &str, target: usize, use_refines: bool| -> String {
                let tparams = &ir.blocks[target].params;
                let mut qbinders = Vec::new();
                let mut qargs = Vec::new();
                for (qi, &ty) in tparams.iter().enumerate() {
                    let qn = format!("q{}", qi);
                    qbinders.push(format!("({} : {})", qn, lean_ty(ty)));
                    qargs.push(qn);
                }
                let lhs = fmt_app(k1, &qargs);
                let rhs = fmt_app(k2, &qargs);
                let rel = if use_refines {
                    format!("VDec.Extract.MProgTypedRefines ({}) ({})", lhs, rhs)
                } else {
                    format!("{} = {}", lhs, rhs)
                };
                if qbinders.is_empty() {
                    rel
                } else {
                    format!("∀ {}, {}", qbinders.join(" "), rel)
                }
            };

            let mut eq_binders = Vec::new();
            if step_needs_sym {
                eq_binders.push("(symAddr : SymId → BitVec 64)".to_string());
            }
            if step_needs_alloca {
                eq_binders.push("(allocaBase : AllocaId → BitVec 64)".to_string());
            }
            if step_needs_fuel {
                eq_binders.push("(fuel : Nat)".to_string());
            }
            let mut lhs_args = step_ctx_args.clone();
            let mut rhs_args = Vec::with_capacity(step_ctx_args.len() + 1);
            if sharded && blk_has_call {
                rhs_args.push(format!("{}IR", fn_name));
            }
            rhs_args.extend(step_ctx_args.iter().cloned());
            let mut hk_names = Vec::new();
            let mut succ_refines_map: BTreeMap<usize, String> = BTreeMap::new();
            match &blk.term {
                Term::Jump { target, .. } => {
                    let kty = fmt_monadic_cont_ty(&ir.blocks[*target].params);
                    eq_binders.push(format!("(k1 k2 : {})", kty));
                    eq_binders.push(format!(
                        "(hk : {})",
                        fmt_k_rel_ty("k1", "k2", *target, opts.typed_calls)
                    ));
                    lhs_args.push("k1".to_string());
                    rhs_args.push("k2".to_string());
                    hk_names.push("hk".to_string());
                    let wilds = vec!["_".to_string(); ir.blocks[*target].params.len()];
                    succ_refines_map.insert(*target, fmt_app("hk", &wilds));
                }
                Term::CondBr { t_bid, f_bid, .. } => {
                    let kt_ty = fmt_monadic_cont_ty(&ir.blocks[*t_bid].params);
                    let kf_ty = fmt_monadic_cont_ty(&ir.blocks[*f_bid].params);
                    eq_binders.push(format!("(kt1 kt2 : {})", kt_ty));
                    eq_binders.push(format!(
                        "(hkt : {})",
                        fmt_k_rel_ty("kt1", "kt2", *t_bid, opts.typed_calls)
                    ));
                    eq_binders.push(format!("(kf1 kf2 : {})", kf_ty));
                    eq_binders.push(format!(
                        "(hkf : {})",
                        fmt_k_rel_ty("kf1", "kf2", *f_bid, opts.typed_calls)
                    ));
                    lhs_args.push("kt1".to_string());
                    lhs_args.push("kf1".to_string());
                    rhs_args.push("kt2".to_string());
                    rhs_args.push("kf2".to_string());
                    hk_names.push("hkt".to_string());
                    hk_names.push("hkf".to_string());
                    let twilds = vec!["_".to_string(); ir.blocks[*t_bid].params.len()];
                    let fwilds = vec!["_".to_string(); ir.blocks[*f_bid].params.len()];
                    succ_refines_map.insert(*t_bid, fmt_app("hkt", &twilds));
                    succ_refines_map.insert(*f_bid, fmt_app("hkf", &fwilds));
                }
                Term::Switch { cases, .. } => {
                    for tgt in switch_unique_targets(cases) {
                        let k1 = format!("k_b{}_1", tgt);
                        let k2 = format!("k_b{}_2", tgt);
                        let hk = format!("hk_b{}", tgt);
                        let kty = fmt_monadic_cont_ty(&ir.blocks[tgt].params);
                        eq_binders.push(format!("({} {} : {})", k1, k2, kty));
                        eq_binders.push(format!(
                            "({} : {})",
                            hk,
                            fmt_k_rel_ty(&k1, &k2, tgt, opts.typed_calls)
                        ));
                        lhs_args.push(k1);
                        rhs_args.push(k2);
                        let wilds = vec!["_".to_string(); ir.blocks[tgt].params.len()];
                        succ_refines_map.insert(tgt, fmt_app(&hk, &wilds));
                        hk_names.push(hk);
                    }
                }
                _ => unreachable!(),
            }
            for (pi, &ty) in blk.params.iter().enumerate() {
                let nm = format!("p{}", pi);
                eq_binders.push(format!("({} : {})", nm, lean_ty(ty)));
                lhs_args.push(nm.clone());
                rhs_args.push(nm);
            }

            if opts.typed_calls {
                writeln!(
                    s,
                    "private theorem {}MonadicHighBlk{}Step_refines {} :",
                    fn_name,
                    bi,
                    eq_binders.join(" ")
                )
                .unwrap();
                writeln!(
                    s,
                    "    VDec.Extract.MProgTypedRefines ({}MonadicHighBlk{}Step {}) ({}MonadicBlk{}Step {}) := by",
                    fn_name,
                    bi,
                    lhs_args.join(" "),
                    fn_name,
                    bi,
                    rhs_args.join(" ")
                )
                .unwrap();
                writeln!(
                    s,
                    "  dsimp only [{}MonadicHighBlk{}Step, {}MonadicBlk{}Step]",
                    fn_name, bi, fn_name, bi
                )
                .unwrap();
                fmt_monadic_lens_unfold_tactic(&mut s, "  ", &used_lenses);
                emit_monadic_high_refines_tactics(&mut s, "  ", blk, &succ_refines_map, None);
                writeln!(s).unwrap();

                if !emitted_loops.is_empty() {
                    // Self-monotonicity of `<fn>MonadicHighBlk<bi>Step` for direct loop monotonicity.
                    let mut m_binders = Vec::new();
                    let mut m_lhs = Vec::new();
                    let mut m_rhs = Vec::new();
                    if step_needs_sym {
                        m_binders.push("(symAddr : SymId → BitVec 64)".to_string());
                        m_lhs.push("symAddr".to_string());
                        m_rhs.push("symAddr".to_string());
                    }
                    if step_needs_alloca {
                        m_binders.push("(allocaBase : AllocaId → BitVec 64)".to_string());
                        m_lhs.push("allocaBase".to_string());
                        m_rhs.push("allocaBase".to_string());
                    }
                    if step_needs_fuel {
                        m_binders.push("(f1 f2 : Nat)".to_string());
                        m_lhs.push("f1".to_string());
                        m_rhs.push("f2".to_string());
                    }
                    match &blk.term {
                        Term::Jump { target, .. } => {
                            let kty = fmt_monadic_cont_ty(&ir.blocks[*target].params);
                            m_binders.push(format!("(k1 k2 : {})", kty));
                            m_binders.push(format!(
                                "(hk : {})",
                                fmt_k_rel_ty("k1", "k2", *target, true)
                            ));
                            m_lhs.push("k1".to_string());
                            m_rhs.push("k2".to_string());
                        }
                        Term::CondBr { t_bid, f_bid, .. } => {
                            let kt_ty = fmt_monadic_cont_ty(&ir.blocks[*t_bid].params);
                            let kf_ty = fmt_monadic_cont_ty(&ir.blocks[*f_bid].params);
                            m_binders.push(format!("(kt1 kt2 : {})", kt_ty));
                            m_binders.push(format!(
                                "(hkt : {})",
                                fmt_k_rel_ty("kt1", "kt2", *t_bid, true)
                            ));
                            m_binders.push(format!("(kf1 kf2 : {})", kf_ty));
                            m_binders.push(format!(
                                "(hkf : {})",
                                fmt_k_rel_ty("kf1", "kf2", *f_bid, true)
                            ));
                            m_lhs.push("kt1".to_string());
                            m_lhs.push("kf1".to_string());
                            m_rhs.push("kt2".to_string());
                            m_rhs.push("kf2".to_string());
                        }
                        Term::Switch { cases, .. } => {
                            for tgt in switch_unique_targets(cases) {
                                let k1 = format!("k_b{}_1", tgt);
                                let k2 = format!("k_b{}_2", tgt);
                                let hk = format!("hk_b{}", tgt);
                                let kty = fmt_monadic_cont_ty(&ir.blocks[tgt].params);
                                m_binders.push(format!("({} {} : {})", k1, k2, kty));
                                m_binders.push(format!(
                                    "({} : {})",
                                    hk,
                                    fmt_k_rel_ty(&k1, &k2, tgt, true)
                                ));
                                m_lhs.push(k1);
                                m_rhs.push(k2);
                            }
                        }
                        _ => unreachable!(),
                    }
                    for (pi, &ty) in blk.params.iter().enumerate() {
                        let nm = format!("p{}", pi);
                        m_binders.push(format!("({} : {})", nm, lean_ty(ty)));
                        m_lhs.push(nm.clone());
                        m_rhs.push(nm);
                    }
                    writeln!(
                        s,
                        "private theorem {}MonadicHighBlk{}Step_mono {} :",
                        fn_name,
                        bi,
                        m_binders.join(" ")
                    )
                    .unwrap();
                    writeln!(
                        s,
                        "    VDec.Extract.MProgTypedRefines ({}MonadicHighBlk{}Step {}) ({}MonadicHighBlk{}Step {}) := by",
                        fn_name,
                        bi,
                        m_lhs.join(" "),
                        fn_name,
                        bi,
                        m_rhs.join(" ")
                    )
                    .unwrap();
                    writeln!(s, "  dsimp only [{}MonadicHighBlk{}Step]", fn_name, bi).unwrap();
                    emit_monadic_high_mono_tactics(&mut s, "  ", blk, &succ_refines_map);
                    writeln!(s).unwrap();
                }
            } else {
                writeln!(
                    s,
                    "private theorem {}MonadicHighBlk{}Step_eq {} :",
                    fn_name,
                    bi,
                    eq_binders.join(" ")
                )
                .unwrap();
                writeln!(
                    s,
                    "    {}MonadicHighBlk{}Step {} = {}MonadicBlk{}Step {} := by",
                    fn_name,
                    bi,
                    lhs_args.join(" "),
                    fn_name,
                    bi,
                    rhs_args.join(" ")
                )
                .unwrap();
                writeln!(
                    s,
                    "  dsimp only [{}MonadicHighBlk{}Step, {}MonadicBlk{}Step]",
                    fn_name, bi, fn_name, bi
                )
                .unwrap();
                fmt_monadic_lens_unfold_tactic(&mut s, "  ", &used_lenses);
                emit_monadic_high_eq_tactics(&mut s, "  ", blk, &hk_names, false);
                writeln!(s).unwrap();
            }
        }

        // Flat `Nat.rec` SCC record dispatcher (used uniformly for all cyclic SCCs, matching `monadic_emit`).
        let scc_fns_name = format!("{}MonadicHighScc{}Fns", fn_name, cyclic_scc_idx);
        let scc_run_name = format!("{}MonadicHighScc{}Run", fn_name, cyclic_scc_idx);
        let mon_scc_run_name = format!("{}MonadicScc{}Run", fn_name, cyclic_scc_idx);
        let scc_inv_name = format!("{}MonadicHighScc{}Inv", fn_name, cyclic_scc_idx);

        writeln!(s, "structure {} where", scc_fns_name).unwrap();
        for &bi in scc {
            writeln!(
                s,
                "  blk{} : {}",
                bi,
                fmt_monadic_cont_ty(&ir.blocks[bi].params)
            )
            .unwrap();
        }
        writeln!(s).unwrap();

        writeln!(
            s,
            "@[expose] def {} {}: Nat → {}",
            scc_run_name, ctx_bind_prefix, scc_fns_name
        )
        .unwrap();
        writeln!(s, "  | 0 => {{").unwrap();
        for &bi in scc {
            let p = ir.blocks[bi].params.len();
            if p == 0 {
                writeln!(s, "      blk{} := .fail", bi).unwrap();
            } else {
                writeln!(s, "      blk{} := fun {} => .fail", bi, vec!["_"; p].join(" ")).unwrap();
            }
        }
        writeln!(s, "    }}").unwrap();
        writeln!(s, "  | fuel + 1 =>").unwrap();
        writeln!(s, "    let prev := {} {}fuel", scc_run_name, ctx_arg_prefix).unwrap();
        writeln!(s, "    {{").unwrap();

        let fmt_high_scc_cont = |tgt: usize| -> String {
            if scc_set.contains(&tgt) {
                format!("prev.blk{}", tgt)
            } else {
                let mut parts = vec![format!("{}MonadicHighFuelBlk{}", fn_name, tgt)];
                parts.extend(ctx_args_full.iter().cloned());
                parts.push("fuel".to_string());
                format!("({})", parts.join(" "))
            }
        };

        for &bi in scc {
            let blk = &ir.blocks[bi];
            let analysis = analyze_block_with_mode(blk, true);
            let blk_has_call = monadic_block_has_call(blk);
            let step_needs_sym = monadic_block_uses_sym_directly(blk, &analysis.live)
                || (blk_has_call && plan.pass_sym);
            let step_needs_alloca = monadic_block_uses_alloca_directly(blk, &analysis.live)
                || (blk_has_call && plan.pass_alloca);
            let mut parts = vec![format!("{}MonadicHighBlk{}Step", fn_name, bi)];
            if step_needs_sym {
                parts.push("symAddr".to_string());
            }
            if step_needs_alloca {
                parts.push("allocaBase".to_string());
            }
            if blk_has_call {
                parts.push("fuel".to_string());
            }
            match &blk.term {
                Term::Jump { target, .. } => parts.push(fmt_high_scc_cont(*target)),
                Term::CondBr { t_bid, f_bid, .. } => {
                    parts.push(fmt_high_scc_cont(*t_bid));
                    parts.push(fmt_high_scc_cont(*f_bid));
                }
                Term::Switch { cases, .. } => {
                    for tgt in switch_unique_targets(cases) {
                        parts.push(fmt_high_scc_cont(tgt));
                    }
                }
                _ => unreachable!(),
            }
            writeln!(s, "      blk{} := {}", bi, parts.join(" ")).unwrap();
        }
        writeln!(s, "    }}\n").unwrap();

        for &bi in scc {
            let blk = &ir.blocks[bi];
            let mut blk_binders = ctx_binders_full.clone();
            blk_binders.push("(fuel : Nat)".to_string());
            let mut p_args = Vec::with_capacity(blk.params.len());
            for (pi, &ty) in blk.params.iter().enumerate() {
                let nm = format!("p{}", pi);
                blk_binders.push(format!("({} : {})", nm, lean_ty(ty)));
                p_args.push(nm);
            }
            let run_app = format!("({} {}fuel).blk{}", scc_run_name, ctx_arg_prefix, bi);
            writeln!(
                s,
                "@[expose] def {}MonadicHighFuelBlk{} {} : MProg (List Val) :=",
                fn_name,
                bi,
                blk_binders.join(" ")
            )
            .unwrap();
            writeln!(s, "  {}\n", fmt_app(&run_app, &p_args)).unwrap();
        }

        for &bi in scc {
            let blk = &ir.blocks[bi];
            let mut blk_binders = ctx_binders_full.clone();
            blk_binders.push("(fuel : Nat)".to_string());
            let mut zero_binders = ctx_binders_full.clone();
            let mut p_args = Vec::with_capacity(blk.params.len());
            for (pi, &ty) in blk.params.iter().enumerate() {
                let nm = format!("p{}", pi);
                let binder = format!("({} : {})", nm, lean_ty(ty));
                blk_binders.push(binder.clone());
                zero_binders.push(binder);
                p_args.push(nm);
            }
            let zero_binders_str = if zero_binders.is_empty() {
                String::new()
            } else {
                format!(" {}", zero_binders.join(" "))
            };
            let lhs_tail = if p_args.is_empty() {
                String::new()
            } else {
                format!(" {}", p_args.join(" "))
            };
            let analysis = analyze_block_with_mode(blk, true);
            let blk_has_call = monadic_block_has_call(blk);
            let step_needs_sym = monadic_block_uses_sym_directly(blk, &analysis.live)
                || (blk_has_call && plan.pass_sym);
            let step_needs_alloca = monadic_block_uses_alloca_directly(blk, &analysis.live)
                || (blk_has_call && plan.pass_alloca);
            let fmt_high_step_cont = |tgt: usize| -> String {
                let mut parts = vec![format!("{}MonadicHighFuelBlk{}", fn_name, tgt)];
                parts.extend(ctx_args_full.iter().cloned());
                parts.push("fuel".to_string());
                format!("({})", parts.join(" "))
            };
            let mut step_parts = vec![format!("{}MonadicHighBlk{}Step", fn_name, bi)];
            if step_needs_sym {
                step_parts.push("symAddr".to_string());
            }
            if step_needs_alloca {
                step_parts.push("allocaBase".to_string());
            }
            if blk_has_call {
                step_parts.push("fuel".to_string());
            }
            match &blk.term {
                Term::Jump { target, .. } => step_parts.push(fmt_high_step_cont(*target)),
                Term::CondBr { t_bid, f_bid, .. } => {
                    step_parts.push(fmt_high_step_cont(*t_bid));
                    step_parts.push(fmt_high_step_cont(*f_bid));
                }
                Term::Switch { cases, .. } => {
                    for tgt in switch_unique_targets(cases) {
                        step_parts.push(fmt_high_step_cont(tgt));
                    }
                }
                _ => unreachable!(),
            }
            writeln!(
                s,
                "theorem {}MonadicHighFuelBlk{}_zero{} :\n    {}MonadicHighFuelBlk{} {}0{} = .fail := rfl",
                fn_name, bi, zero_binders_str, fn_name, bi, ctx_arg_prefix, lhs_tail
            )
            .unwrap();
            writeln!(
                s,
                "theorem {}MonadicHighFuelBlk{}_step {} :\n    {}MonadicHighFuelBlk{} {}(fuel + 1){} = {}{} := rfl\n",
                fn_name,
                bi,
                blk_binders.join(" "),
                fn_name,
                bi,
                ctx_arg_prefix,
                lhs_tail,
                step_parts.join(" "),
                lhs_tail
            )
            .unwrap();
        }

        // Flat `Prop` structure + 1-line-per-block `induction fuel` theorem for this SCC.
        let scc_rel_suffix = if opts.typed_calls { "refines" } else { "eq" };
        let scc_thm_name = format!(
            "{}MonadicHighScc{}_{}",
            fn_name, cyclic_scc_idx, scc_rel_suffix
        );
        writeln!(
            s,
            "private structure {} {}(fuel : Nat) : Prop where",
            scc_inv_name, ctx_bind_prefix
        )
        .unwrap();
        for &bi in scc {
            let blk = &ir.blocks[bi];
            let mut pbinders = Vec::new();
            let mut pargs = Vec::new();
            for (pi, &ty) in blk.params.iter().enumerate() {
                let nm = format!("p{}", pi);
                pbinders.push(format!("({} : {})", nm, lean_ty(ty)));
                pargs.push(nm);
            }
            let lhs = fmt_app(
                &format!("({} {}fuel).blk{}", scc_run_name, ctx_arg_prefix, bi),
                &pargs,
            );
            let rhs = fmt_app(
                &format!("({} {}fuel).blk{}", mon_scc_run_name, ctx_arg_prefix, bi),
                &pargs,
            );
            let rel = if opts.typed_calls {
                format!("VDec.Extract.MProgTypedRefines ({}) ({})", lhs, rhs)
            } else {
                format!("{} = {}", lhs, rhs)
            };
            if pbinders.is_empty() {
                writeln!(s, "  h{} : {}", bi, rel).unwrap();
            } else {
                writeln!(s, "  h{} : ∀ {}, {}", bi, pbinders.join(" "), rel).unwrap();
            }
        }
        writeln!(s).unwrap();

        writeln!(
            s,
            "private theorem {} {}(fuel : Nat) :",
            scc_thm_name, ctx_bind_prefix
        )
        .unwrap();
        writeln!(s, "    {} {}fuel := by", scc_inv_name, ctx_arg_prefix).unwrap();
        writeln!(s, "  induction fuel with").unwrap();
        writeln!(s, "  | zero =>").unwrap();
        writeln!(s, "    exact {{").unwrap();
        let zero_pf = if opts.typed_calls {
            "VDec.Extract.MProgTypedRefines.refl _"
        } else {
            "rfl"
        };
        for &bi in scc {
            let p = ir.blocks[bi].params.len();
            if p == 0 {
                writeln!(s, "      h{} := {}", bi, zero_pf).unwrap();
            } else {
                writeln!(
                    s,
                    "      h{} := fun {} => {}",
                    bi,
                    vec!["_"; p].join(" "),
                    zero_pf
                )
                .unwrap();
            }
        }
        writeln!(s, "    }}").unwrap();
        writeln!(s, "  | succ fuel ih =>").unwrap();
        writeln!(s, "    exact {{").unwrap();

        let fmt_high_rec_cont = |tgt: usize| -> String {
            if scc_set.contains(&tgt) {
                format!("({} {}fuel).blk{}", scc_run_name, ctx_arg_prefix, tgt)
            } else {
                let mut parts = vec![format!("{}MonadicHighFuelBlk{}", fn_name, tgt)];
                parts.extend(ctx_args_full.iter().cloned());
                parts.push("fuel".to_string());
                format!("({})", parts.join(" "))
            }
        };
        let fmt_mon_rec_cont = |tgt: usize| -> String {
            if scc_set.contains(&tgt) {
                format!("({} {}fuel).blk{}", mon_scc_run_name, ctx_arg_prefix, tgt)
            } else {
                let mut parts = vec![format!("{}MonadicFuelBlk{}", fn_name, tgt)];
                parts.extend(ctx_args_full.iter().cloned());
                parts.push("fuel".to_string());
                format!("({})", parts.join(" "))
            }
        };
        let fmt_rec_ih = |tgt: usize| -> String {
            if scc_set.contains(&tgt) {
                format!("ih.h{}", tgt)
            } else {
                format!(
                    "({}MonadicHighFuelBlk{}_{} {}fuel)",
                    fn_name, tgt, scc_rel_suffix, ctx_arg_prefix
                )
            }
        };

        for &bi in scc {
            let blk = &ir.blocks[bi];
            let analysis = analyze_block_with_mode(blk, true);
            let blk_has_call = monadic_block_has_call(blk);
            let step_needs_sym = monadic_block_uses_sym_directly(blk, &analysis.live)
                || (blk_has_call && plan.pass_sym);
            let step_needs_alloca = monadic_block_uses_alloca_directly(blk, &analysis.live)
                || (blk_has_call && plan.pass_alloca);
            let pargs: Vec<String> = (0..blk.params.len()).map(|pi| format!("p{}", pi)).collect();
            let mut eq_args = Vec::new();
            if step_needs_sym {
                eq_args.push("symAddr".to_string());
            }
            if step_needs_alloca {
                eq_args.push("allocaBase".to_string());
            }
            if blk_has_call {
                eq_args.push("fuel".to_string());
            }
            match &blk.term {
                Term::Jump { target, .. } => {
                    eq_args.push(fmt_high_rec_cont(*target));
                    eq_args.push(fmt_mon_rec_cont(*target));
                    eq_args.push(fmt_rec_ih(*target));
                }
                Term::CondBr { t_bid, f_bid, .. } => {
                    eq_args.push(fmt_high_rec_cont(*t_bid));
                    eq_args.push(fmt_mon_rec_cont(*t_bid));
                    eq_args.push(fmt_rec_ih(*t_bid));
                    eq_args.push(fmt_high_rec_cont(*f_bid));
                    eq_args.push(fmt_mon_rec_cont(*f_bid));
                    eq_args.push(fmt_rec_ih(*f_bid));
                }
                Term::Switch { cases, .. } => {
                    for tgt in switch_unique_targets(cases) {
                        eq_args.push(fmt_high_rec_cont(tgt));
                        eq_args.push(fmt_mon_rec_cont(tgt));
                        eq_args.push(fmt_rec_ih(tgt));
                    }
                }
                _ => unreachable!(),
            }
            eq_args.extend(pargs.iter().cloned());
            let body = format!(
                "{}MonadicHighBlk{}Step_{} {}",
                fn_name,
                bi,
                scc_rel_suffix,
                eq_args.join(" ")
            );
            if pargs.is_empty() {
                writeln!(s, "      h{} := {}", bi, body).unwrap();
            } else {
                writeln!(s, "      h{} := fun {} => {}", bi, pargs.join(" "), body).unwrap();
            }
        }
        writeln!(s, "    }}\n").unwrap();

        for &bi in scc {
            let blk = &ir.blocks[bi];
            let mut blk_binders = ctx_binders_full.clone();
            blk_binders.push("(fuel : Nat)".to_string());
            let mut call_args = ctx_args_full.clone();
            call_args.push("fuel".to_string());
            let mut pargs = Vec::new();
            for (pi, &ty) in blk.params.iter().enumerate() {
                let nm = format!("p{}", pi);
                blk_binders.push(format!("({} : {})", nm, lean_ty(ty)));
                call_args.push(nm.clone());
                pargs.push(nm);
            }
            writeln!(
                s,
                "private theorem {}MonadicHighFuelBlk{}_{} {} :",
                fn_name,
                bi,
                scc_rel_suffix,
                blk_binders.join(" ")
            )
            .unwrap();
            if opts.typed_calls {
                writeln!(
                    s,
                    "    VDec.Extract.MProgTypedRefines ({}MonadicHighFuelBlk{} {}) ({}MonadicFuelBlk{} {}) :=",
                    fn_name,
                    bi,
                    call_args.join(" "),
                    fn_name,
                    bi,
                    call_args.join(" ")
                )
                .unwrap();
            } else {
                writeln!(
                    s,
                    "    {}MonadicHighFuelBlk{} {} = {}MonadicFuelBlk{} {} :=",
                    fn_name,
                    bi,
                    call_args.join(" "),
                    fn_name,
                    bi,
                    call_args.join(" ")
                )
                .unwrap();
            }
            let proj = format!("({} {}fuel).h{}", scc_thm_name, ctx_arg_prefix, bi);
            writeln!(s, "  {}\n", fmt_app(&proj, &pargs)).unwrap();
        }

        if opts.typed_calls && !emitted_loops.is_empty() {
            let scc_mono_inv = format!("{}MonadicHighScc{}MonoInv", fn_name, cyclic_scc_idx);
            let scc_mono_thm = format!("{}MonadicHighScc{}_mono", fn_name, cyclic_scc_idx);
            writeln!(
                s,
                "private structure {} {}(f1 f2 : Nat) : Prop where",
                scc_mono_inv, ctx_bind_prefix
            )
            .unwrap();
            for &bi in scc {
                let blk = &ir.blocks[bi];
                let mut pbinders = Vec::new();
                let mut pargs = Vec::new();
                for (pi, &ty) in blk.params.iter().enumerate() {
                    let nm = format!("p{}", pi);
                    pbinders.push(format!("({} : {})", nm, lean_ty(ty)));
                    pargs.push(nm);
                }
                let lhs = fmt_app(
                    &format!("({} {}f1).blk{}", scc_run_name, ctx_arg_prefix, bi),
                    &pargs,
                );
                let rhs = fmt_app(
                    &format!("({} {}f2).blk{}", scc_run_name, ctx_arg_prefix, bi),
                    &pargs,
                );
                let rel = format!("VDec.Extract.MProgTypedRefines ({}) ({})", lhs, rhs);
                if pbinders.is_empty() {
                    writeln!(s, "  h{} : {}", bi, rel).unwrap();
                } else {
                    writeln!(s, "  h{} : ∀ {}, {}", bi, pbinders.join(" "), rel).unwrap();
                }
            }
            writeln!(s).unwrap();

            writeln!(
                s,
                "private theorem {} {}(f1 f2 : Nat) (hle : f1 ≤ f2) :",
                scc_mono_thm, ctx_bind_prefix
            )
            .unwrap();
            writeln!(s, "    {} {}f1 f2 := by", scc_mono_inv, ctx_arg_prefix).unwrap();
            writeln!(s, "  induction f1 generalizing f2 with").unwrap();
            writeln!(s, "  | zero =>").unwrap();
            writeln!(s, "    exact {{").unwrap();
            for &bi in scc {
                let p = ir.blocks[bi].params.len();
                if p == 0 {
                    writeln!(s, "      h{} := .fail_left _", bi).unwrap();
                } else {
                    writeln!(
                        s,
                        "      h{} := fun {} => .fail_left _",
                        bi,
                        vec!["_"; p].join(" ")
                    )
                    .unwrap();
                }
            }
            writeln!(s, "    }}").unwrap();
            writeln!(s, "  | succ f1 ih =>").unwrap();
            writeln!(s, "    cases f2 with").unwrap();
            writeln!(s, "    | zero => omega").unwrap();
            writeln!(s, "    | succ f2 =>").unwrap();
            writeln!(s, "      have ih' := ih f2 (by omega)").unwrap();
            writeln!(s, "      exact {{").unwrap();

            let fmt_high_cont_at = |tgt: usize, fv: &str| -> String {
                if scc_set.contains(&tgt) {
                    format!("({} {}{}).blk{}", scc_run_name, ctx_arg_prefix, fv, tgt)
                } else {
                    let mut parts = vec![format!("{}MonadicHighFuelBlk{}", fn_name, tgt)];
                    parts.extend(ctx_args_full.iter().cloned());
                    parts.push(fv.to_string());
                    format!("({})", parts.join(" "))
                }
            };
            let fmt_mono_ih = |tgt: usize| -> String {
                if scc_set.contains(&tgt) {
                    format!("ih'.h{}", tgt)
                } else {
                    let p = ir.blocks[tgt].params.len();
                    if p == 0 {
                        format!("({}MonadicHighFuelBlk{}_mono (by omega))", fn_name, tgt)
                    } else {
                        let xs: Vec<String> = (0..p).map(|i| format!("_q{}", i)).collect();
                        format!(
                            "(fun {} => {}MonadicHighFuelBlk{}_mono (by omega))",
                            xs.join(" "),
                            fn_name,
                            tgt
                        )
                    }
                }
            };

            for &bi in scc {
                let blk = &ir.blocks[bi];
                let analysis = analyze_block_with_mode(blk, true);
                let blk_has_call = monadic_block_has_call(blk);
                let step_needs_sym = monadic_block_uses_sym_directly(blk, &analysis.live)
                    || (blk_has_call && plan.pass_sym);
                let step_needs_alloca = monadic_block_uses_alloca_directly(blk, &analysis.live)
                    || (blk_has_call && plan.pass_alloca);
                let pargs: Vec<String> = (0..blk.params.len()).map(|pi| format!("p{}", pi)).collect();
                let mut m_args = Vec::new();
                if step_needs_sym {
                    m_args.push("symAddr".to_string());
                }
                if step_needs_alloca {
                    m_args.push("allocaBase".to_string());
                }
                if blk_has_call {
                    m_args.push("f1".to_string());
                    m_args.push("f2".to_string());
                }
                match &blk.term {
                    Term::Jump { target, .. } => {
                        m_args.push(fmt_high_cont_at(*target, "f1"));
                        m_args.push(fmt_high_cont_at(*target, "f2"));
                        m_args.push(fmt_mono_ih(*target));
                    }
                    Term::CondBr { t_bid, f_bid, .. } => {
                        m_args.push(fmt_high_cont_at(*t_bid, "f1"));
                        m_args.push(fmt_high_cont_at(*t_bid, "f2"));
                        m_args.push(fmt_mono_ih(*t_bid));
                        m_args.push(fmt_high_cont_at(*f_bid, "f1"));
                        m_args.push(fmt_high_cont_at(*f_bid, "f2"));
                        m_args.push(fmt_mono_ih(*f_bid));
                    }
                    Term::Switch { cases, .. } => {
                        for tgt in switch_unique_targets(cases) {
                            m_args.push(fmt_high_cont_at(tgt, "f1"));
                            m_args.push(fmt_high_cont_at(tgt, "f2"));
                            m_args.push(fmt_mono_ih(tgt));
                        }
                    }
                    _ => unreachable!(),
                }
                m_args.extend(pargs.iter().cloned());
                let body = format!(
                    "{}MonadicHighBlk{}Step_mono {}",
                    fn_name,
                    bi,
                    m_args.join(" ")
                );
                if pargs.is_empty() {
                    writeln!(s, "        h{} := {}", bi, body).unwrap();
                } else {
                    writeln!(s, "        h{} := fun {} => {}", bi, pargs.join(" "), body).unwrap();
                }
            }
            writeln!(s, "      }}\n").unwrap();

            for &bi in scc {
                let blk = &ir.blocks[bi];
                let mut m_binders = Vec::new();
                let mut m_ctx = Vec::new();
                if plan.pass_sym {
                    m_binders.push("{symAddr : SymId → BitVec 64}".to_string());
                    m_ctx.push("symAddr".to_string());
                }
                if plan.pass_alloca {
                    m_binders.push("{allocaBase : AllocaId → BitVec 64}".to_string());
                    m_ctx.push("allocaBase".to_string());
                }
                m_binders.push("{f1 f2 : Nat}".to_string());
                let mut pargs = Vec::with_capacity(blk.params.len());
                for (pi, &ty) in blk.params.iter().enumerate() {
                    let nm = format!("p{}", pi);
                    m_binders.push(format!("{{{} : {}}}", nm, lean_ty(ty)));
                    pargs.push(nm);
                }
                m_binders.push("(hle : f1 ≤ f2)".to_string());
                let mut lhs_m = m_ctx.clone();
                lhs_m.push("f1".to_string());
                lhs_m.extend(pargs.iter().cloned());
                let mut rhs_m = m_ctx;
                rhs_m.push("f2".to_string());
                rhs_m.extend(pargs.iter().cloned());
                writeln!(
                    s,
                    "private theorem {}MonadicHighFuelBlk{}_mono {} :",
                    fn_name,
                    bi,
                    m_binders.join(" ")
                )
                .unwrap();
                writeln!(
                    s,
                    "    VDec.Extract.MProgTypedRefines ({}MonadicHighFuelBlk{} {}) ({}MonadicHighFuelBlk{} {}) :=",
                    fn_name,
                    bi,
                    lhs_m.join(" "),
                    fn_name,
                    bi,
                    rhs_m.join(" ")
                )
                .unwrap();
                let proj = format!("({} {}f1 f2 hle).h{}", scc_mono_thm, ctx_arg_prefix, bi);
                writeln!(s, "  {}\n", fmt_app(&proj, &pargs)).unwrap();
            }
        }

        cyclic_scc_idx += 1;
    }

    // 3. Top-level `<fn>MonadicHighFuel` and `<fn>MonadicHigh_{eq,refines}` with DWARF parameter names.
    let mut top_binders = ctx_binders_full.clone();
    let mut top_args = ctx_args_full.clone();
    top_binders.push("(fuel : Nat)".to_string());
    top_args.push("fuel".to_string());
    for (ai, &ty) in ir.params.iter().enumerate() {
        top_binders.push(format!("({} : {})", param_names[ai], lean_ty(ty)));
        top_args.push(param_names[ai].clone());
    }

    writeln!(
        s,
        "@[expose] def {}MonadicHighFuel {} : MProg (List Val) :=",
        fn_name,
        top_binders.join(" ")
    )
    .unwrap();
    writeln!(
        s,
        "  {}MonadicHighFuelBlk{} {}\n",
        fn_name,
        ir.entry,
        top_args.join(" ")
    )
    .unwrap();

    if opts.typed_calls {
        writeln!(
            s,
            "theorem {}MonadicHigh_refines {} :",
            fn_name,
            top_binders.join(" ")
        )
        .unwrap();
        writeln!(
            s,
            "    VDec.Extract.MProgTypedRefines ({}MonadicHighFuel {}) ({}MonadicFuel {}) :=",
            fn_name,
            top_args.join(" "),
            fn_name,
            top_args.join(" ")
        )
        .unwrap();
        writeln!(
            s,
            "  {}MonadicHighFuelBlk{}_refines {}\n",
            fn_name,
            ir.entry,
            top_args.join(" ")
        )
        .unwrap();
    } else {
        writeln!(
            s,
            "theorem {}MonadicHigh_eq {} :",
            fn_name,
            top_binders.join(" ")
        )
        .unwrap();
        writeln!(
            s,
            "    {}MonadicHighFuel {} = {}MonadicFuel {} :=",
            fn_name,
            top_args.join(" "),
            fn_name,
            top_args.join(" ")
        )
        .unwrap();
        writeln!(
            s,
            "  {}MonadicHighFuelBlk{}_eq {}\n",
            fn_name,
            ir.entry,
            top_args.join(" ")
        )
        .unwrap();
    }

    // Direct `<fn>MonadicHigh_eval_{eq,refines}` bridging directly to
    // `evalMonadicFuel <fn>IR ... <fn>IR.entry [...]`.
    let mut eval_binders = vec![
        "(symAddr : SymId → BitVec 64)".to_string(),
        "(allocaBase : AllocaId → BitVec 64)".to_string(),
        "(fuel : Nat)".to_string(),
    ];
    let mut fuel_eq_args = vec![
        "symAddr".to_string(),
        "allocaBase".to_string(),
        "fuel".to_string(),
    ];
    let mut entry_vals = Vec::with_capacity(ir.params.len());
    for (ai, &ty) in ir.params.iter().enumerate() {
        let aname = &param_names[ai];
        eval_binders.push(format!("({} : {})", aname, lean_ty(ty)));
        fuel_eq_args.push(aname.clone());
        entry_vals.push(fmt_val_ctor_high(ty, aname));
    }
    if opts.typed_calls {
        writeln!(
            s,
            "theorem {}MonadicHigh_eval_refines {} :",
            fn_name,
            eval_binders.join(" ")
        )
        .unwrap();
        writeln!(s, "    VDec.Extract.MProgTypedRefines").unwrap();
        writeln!(
            s,
            "      ({}MonadicHighFuel {})",
            fn_name,
            top_args.join(" ")
        )
        .unwrap();
        writeln!(
            s,
            "      (evalMonadicFuel {}IR symAddr allocaBase fuel {}IR.entry [{}]) :=",
            fn_name,
            fn_name,
            entry_vals.join(", ")
        )
        .unwrap();
        writeln!(
            s,
            "  ({}MonadicHigh_refines {}).trans (VDec.Extract.MProgTypedRefines.of_eq ({}MonadicFuel_eq {}).symm)\n",
            fn_name,
            top_args.join(" "),
            fn_name,
            fuel_eq_args.join(" ")
        )
        .unwrap();
    } else {
        writeln!(
            s,
            "theorem {}MonadicHigh_eval_eq {} :",
            fn_name,
            eval_binders.join(" ")
        )
        .unwrap();
        writeln!(
            s,
            "    evalMonadicFuel {}IR symAddr allocaBase fuel {}IR.entry [{}] =",
            fn_name,
            fn_name,
            entry_vals.join(", ")
        )
        .unwrap();
        writeln!(
            s,
            "      {}MonadicHighFuel {} :=",
            fn_name,
            top_args.join(" ")
        )
        .unwrap();
        writeln!(
            s,
            "  ({}MonadicFuel_eq {}).trans ({}MonadicHigh_eq {}).symm\n",
            fn_name,
            fuel_eq_args.join(" "),
            fn_name,
            top_args.join(" ")
        )
        .unwrap();
    }

    // 4. Kernel-checked `MProgTypedRefines` bridge theorems for every emitted `whileStepM` loop.
    if !emitted_loops.is_empty() {
        if !opts.typed_calls {
            emit_eval_monadic_fuel_mono(&mut s, fn_name);
            let mut mono_blks: BTreeSet<usize> = BTreeSet::new();
            for (_, mb) in &emitted_loops {
                mono_blks.insert(mb.header);
                match &mb.exit_kind {
                    LoopExitKind::RetDirect { .. } => {}
                    LoopExitKind::SingleExitBlock(e) => {
                        mono_blks.insert(*e);
                    }
                    LoopExitKind::MultiExit { exit_blocks, .. } => {
                        for &e in exit_blocks {
                            mono_blks.insert(e);
                        }
                    }
                }
            }
            for bi in mono_blks {
                emit_monadic_high_fuel_blk_mono(&mut s, fn_name, bi, ir, plan);
            }
        }
        for (suffix, mb) in &emitted_loops {
            emit_monadic_high_loop_refines(
                &mut s,
                fn_name,
                suffix,
                mb,
                ir,
                plan,
                &blk_scc_idx,
                opts.typed_calls,
            )?;
        }
    }

    Ok(s)
}

/// Emit the unified Monadic HighIR section layered above `--emit-monadic`.
///
/// Works on all monadic-eligible `IrFn`s (escaped stack `allocas`, `AllocaAddr`,
/// direct/indirect calls, tail calls, `Undef64`, `Unreachable`, and `argCount ≤ 8`).
#[cfg_attr(not(test), allow(dead_code))]
pub fn emit_monadic_high_section(
    fn_name: &str,
    ir: &IrFn,
    opts: &HighEmitOptions<'_>,
) -> Result<String> {
    emit_monadic_high_section_with_sharding(fn_name, ir, opts, false)
}

/// Sharding-aware variant of [`emit_monadic_high_section`].
///
/// When `sharded == true`, aligns proof unfolding and `<fn>MonadicBlk<i>Step` arity
/// with `monadic_emit::emit_monadic_section_with_sharding(..., true)` (`--shards > 1`).
pub fn emit_monadic_high_section_with_sharding(
    fn_name: &str,
    ir: &IrFn,
    opts: &HighEmitOptions<'_>,
    sharded: bool,
) -> Result<String> {
    let plan = crate::monadic_emit::validate_monadic_ir(ir)?;
    if plan.needs_fuel {
        emit_monadic_high_fuel(fn_name, ir, &plan, opts, sharded)
    } else {
        emit_monadic_high_acyclic(fn_name, ir, &plan, opts, sharded)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dwarf_hints::{DwarfHints, parse_struct_spec};

    #[test]
    fn fuses_flags_cleans_casts_and_names_params_on_acyclic_dag() {
        // Entry block: compare (a0.truncate 32) < 0x61#32 via SubFlags32 + CC; return a1 or a0+a1.
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64, ParamTy::I64],
                    ops: vec![
                        Op::Pure(PureOp::Trunc64to32, vec![1]),     // id 2: p0.truncate 32
                        Op::Pure(PureOp::Zext32to64, vec![0]),      // id 3: id2.zeroExtend 64
                        Op::Pure(PureOp::Trunc64to32, vec![0]),     // id 4: redundant -> id2!
                        Op::Pure(PureOp::Const32(0x61), vec![]),    // id 5: 0x61#32 (inlined)
                        Op::Pure(PureOp::SubFlags32, vec![1, 0]),   // id 6: fused SubFlags32
                    ],
                    term: Term::CondBr {
                        cond: Cond::Flags(CondCode::CC, 0),
                        t_bid: 1,
                        t_args: vec![5], // p1
                        f_bid: 2,
                        f_args: vec![6, 5], // p0, p1
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![ParamTy::I64],
                    ops: vec![],
                    term: Term::Ret(vec![0]),
                },
                BasicBlock {
                    id: 2,
                    params: vec![ParamTy::I64, ParamTy::I64],
                    ops: vec![Op::Pure(PureOp::Add64, vec![1, 0])],
                    term: Term::Ret(vec![0]),
                },
            ],
        };

        let mut hints = DwarfHints::default();
        hints.param_names = vec!["ch".into(), "acc".into()];
        let opts = HighEmitOptions {
            hints: &hints,
            emit_lenses: false,
            rodata: None,
            typed_calls: false,
        };
        let code = emit_high_section("demo", &ir, &opts).unwrap();
        assert!(code.contains("def demoHigh (ch : BitVec 64) (acc : BitVec 64) : BitVec 64"));
        assert!(code.contains("if v2 < 0x61#32 then"));
        assert!(!code.contains("subPState"), "flag producer should be fully fused:\n{}", code);
        assert!(!code.contains("let v5 : BitVec 32 := 0x61#32"), "const literal should be inlined");
        assert!(code.contains("theorem demoHigh_eq_pure"));
        assert!(code.contains("vdec_fuse"));
    }

    #[test]
    fn rewrites_struct_field_reads_and_writes_with_lenses() {
        // RW acyclic function: ctr->total = ctr->total + delta
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![BasicBlock {
                id: 0,
                params: vec![ParamTy::I64, ParamTy::I64],
                ops: vec![
                    Op::Pure(PureOp::Const64(8), vec![]),       // id 2: 8#64
                    Op::Pure(PureOp::Add64, vec![2, 0]),        // id 3: ctr + 8#64
                    Op::Load {
                        width: MemWidth::X64,
                        signed: false,
                        out64: true,
                        addr: 0,
                    }, // id 4: load [ctr + 8]
                    Op::Pure(PureOp::Add64, vec![0, 3]),        // id 5: total + delta
                    Op::Store {
                        width: MemWidth::X64,
                        addr: 2,
                        val: 0,
                    },
                ],
                term: Term::Ret(vec![0]),
            }],
        };

        let mut hints = DwarfHints::default();
        hints.param_names = vec!["ctr".into(), "delta".into()];
        let sh = parse_struct_spec("Counter(16):tag@0:u32,flags@4:u32,total@8:u64").unwrap();
        hints.structs.insert(sh.name.clone(), sh);
        hints.param_structs.insert(0, "Counter".into());

        let opts = HighEmitOptions {
            hints: &hints,
            emit_lenses: true,
            rodata: None,
            typed_calls: false,
        };
        let code = emit_high_section("bump", &ir, &opts).unwrap();
        assert!(code.contains("VDec.High.readFieldRW Counter.totalLens ro rw ctr"));
        assert!(code.contains("VDec.High.writeFieldRW Counter.totalLens rw ctr"));
        assert!(code.contains("theorem bumpHigh_eq_pure"));
        assert!(code.contains("VDec.High.readFieldRW, VDec.High.writeFieldRW, Counter.totalLens"));
    }

    #[test]
    fn emits_while_fuel_helper_and_induction_eq_for_natural_loop() {
        // Natural 1-block self-loop: count down n until n == 0.
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64, ParamTy::I64],
                    ops: vec![],
                    term: Term::CondBr {
                        cond: Cond::EqZero64(0),
                        t_bid: 2,
                        t_args: vec![1],
                        f_bid: 1,
                        f_args: vec![1, 0],
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![ParamTy::I64, ParamTy::I64],
                    ops: vec![
                        Op::Pure(PureOp::Const64(1), vec![]),     // id 2
                        Op::Pure(PureOp::Add64, vec![2, 0]),      // id 3: acc + 1
                        Op::Pure(PureOp::Sub64, vec![2, 1]),      // id 4: n - 1
                        Op::Pure(PureOp::SubFlags64, vec![3, 2]), // id 5: cmp n, 1
                    ],
                    term: Term::CondBr {
                        cond: Cond::Flags(CondCode::NE, 0),
                        t_bid: 1,
                        t_args: vec![2, 1],
                        f_bid: 2,
                        f_args: vec![2],
                    },
                },
                BasicBlock {
                    id: 2,
                    params: vec![ParamTy::I64],
                    ops: vec![],
                    term: Term::Ret(vec![0]),
                },
            ],
        };

        let mut hints = DwarfHints::default();
        hints.param_names = vec!["acc".into(), "n".into()];
        let opts = HighEmitOptions {
            hints: &hints,
            emit_lenses: false,
            rodata: None,
            typed_calls: false,
        };
        let code = emit_high_section("countdown", &ir, &opts).unwrap();
        assert!(code.contains("VDec.High.whileFuel"));
        assert!(code.contains("def countdownHighLoop"));
        assert!(code.contains("def countdownHighFuel (fuel : Nat) (acc : BitVec 64) (n : BitVec 64)"));
        assert!(code.contains("theorem countdownHigh_eq_pure"));
        assert!(code.contains("induction fuel with"));
        assert!(code.contains("vdec_fuse"));
        assert!(!code.contains("mutual"), "cyclic HighIR must not emit mutual:\n{}", code);
    }

    #[test]
    fn structures_multiblock_if_break_continue_loop_into_while_step_fuel() {
        // 5-block CFG with a 3-block natural loop {1, 2, 3} supporting `if`/`break`/`continue`:
        //   0 (entry): jump 1 (acc, i, limit)
        //   1 (header): if i < limit -> 2 else -> 4 (exit)
        //   2 (body):   if i == 5 -> 4 (break) else -> 3
        //   3 (branch): if (i &&& 1) == 0 -> 1(acc, i+1, limit) else -> 1(acc+i, i+1, limit)
        //   4 (exit):   ret acc
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64],
                    ops: vec![],
                    term: Term::Jump {
                        target: 1,
                        args: vec![2, 1, 0],
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64], // p0=acc(2), p1=i(1), p2=limit(0)
                    ops: vec![
                        Op::Pure(PureOp::SubFlags64, vec![1, 0]), // id 3: cmp i, limit
                    ],
                    term: Term::CondBr {
                        cond: Cond::Flags(CondCode::CC, 0),
                        t_bid: 2,
                        t_args: vec![3, 2, 1],
                        f_bid: 4,
                        f_args: vec![3],
                    },
                },
                BasicBlock {
                    id: 2,
                    params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64], // p0=acc(2), p1=i(1), p2=limit(0)
                    ops: vec![
                        Op::Pure(PureOp::Const64(5), vec![]),     // id 3: 5
                        Op::Pure(PureOp::SubFlags64, vec![2, 0]), // id 4: cmp i, 5
                    ],
                    term: Term::CondBr {
                        cond: Cond::Flags(CondCode::EQ, 0),
                        t_bid: 4, // early break!
                        t_args: vec![4],
                        f_bid: 3,
                        f_args: vec![4, 3, 2],
                    },
                },
                BasicBlock {
                    id: 3,
                    params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64], // p0=acc, p1=i, p2=limit
                    ops: vec![
                        Op::Pure(PureOp::Const64(1), vec![]),     // id 3: 1
                        Op::Pure(PureOp::Add64, vec![2, 0]),      // id 4: i + 1
                        Op::Pure(PureOp::Add64, vec![4, 3]),      // id 5: acc + i
                        Op::Pure(PureOp::AndFlags64, vec![4, 2]), // id 6: tst i, 1
                    ],
                    term: Term::CondBr {
                        cond: Cond::Flags(CondCode::EQ, 0),
                        t_bid: 1, // continue (even: keep acc)
                        t_args: vec![6, 2, 4],
                        f_bid: 1, // continue (odd: acc + i)
                        f_args: vec![1, 2, 4],
                    },
                },
                BasicBlock {
                    id: 4,
                    params: vec![ParamTy::I64],
                    ops: vec![],
                    term: Term::Ret(vec![0]),
                },
            ],
        };

        let mut hints = DwarfHints::default();
        hints.param_names = vec!["acc".into(), "i".into(), "limit".into()];
        let opts = HighEmitOptions {
            hints: &hints,
            emit_lenses: false,
            rodata: None,
            typed_calls: false,
        };
        let code = emit_high_section("loop_bc", &ir, &opts).unwrap();
        assert!(code.contains("VDec.High.whileStepFuel"), "expected whileStepFuel:\n{}", code);
        assert!(code.contains("def loop_bcHighLoopStep"), "expected loop step:\n{}", code);
        assert!(code.contains("def loop_bcHighLoop "), "expected loop wrapper:\n{}", code);
        assert!(code.contains("some (.cont "), "expected .cont for continue/back-edge:\n{}", code);
        assert!(code.contains("some (.done "), "expected .done for break/exit:\n{}", code);
        assert!(code.contains("theorem loop_bcHighLoop_eq"), "expected loop eq theorem:\n{}", code);
        assert!(code.contains("VDec.High.whileStepFuel_eq_of_rec_le_k"), "expected whileStepFuel_eq_of_rec_le_k:\n{}", code);
        assert!(code.contains("structure loop_bcHighScc0Fns"), "expected non-mutual SCC record:\n{}", code);
        assert!(code.contains("def loop_bcHighScc0Run"), "expected non-mutual SCC Nat.rec runner:\n{}", code);
        assert!(code.contains("theorem loop_bcHigh_eq_pure"), "expected High_eq_pure:\n{}", code);
        assert!(!code.contains("mutual"), "must not emit mutual:\n{}", code);
    }

    #[test]
    fn detects_nested_natural_loops_via_dominator_tree() {
        // 6-block nested loop CFG:
        //   0 (entry) -> 1 (outer header)
        //   1 (outer header): if outer == 0 -> 5 (exit) else -> 2 (inner header)
        //   2 (inner header): if inner == 0 -> 4 (outer latch) else -> 3 (inner body)
        //   3 (inner body):   inner-1, acc+1 -> 2 (inner back-edge)
        //   4 (outer latch):  outer-1 -> 1 (outer back-edge)
        //   5 (exit):         ret acc
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64],
                    ops: vec![],
                    term: Term::Jump {
                        target: 1,
                        args: vec![2, 1, 0],
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64], // acc(2), outer(1), n(0)
                    ops: vec![],
                    term: Term::CondBr {
                        cond: Cond::EqZero64(1),
                        t_bid: 5,
                        t_args: vec![2],
                        f_bid: 2,
                        f_args: vec![2, 1, 0, 0], // acc, outer, n, inner=n
                    },
                },
                BasicBlock {
                    id: 2,
                    params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64, ParamTy::I64], // acc(3), outer(2), n(1), inner(0)
                    ops: vec![],
                    term: Term::CondBr {
                        cond: Cond::EqZero64(0),
                        t_bid: 4,
                        t_args: vec![3, 2, 1],
                        f_bid: 3,
                        f_args: vec![3, 2, 1, 0],
                    },
                },
                BasicBlock {
                    id: 3,
                    params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64, ParamTy::I64],
                    ops: vec![
                        Op::Pure(PureOp::Const64(1), vec![]), // id 4: 1
                        Op::Pure(PureOp::Add64, vec![4, 0]),  // id 5: acc + 1
                        Op::Pure(PureOp::Sub64, vec![2, 1]),  // id 6: inner - 1
                    ],
                    term: Term::Jump {
                        target: 2,
                        args: vec![1, 5, 4, 0],
                    },
                },
                BasicBlock {
                    id: 4,
                    params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64],
                    ops: vec![
                        Op::Pure(PureOp::Const64(1), vec![]), // id 3: 1
                        Op::Pure(PureOp::Sub64, vec![2, 0]),  // id 4: outer - 1
                    ],
                    term: Term::Jump {
                        target: 1,
                        args: vec![4, 0, 2],
                    },
                },
                BasicBlock {
                    id: 5,
                    params: vec![ParamTy::I64],
                    ops: vec![],
                    term: Term::Ret(vec![0]),
                },
            ],
        };

        let (dom, forest) = detect_natural_loop_forest(&ir);
        assert!(dom.dominates(0, 1));
        assert!(dom.dominates(1, 2));
        assert!(dom.dominates(1, 4));
        assert!(dom.dominates(2, 3));
        assert!(dom.dominates(2, 4));
        assert!(!dom.dominates(3, 4));

        assert_eq!(forest.len(), 2, "expected 2 nested natural loops: {:?}", forest);
        // Innermost first: header 2, body {2, 3}, depth 1, parent Some(1)
        assert_eq!(forest[0].header, 2);
        assert_eq!(forest[0].latches, vec![3]);
        assert_eq!(forest[0].body, BTreeSet::from([2, 3]));
        assert_eq!(forest[0].depth, 1);
        assert_eq!(forest[0].parent, Some(1));
        // Outermost second: header 1, body {1, 2, 3, 4}, depth 0, children [0]
        assert_eq!(forest[1].header, 1);
        assert_eq!(forest[1].latches, vec![4]);
        assert_eq!(forest[1].body, BTreeSet::from([1, 2, 3, 4]));
        assert_eq!(forest[1].depth, 0);
        assert_eq!(forest[1].parent, None);
        assert_eq!(forest[1].children, vec![0]);

        let hints = DwarfHints::default();
        let opts = HighEmitOptions {
            hints: &hints,
            emit_lenses: false,
            rodata: None,
            typed_calls: false,
        };
        let code = emit_high_section("nested", &ir, &opts).unwrap();
        assert!(code.contains("def nestedHighLoop"), "inner loop should be structured:\n{}", code);
        assert!(code.contains("structure nestedHighScc0Fns"));
        assert!(code.contains("theorem nestedHigh_eq_pure"));
        assert!(!code.contains("mutual"), "must not emit mutual:\n{}", code);
    }

    #[test]
    fn forty_block_cyclic_cfg_emits_zero_mutual_blocks() {
        // 40-block cyclic CFG: entry 0 -> 38-block loop chain 1..=38 -> exit 39.
        let mut blocks = Vec::with_capacity(40);
        blocks.push(BasicBlock {
            id: 0,
            params: vec![ParamTy::I64],
            ops: vec![],
            term: Term::Jump {
                target: 1,
                args: vec![0],
            },
        });
        for bi in 1..38 {
            blocks.push(BasicBlock {
                id: bi,
                params: vec![ParamTy::I64],
                ops: vec![
                    Op::Pure(PureOp::Const64(1), vec![]),
                    Op::Pure(PureOp::Sub64, vec![1, 0]),
                ],
                term: Term::CondBr {
                    cond: Cond::EqZero64(0),
                    t_bid: 39,
                    t_args: vec![0],
                    f_bid: bi + 1,
                    f_args: vec![0],
                },
            });
        }
        // Latch block 38 jumps back to header 1.
        blocks.push(BasicBlock {
            id: 38,
            params: vec![ParamTy::I64],
            ops: vec![
                Op::Pure(PureOp::Const64(1), vec![]),
                Op::Pure(PureOp::Sub64, vec![1, 0]),
            ],
            term: Term::CondBr {
                cond: Cond::EqZero64(0),
                t_bid: 39,
                t_args: vec![0],
                f_bid: 1,
                f_args: vec![0],
            },
        });
        blocks.push(BasicBlock {
            id: 39,
            params: vec![ParamTy::I64],
            ops: vec![],
            term: Term::Ret(vec![0]),
        });

        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks,
        };
        let hints = DwarfHints::default();
        let opts = HighEmitOptions {
            hints: &hints,
            emit_lenses: false,
            rodata: None,
            typed_calls: false,
        };

        let high_code = emit_high_section("big_cfg", &ir, &opts).unwrap();
        assert!(!high_code.contains("mutual"), "40-block cyclic HighIR must emit zero mutual blocks");
        assert!(high_code.contains("structure big_cfgHighScc0Fns"));
        assert!(high_code.contains("def big_cfgHighScc0Run"));
        assert!(high_code.contains("private structure big_cfgHighScc0Inv"));
        assert!(high_code.contains("def big_cfgHighFuel"));
        assert!(high_code.contains("theorem big_cfgHigh_eq_pure"));
        assert!(high_code.contains("VDec.High.whileStepFuel"));

        assert!(can_emit_monadic_high(&ir));
        let mon_code = emit_monadic_high_section("big_cfg", &ir, &opts).unwrap();
        assert!(!mon_code.contains("mutual"), "40-block cyclic Monadic HighIR must emit zero mutual blocks");
        assert!(mon_code.contains("structure big_cfgMonadicHighScc0Fns"));
        assert!(mon_code.contains("def big_cfgMonadicHighScc0Run"));
        assert!(mon_code.contains("theorem big_cfgMonadicHighFuelBlk1_zero"));
        assert!(mon_code.contains("theorem big_cfgMonadicHighFuelBlk1_step"));
        assert!(mon_code.contains("def big_cfgMonadicHighFuel"));
        assert!(mon_code.contains("theorem big_cfgMonadicHigh_eq"));
        assert!(mon_code.contains("VDec.Transfer.whileStepM"));
    }

    #[test]
    fn folds_acyclic_if_then_else_diamond_inline() {
        // Entry 0: if x < 10 then blk1(x) else blk2(x)
        // blk1: jump blk3(x + 1)
        // blk2: jump blk3(x + 2)
        // blk3: ret j0
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64],
                    ops: vec![
                        Op::Pure(PureOp::Const64(10), vec![]),
                        Op::Pure(PureOp::SubFlags64, vec![1, 0]),
                    ],
                    term: Term::CondBr {
                        cond: Cond::Flags(CondCode::CC, 0),
                        t_bid: 1,
                        t_args: vec![2],
                        f_bid: 2,
                        f_args: vec![2],
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![ParamTy::I64],
                    ops: vec![
                        Op::Pure(PureOp::Const64(1), vec![]),
                        Op::Pure(PureOp::Add64, vec![1, 0]),
                    ],
                    term: Term::Jump {
                        target: 3,
                        args: vec![0],
                    },
                },
                BasicBlock {
                    id: 2,
                    params: vec![ParamTy::I64],
                    ops: vec![
                        Op::Pure(PureOp::Const64(2), vec![]),
                        Op::Pure(PureOp::Add64, vec![1, 0]),
                    ],
                    term: Term::Jump {
                        target: 3,
                        args: vec![0],
                    },
                },
                BasicBlock {
                    id: 3,
                    params: vec![ParamTy::I64],
                    ops: vec![],
                    term: Term::Ret(vec![0]),
                },
            ],
        };
        let mut hints = DwarfHints::default();
        hints.param_names = vec!["x".into()];
        let opts = HighEmitOptions {
            hints: &hints,
            emit_lenses: false,
            rodata: None,
            typed_calls: false,
        };
        let code = emit_high_section("diamond", &ir, &opts).unwrap();
        assert!(
            code.contains("let j0 : BitVec 64 := if x < 0xa#64 then x + 0x1#64 else x + 0x2#64"),
            "expected folded diamond:\n{}",
            code
        );
        assert!(code.contains("theorem diamondHigh_eq_pure"));
    }

    #[test]
    fn emits_monadic_high_with_alloca_call_undef64_flags_dwarf_and_lenses() {
        // Escaped alloca + Op::Call + Op::Undef64 + SubFlags64 flag fusion + 6 args + DWARF struct lenses.
        let ir = IrFn {
            entry: 0,
            params: vec![
                ParamTy::I64,
                ParamTy::I64,
                ParamTy::I64,
                ParamTy::I64,
                ParamTy::I64,
                ParamTy::I64,
            ],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![16],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![
                        ParamTy::I64,
                        ParamTy::I64,
                        ParamTy::I64,
                        ParamTy::I64,
                        ParamTy::I64,
                        ParamTy::I64,
                    ], // 0=ctr, 1=delta, 2=a2, 3=a3, 4=a4, 5=a5
                    ops: vec![
                        Op::Pure(PureOp::AllocaAddr(0, 0), vec![]),       // id 6: slot 0
                        Op::Pure(PureOp::Const64(8), vec![]),             // id 7: 8
                        Op::Pure(PureOp::Add64, vec![7, 0]),              // id 8: ctr + 8
                        Op::Load {
                            width: MemWidth::X64,
                            signed: false,
                            out64: true,
                            addr: 0,
                        }, // id 9: read Counter.totalLens
                        Op::Undef64,                                      // id 10: undef64
                        Op::Store {
                            width: MemWidth::X64,
                            addr: 4,                                      // id 6 (alloca)
                            val: 0,                                       // id 10 (undef64)
                        },
                        Op::Call {
                            sym: 0,
                            args: vec![4, 1],                             // alloca, total
                            ret_count: 1,
                vret_count: 0,
                        }, // id 11: rv0
                        Op::Pure(PureOp::Add64, vec![0, 10]),             // id 12: rv0 + delta
                        Op::Store {
                            width: MemWidth::X64,
                            addr: 4,                                      // id 8 (ctr + 8)
                            val: 0,                                       // id 12
                        },
                        Op::Pure(PureOp::SubFlags64, vec![0, 10]),        // id 13: cmp id12, a2
                    ],
                    term: Term::CondBr {
                        cond: Cond::Flags(CondCode::CC, 0),
                        t_bid: 1,
                        t_args: vec![1], // id 12
                        f_bid: 2,
                        f_args: vec![11], // a2
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![ParamTy::I64],
                    ops: vec![],
                    term: Term::Ret(vec![0]),
                },
                BasicBlock {
                    id: 2,
                    params: vec![ParamTy::I64],
                    ops: vec![],
                    term: Term::Ret(vec![0]),
                },
            ],
        };

        let mut hints = DwarfHints::default();
        hints.param_names = vec![
            "ctr".into(),
            "delta".into(),
            "limit".into(),
            "x3".into(),
            "x4".into(),
            "x5".into(),
        ];
        let sh = parse_struct_spec("Counter(16):tag@0:u32,flags@4:u32,total@8:u64").unwrap();
        hints.structs.insert(sh.name.clone(), sh);
        hints.param_structs.insert(0, "Counter".into());

        let opts = HighEmitOptions {
            hints: &hints,
            emit_lenses: true,
            rodata: None,
            typed_calls: false,
        };

        // Pure `--emit-high` rejects allocas/call/undef64, while unified Monadic HighIR accepts it.
        assert!(emit_high_section("mon_demo", &ir, &opts).is_err());
        assert!(can_emit_monadic_high(&ir));

        let code = emit_monadic_high_section("mon_demo", &ir, &opts).unwrap();
        assert!(
            code.contains("def mon_demoMonadicHighFuel (symAddr : SymId → BitVec 64) (allocaBase : AllocaId → BitVec 64) (fuel : Nat) (ctr : BitVec 64) (delta : BitVec 64) (limit : BitVec 64)"),
            "expected DWARF param names and fuel sig:\n{}",
            code
        );
        assert!(
            code.contains("VDec.Transfer.readFieldM Counter.totalLens"),
            "expected readFieldM lens:\n{}",
            code
        );
        assert!(
            code.contains("VDec.Transfer.writeFieldM Counter.totalLens"),
            "expected writeFieldM lens:\n{}",
            code
        );
        assert!(code.contains("MProg.undef64M"), "expected undef64M:\n{}", code);
        assert!(code.contains("MProg.doCall 0"), "expected doCall:\n{}", code);
        assert!(
            code.contains("allocaBase 0") && !code.contains("allocaBase 0 + BitVec.ofInt 64 0"),
            "expected folded allocaBase 0 without `+ BitVec.ofInt 64 0`:\n{}",
            code
        );
        assert!(
            code.contains("theorem mon_demoMonadicHigh_eval_eq"),
            "expected MonadicHigh_eval_eq:\n{}",
            code
        );
        assert!(
            !code.contains("subPState"),
            "SubFlags64 should be fused:\n{}",
            code
        );
        assert!(
            code.contains("theorem mon_demoMonadicHigh_eq"),
            "expected MonadicHigh_eq:\n{}",
            code
        );
        assert!(code.contains("VDec.Transfer.readFieldM, VDec.Transfer.writeFieldM, Counter.totalLens"));
        assert!(code.contains("vdec_fuse"));
        assert!(!code.contains("mutual"));
    }

    #[test]
    fn monadic_high_loop_disallows_tail_call_exits() {
        // Loop with a body block ending in `Term::TailCall`: `build_multiblock_loop_plan`
        // must reject it when `allow_tail_calls = false` and `emit_monadic_high_section`
        // must never emit ill-typed `MProg.tailCall` inside `MonadicHighLoop*Blk*` or an
        // empty `inductive ...Exit where`.
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64],
                    ops: vec![
                        Op::Pure(PureOp::Const64(1), vec![]),
                        Op::Pure(PureOp::Sub64, vec![1, 0]),
                    ],
                    term: Term::CondBr {
                        cond: Cond::EqZero64(0),
                        t_bid: 1,
                        t_args: vec![0],
                        f_bid: 0,
                        f_args: vec![0],
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![ParamTy::I64],
                    ops: vec![],
                    term: Term::TailCall {
                        sym_id: 0,
                        args: vec![0],
                    },
                },
            ],
        };
        let dom = compute_dom_tree(&ir);
        let synthetic_node = NaturalLoopNode {
            header: 0,
            latches: vec![0],
            body: [0usize, 1usize].into_iter().collect(),
            parent: None,
            children: vec![],
            depth: 0,
        };
        assert!(
            build_multiblock_loop_plan(&ir, &dom, &synthetic_node, false).is_none(),
            "build_multiblock_loop_plan(..., false) must reject loops with tail calls in body"
        );

        let hints = DwarfHints::default();
        let opts = HighEmitOptions {
            hints: &hints,
            emit_lenses: false,
            rodata: None,
            typed_calls: false,
        };
        let code = emit_monadic_high_section("tc_loop", &ir, &opts).unwrap();
        assert!(code.contains("def tc_loopMonadicHighScc0Run"));
        assert!(code.contains("theorem tc_loopMonadicHigh_eq"));
        assert!(
            !code.contains("inductive tc_loopMonadicHighLoopExit where\n\n"),
            "must not emit constructorless Exit inductive:\n{}",
            code
        );
        // Any emitted `MonadicHighLoop*Blk*` must return `LoopStep`, never raw `MProg.tailCall`.
        for chunk in code.split("@[expose] def tc_loopMonadicHighLoop").skip(1) {
            let body = chunk.split("\n\n").next().unwrap_or("");
            assert!(
                !body.contains("MProg.tailCall"),
                "structured whileStepM loop block must not emit raw MProg.tailCall:\n{}",
                body
            );
        }
    }

    #[test]
    fn monadic_high_self_loop_omits_dead_loop_eq_bridge() {
        // 1-block self-loop exiting to a trivial `Ret` block (with `Undef64` so pure high
        // declines it). Must emit `MonadicHighLoop`, `MonadicHighFuel`, and `MonadicHigh_eq`,
        // without the unreachable/incomplete `MonadicHighLoop_eq` / `whileStepM_eq_of_rec` stub.
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64],
                    ops: vec![
                        Op::Undef64,
                        Op::Pure(PureOp::Const64(1), vec![]),
                        Op::Pure(PureOp::Sub64, vec![2, 0]),
                    ],
                    term: Term::CondBr {
                        cond: Cond::EqZero64(0),
                        t_bid: 1,
                        t_args: vec![0],
                        f_bid: 0,
                        f_args: vec![0],
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![ParamTy::I64],
                    ops: vec![],
                    term: Term::Ret(vec![0]),
                },
            ],
        };
        let hints = DwarfHints::default();
        let opts = HighEmitOptions {
            hints: &hints,
            emit_lenses: false,
            rodata: None,
            typed_calls: false,
        };
        let code = emit_monadic_high_section("self_loop", &ir, &opts).unwrap();
        assert!(code.contains("def self_loopMonadicHighLoop "));
        assert!(code.contains("def self_loopMonadicHighFuel "));
        assert!(code.contains("theorem self_loopMonadicHigh_eq "));
        assert!(
            !code.contains("MonadicHighLoop_eq") && !code.contains("whileStepM_eq_of_rec"),
            "must not emit dead/incomplete MonadicHighLoop_eq bridge:\n{}",
            code
        );
    }

    #[test]
    fn monadic_high_sharded_unfolds_steps_and_passes_ir_for_cyclic_call_scc() {
        let hints = DwarfHints::default();
        let opts = HighEmitOptions {
            hints: &hints,
            emit_lenses: false,
            rodata: None,
            typed_calls: false,
        };

        // 1. Acyclic sharded with a folded diamond + terminal `Undef64` block.
        let ir_ac = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64],
                    ops: vec![
                        Op::Pure(PureOp::Const64(10), vec![]),
                        Op::Pure(PureOp::SubFlags64, vec![1, 0]),
                    ],
                    term: Term::CondBr {
                        cond: Cond::Flags(CondCode::CC, 0),
                        t_bid: 1,
                        t_args: vec![2],
                        f_bid: 2,
                        f_args: vec![2],
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![ParamTy::I64],
                    ops: vec![
                        Op::Pure(PureOp::Const64(1), vec![]),
                        Op::Pure(PureOp::Add64, vec![1, 0]),
                    ],
                    term: Term::Jump {
                        target: 3,
                        args: vec![0],
                    },
                },
                BasicBlock {
                    id: 2,
                    params: vec![ParamTy::I64],
                    ops: vec![
                        Op::Pure(PureOp::Const64(2), vec![]),
                        Op::Pure(PureOp::Add64, vec![1, 0]),
                    ],
                    term: Term::Jump {
                        target: 3,
                        args: vec![0],
                    },
                },
                BasicBlock {
                    id: 3,
                    params: vec![ParamTy::I64],
                    ops: vec![Op::Undef64, Op::Pure(PureOp::Add64, vec![1, 0])],
                    term: Term::Ret(vec![0]),
                },
            ],
        };
        let ac_sharded = emit_monadic_high_section_with_sharding("sh_ac", &ir_ac, &opts, true).unwrap();
        assert!(
            ac_sharded.contains("dsimp only [sh_acMonadicHighBlk0, sh_acMonadicBlk0, sh_acMonadicBlk0Step, sh_acMonadicBlk1, sh_acMonadicBlk1Step, sh_acMonadicBlk2, sh_acMonadicBlk2Step]"),
            "acyclic sharded diamond must unfold blk + branch Step defs:\n{}",
            ac_sharded
        );
        assert!(
            ac_sharded.contains("dsimp only [sh_acMonadicHighBlk3, sh_acMonadicBlk3, sh_acMonadicBlk3Step]"),
            "acyclic sharded block must unfold Step def:\n{}",
            ac_sharded
        );

        // 2. Cyclic sharded with non-SCC entry/exit blocks and a cyclic SCC block containing `Op::Call`.
        let ir_cy = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64],
                    ops: vec![],
                    term: Term::Jump {
                        target: 1,
                        args: vec![0],
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![ParamTy::I64],
                    ops: vec![Op::Call {
                        sym: 0,
                        args: vec![0],
                        ret_count: 1,
                vret_count: 0,
                    }],
                    term: Term::CondBr {
                        cond: Cond::EqZero64(0),
                        t_bid: 2,
                        t_args: vec![0],
                        f_bid: 1,
                        f_args: vec![0],
                    },
                },
                BasicBlock {
                    id: 2,
                    params: vec![ParamTy::I64],
                    ops: vec![],
                    term: Term::Ret(vec![0]),
                },
            ],
        };
        let cy_sharded = emit_monadic_high_section_with_sharding("sh_cy", &ir_cy, &opts, true).unwrap();
        assert!(
            cy_sharded.contains("dsimp only [sh_cyMonadicHighFuelBlk0, sh_cyMonadicFuelBlk0, sh_cyMonadicBlk0Step]"),
            "cyclic sharded non-SCC block must unfold Step def:\n{}",
            cy_sharded
        );
        assert!(
            cy_sharded.contains("sh_cyMonadicHighBlk1Step symAddr allocaBase fuel kt1 kf1 p0 = sh_cyMonadicBlk1Step sh_cyIR symAddr allocaBase fuel kt2 kf2 p0"),
            "cyclic sharded SCC block with call must pass <fn>IR to MonadicBlkStep:\n{}",
            cy_sharded
        );

        let cy_unsharded = emit_monadic_high_section_with_sharding("sh_cy", &ir_cy, &opts, false).unwrap();
        assert!(
            cy_unsharded.contains("sh_cyMonadicHighBlk1Step symAddr allocaBase fuel kt1 kf1 p0 = sh_cyMonadicBlk1Step symAddr allocaBase fuel kt2 kf2 p0"),
            "unsharded cyclic SCC block must not pass <fn>IR:\n{}",
            cy_unsharded
        );
    }

    #[test]
    fn high_emit_parenthesizes_bv_literal_before_truncate_and_prefixes_unused_rw() {
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![],
            allocas: vec![],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64],
                    ops: vec![
                        Op::Pure(PureOp::Const32(0), vec![]),
                        Op::Store {
                            width: MemWidth::B8,
                            addr: 1,
                            val: 0,
                        },
                    ],
                    term: Term::CondBr {
                        cond: Cond::EqZero64(1),
                        t_bid: 1,
                        t_args: vec![],
                        f_bid: 2,
                        f_args: vec![],
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![],
                    ops: vec![],
                    term: Term::Unreachable,
                },
                BasicBlock {
                    id: 2,
                    params: vec![],
                    ops: vec![],
                    term: Term::Ret(vec![]),
                },
            ],
        };
        let dwarf = DwarfHints::default();
        let opts = HighEmitOptions {
            hints: &dwarf,
            emit_lenses: false,
            rodata: None,
            typed_calls: false,
        };
        let code = emit_high_section("lit_unreach", &ir, &opts).unwrap();
        assert!(
            code.contains("[(0x0#32).truncate 8]"),
            "bitvector literal before .truncate must be parenthesized:\n{}",
            code
        );
        assert!(
            !code.contains("0x0#32.truncate"),
            "must not emit unparenthesized 0x0#32.truncate:\n{}",
            code
        );
        assert!(
            code.contains("def lit_unreachHighBlk1 (_rw : List RWRegion)"),
            "unreachable state block must prefix unused rw as _rw:\n{}",
            code
        );
    }

    #[test]
    fn integrates_norm_cmn_range_shift_ite_bool_identities_and_loop_guard_negation() {
        let hints = DwarfHints::default();
        let opts = HighEmitOptions {
            hints: &hints,
            emit_lenses: false,
            rodata: None,
            typed_calls: false,
        };

        // 1. cmn equality: (p0 + 5) == 0 -> p0 == -5, algebraic identities (x + 0, x ||| 0, zext/trunc),
        //    and InstCombine unsigned range-shift: (p0 - 48) <u 10 -> (48#64 ≤ p0 ∧ p0 < 58#64),
        //    plus negated dual CS -> (p0 < 48#64 ∨ 58#64 ≤ p0).
        let ir_cmp = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64],
                    ops: vec![
                        Op::Pure(PureOp::Const64(0), vec![]),
                        Op::Pure(PureOp::Add64, vec![1, 0]),        // x + 0 -> x
                        Op::Pure(PureOp::Or64, vec![0, 1]),         // x ||| 0 -> x
                        Op::Pure(PureOp::Const64(5), vec![]),
                        Op::Pure(PureOp::AddFlags64, vec![1, 0]),   // cmn x, #5
                    ],
                    term: Term::CondBr {
                        cond: Cond::Flags(CondCode::EQ, 0),
                        t_bid: 1,
                        t_args: vec![2],
                        f_bid: 2,
                        f_args: vec![2],
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![ParamTy::I64],
                    ops: vec![
                        Op::Pure(PureOp::Const64(48), vec![]),
                        Op::Pure(PureOp::Sub64, vec![1, 0]),        // x - 48
                        Op::Pure(PureOp::Const64(10), vec![]),
                        Op::Pure(PureOp::SubFlags64, vec![1, 0]),   // (x - 48) <u 10
                        Op::Pure(PureOp::Const64(1), vec![]),
                        Op::Pure(PureOp::Const64(0), vec![]),
                        // csel (ite cond 1 0) then NeZero64: args = [then=1, else=0, flags=SubFlags64]
                        Op::Pure(PureOp::Csel64(CondCode::CC), vec![1, 0, 2]),
                    ],
                    term: Term::CondBr {
                        cond: Cond::NeZero64(0),
                        t_bid: 3,
                        t_args: vec![7],
                        f_bid: 4,
                        f_args: vec![7],
                    },
                },
                BasicBlock {
                    id: 2,
                    params: vec![ParamTy::I64],
                    ops: vec![
                        // Negated range-shift via Add64(x, -48) and CondCode::CS (≥u 10)
                        Op::Pure(PureOp::Const64((-48i64) as u64), vec![]),
                        Op::Pure(PureOp::Add64, vec![1, 0]),
                        Op::Pure(PureOp::Const64(10), vec![]),
                        Op::Pure(PureOp::SubFlags64, vec![1, 0]),
                    ],
                    term: Term::CondBr {
                        cond: Cond::Flags(CondCode::CS, 0),
                        t_bid: 3,
                        t_args: vec![4],
                        f_bid: 4,
                        f_args: vec![4],
                    },
                },
                BasicBlock {
                    id: 3,
                    params: vec![ParamTy::I64],
                    ops: vec![],
                    term: Term::Ret(vec![0]),
                },
                BasicBlock {
                    id: 4,
                    params: vec![ParamTy::I64],
                    ops: vec![Op::Pure(PureOp::Const64(0), vec![])],
                    term: Term::Ret(vec![0]),
                },
            ],
        };
        let code_cmp = emit_high_section("norm_demo", &ir_cmp, &opts).unwrap();
        assert!(
            code_cmp.contains("arg0 == 0xfffffffffffffffb#64"),
            "expected cmn add-zero simplification to `arg0 == 0xfffffffffffffffb#64`:\n{}",
            code_cmp
        );
        assert!(
            code_cmp.contains("0x30#64 ≤ p0 ∧ p0 < 0x3a#64"),
            "expected InstCombine range-shift + ite-bool simplification:\n{}",
            code_cmp
        );
        assert!(
            code_cmp.contains("p0 < 0x30#64 ∨ 0x3a#64 ≤ p0"),
            "expected negated add-const InstCombine range-shift:\n{}",
            code_cmp
        );
        assert!(
            !code_cmp.contains("+ 0#64") && !code_cmp.contains("||| 0#64"),
            "expected algebraic identity folding (x + 0, x ||| 0):\n{}",
            code_cmp
        );
        assert!(
            code_cmp.contains("try vdec_norm"),
            "expected `try vdec_norm` in proof scripts:\n{}",
            code_cmp
        );
        assert!(
            required_high_imports(&code_cmp).is_empty(),
            "norm-only function should not require optional Rodata/NatLoops/StoreCoalesce imports: {:?}",
            required_high_imports(&code_cmp)
        );

        // 2. Loop guard negation via `norm::negate_lean_guard` (not raw `!(...)`):
        //    Header exits when `i >= n` (CondCode::Cs), so continue guard is `i < n`.
        let ir_loop = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64, ParamTy::I64],
                    ops: vec![Op::Pure(PureOp::SubFlags64, vec![1, 0])],
                    term: Term::CondBr {
                        cond: Cond::Flags(CondCode::CS, 0),
                        t_bid: 2,
                        t_args: vec![2],
                        f_bid: 1,
                        f_args: vec![2, 1],
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![ParamTy::I64, ParamTy::I64],
                    ops: vec![
                        Op::Pure(PureOp::Const64(1), vec![]),
                        Op::Pure(PureOp::Add64, vec![2, 0]),
                    ],
                    term: Term::Jump {
                        target: 0,
                        args: vec![0, 2],
                    },
                },
                BasicBlock {
                    id: 2,
                    params: vec![ParamTy::I64],
                    ops: vec![],
                    term: Term::Ret(vec![0]),
                },
            ],
        };
        let code_loop = emit_high_section("norm_loop", &ir_loop, &opts).unwrap();
        assert!(
            code_loop.contains("decide (s0 < s1)"),
            "expected `norm::negate_lean_guard` to simplify `!(decide (s1 ≤ s0))` into `decide (s0 < s1)`:\n{}",
            code_loop
        );
        assert!(
            !code_loop.contains("!(decide"),
            "must not emit raw `!(decide ...)` when `negate_lean_guard` can flip the predicate:\n{}",
            code_loop
        );
    }

    #[test]
    fn inlines_rodata_scalar_and_indexed_table_loads_with_hro_and_preserves_zero_hyps_without_rodata()
    {
        use crate::atoms::{RodataStore, TargetRef};
        use crate::fn_lift::CallSig;

        let mut store = RodataStore::default();
        // Scalar u32 at offset 0: 0x12345678 LE
        store.insert_rodata("kMagic", vec![0x78, 0x56, 0x34, 0x12]);
        // Indexed u16 table (4 entries): [10, 20, 30, 40] LE
        store.insert_rodata(
            "kLut",
            vec![10, 0, 20, 0, 30, 0, 40, 0],
        );
        let sigs = vec![
            CallSig {
                sym_id: 0,
                target: TargetRef::Atom {
                    id_expr: "Demo.kMagicAtomId".to_string(),
                    sec_off: 0,
                },
                arg_count: 0,
                ret_count: 0,
                varg_count: 0,
                vret_count: 0,
                uses_sret: false,
                sret_override: None,
            },
            CallSig {
                sym_id: 1,
                target: TargetRef::Atom {
                    id_expr: "Demo.kLutAtomId".to_string(),
                    sec_off: 0,
                },
                arg_count: 0,
                ret_count: 0,
                varg_count: 0,
                vret_count: 0,
                uses_sret: false,
                sret_override: None,
            },
        ];

        // Read-only acyclic function loading scalar kMagic[0] (W32) + indexed kLut[p0] (H16, stride 2).
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![BasicBlock {
                id: 0,
                params: vec![ParamTy::I64],
                ops: vec![
                    // v1 = &kMagic + 0
                    Op::Pure(PureOp::SymAddr(0, 0), vec![]),
                    // v2 = load W32 [v1] -> scalar 0x12345678#64
                    Op::Load {
                        width: MemWidth::W32,
                        signed: false,
                        out64: true,
                        addr: 0,
                    },
                    // v3 = &kLut + 0
                    Op::Pure(PureOp::SymAddr(1, 0), vec![]),
                    // v4 = p0 << 1
                    Op::Pure(PureOp::Shl64Imm(1), vec![3]),
                    // v5 = v3 + v4
                    Op::Pure(PureOp::Add64, vec![1, 0]),
                    // v6 = load H16 [v5] -> table lookup
                    Op::Load {
                        width: MemWidth::H16,
                        signed: false,
                        out64: true,
                        addr: 0,
                    },
                    // v7 = v2 + v6
                    Op::Pure(PureOp::Add64, vec![4, 0]),
                ],
                term: Term::Ret(vec![0]),
            }],
        };

        let hints = DwarfHints::default();

        // With rodata enabled: scalar + table inlined, table def emitted before HighBlk0/High,
        // `hro : VDec.High.RodataTablesOk ...` added, `try vdec_rodata` emitted, Rodata import required.
        let opts_ro = HighEmitOptions {
            hints: &hints,
            emit_lenses: false,
            rodata: Some((&store, &sigs)),
            typed_calls: false,
        };
        let code_ro = emit_high_section("ro_demo", &ir, &opts_ro).unwrap();
        assert!(
            code_ro.contains("def ro_demoRodataTable_"),
            "expected emitted rodata table definition:\n{}",
            code_ro
        );
        let table_pos = code_ro.find("def ro_demoRodataTable_").unwrap();
        let high_pos = code_ro.find("def ro_demoHigh").unwrap();
        assert!(
            table_pos < high_pos,
            "rodata table definition must appear before ro_demoHigh:\n{}",
            code_ro
        );
        assert!(
            code_ro.contains("0x12345678#64") || code_ro.contains("305419896#64"),
            "expected inlined scalar constant:\n{}",
            code_ro
        );
        assert!(
            code_ro.contains("VDec.High.roTableLookup"),
            "expected indexed rodata table lookup:\n{}",
            code_ro
        );
        assert!(
            code_ro.contains("(hro : VDec.High.RodataTablesOk"),
            "expected RodataTablesOk hypothesis in ro_demoHigh_eq_pure:\n{}",
            code_ro
        );
        assert!(
            code_ro.contains("try vdec_rodata"),
            "expected `try vdec_rodata` in block proof:\n{}",
            code_ro
        );
        assert!(
            required_high_imports(&code_ro).contains(&"ProofLib.VDec.High.Rodata"),
            "expected ProofLib.VDec.High.Rodata in required_high_imports:\n{}",
            code_ro
        );

        // With rodata = None: 100% backward compatible (zero `hro`, zero Rodata import).
        let opts_none = HighEmitOptions {
            hints: &hints,
            emit_lenses: false,
            rodata: None,
            typed_calls: false,
        };
        let code_none = emit_high_section("ro_demo", &ir, &opts_none).unwrap();
        assert!(
            !code_none.contains("RodataTablesOk") && !code_none.contains("hro"),
            "rodata=None must emit ZERO extra hypotheses:\n{}",
            code_none
        );
        assert!(
            !required_high_imports(&code_none).contains(&"ProofLib.VDec.High.Rodata"),
            "rodata=None must not require ProofLib.VDec.High.Rodata"
        );
    }

    #[test]
    fn coalesces_contiguous_rw_stores_and_emits_store_coalesce_proof() {
        let hints = DwarfHints::default();
        let opts = HighEmitOptions {
            hints: &hints,
            emit_lenses: false,
            rodata: None,
            typed_calls: false,
        };

        // 1. Two adjacent StorePair64(0, 0) at offsets 0 and 16 -> single 32-byte zero write.
        let ir_zero = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![BasicBlock {
                id: 0,
                params: vec![ParamTy::I64],
                ops: vec![
                    Op::Pure(PureOp::Const64(0), vec![]),
                    Op::StorePair64 {
                        addr: 1,
                        val1: 0,
                        val2: 0,
                    },
                    Op::Pure(PureOp::Const64(16), vec![]),
                    Op::Pure(PureOp::Add64, vec![2, 0]),
                    Op::StorePair64 {
                        addr: 0,
                        val1: 2,
                        val2: 2,
                    },
                ],
                term: Term::Ret(vec![3]),
            }],
        };
        let code_zero = emit_high_section("coal_zero", &ir_zero, &opts).unwrap();
        assert!(
            code_zero.contains("VDec.Extract.writeRWRegions rw arg0 (List.replicate 32 0#8)"),
            "expected coalesced 32-byte zero writeRWRegions:\n{}",
            code_zero
        );
        assert!(
            code_zero.contains("(hcoal : VDec.High.SingleRegionRw rw)")
                && code_zero.contains("try vdec_coalesce"),
            "expected SingleRegionRw hypothesis and `try vdec_coalesce` in proof:\n{}",
            code_zero
        );
        assert!(
            required_high_imports(&code_zero).contains(&"ProofLib.VDec.High.StoreCoalesce"),
            "expected ProofLib.VDec.High.StoreCoalesce in required_high_imports"
        );

        // 2. Two adjacent symbolic X64 stores at offsets 0 and 8 -> single 16-byte leBytes64 ++ leBytes64 write.
        let ir_sym = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![BasicBlock {
                id: 0,
                params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64],
                ops: vec![
                    Op::Store {
                        width: MemWidth::X64,
                        addr: 2, // p0
                        val: 1,  // p1
                    },
                    Op::Pure(PureOp::Const64(8), vec![]),
                    Op::Pure(PureOp::Add64, vec![3, 0]), // p0 + 8
                    Op::Store {
                        width: MemWidth::X64,
                        addr: 0,
                        val: 2, // p2
                    },
                ],
                term: Term::Ret(vec![4]),
            }],
        };
        let code_sym = emit_high_section("coal_sym", &ir_sym, &opts).unwrap();
        assert!(
            code_sym.contains("VDec.Extract.writeRWRegions rw arg0 ((Arm64.leBytes64 arg1) ++ (Arm64.leBytes64 arg2))"),
            "expected coalesced 16-byte symbolic writeRWRegions:\n{}",
            code_sym
        );

        // 3. Out-of-order stores (offset 8 then offset 0) must NOT be coalesced (preserves StoreCoalesce soundness).
        let ir_ooo = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![BasicBlock {
                id: 0,
                params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64],
                ops: vec![
                    Op::Pure(PureOp::Const64(8), vec![]),
                    Op::Pure(PureOp::Add64, vec![3, 0]),
                    Op::Store {
                        width: MemWidth::X64,
                        addr: 0,
                        val: 2,
                    },
                    Op::Store {
                        width: MemWidth::X64,
                        addr: 4,
                        val: 3,
                    },
                ],
                term: Term::Ret(vec![4]),
            }],
        };
        let code_ooo = emit_high_section("coal_ooo", &ir_ooo, &opts).unwrap();
        assert!(
            !code_ooo.contains("SingleRegionRw") && !code_ooo.contains("vdec_coalesce"),
            "out-of-order descending stores must stay conservatively uncoalesced:\n{}",
            code_ooo
        );
    }

    #[test]
    fn emits_nat_indexed_for_range_and_bridge_for_counted_header_body_loop() {
        let hints = DwarfHints::default();
        let opts = HighEmitOptions {
            hints: &hints,
            emit_lenses: false,
            rodata: None,
            typed_calls: false,
        };

        // 1. ZeroBasedUnit counted HeaderBody loop with preheader initializing `i := 0`:
        //    entry(n, acc): jump header(0, n, acc)
        //    header(i, n, acc): if i >=u n exit(acc) else body(i, n, acc)
        //    body(i, n, acc): jump header(i + 1, n, acc + i)
        let ir_unit = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64, ParamTy::I64],
                    ops: vec![Op::Pure(PureOp::Const64(0), vec![])],
                    term: Term::Jump {
                        target: 1,
                        args: vec![0, 2, 1], // (0, n, acc)
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64],
                    ops: vec![Op::Pure(PureOp::SubFlags64, vec![2, 1])],
                    term: Term::CondBr {
                        cond: Cond::Flags(CondCode::CS, 0),
                        t_bid: 3,
                        t_args: vec![1], // acc
                        f_bid: 2,
                        f_args: vec![3, 2, 1],
                    },
                },
                BasicBlock {
                    id: 2,
                    params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64],
                    ops: vec![
                        Op::Pure(PureOp::Const64(1), vec![]),
                        Op::Pure(PureOp::Add64, vec![3, 0]), // i + 1
                        Op::Pure(PureOp::Add64, vec![2, 4]), // acc + i
                    ],
                    term: Term::Jump {
                        target: 1,
                        args: vec![1, 4, 0],
                    },
                },
                BasicBlock {
                    id: 3,
                    params: vec![ParamTy::I64],
                    ops: vec![],
                    term: Term::Ret(vec![0]),
                },
            ],
        };
        let code_unit = emit_high_section("nat_unit", &ir_unit, &opts).unwrap();
        assert!(
            code_unit.contains("def nat_unitHighLoopFor"),
            "expected Nat-indexed forRange helper:\n{}",
            code_unit
        );
        assert!(
            code_unit.contains("VDec.High.forRange"),
            "expected VDec.High.forRange:\n{}",
            code_unit
        );
        assert!(
            code_unit.contains("theorem nat_unitHighLoop_eq_forRange"),
            "expected whileFuel-to-forRange bridge theorem:\n{}",
            code_unit
        );
        assert!(
            code_unit.contains("VDec.High.whileFuel_eq_forRange_nat"),
            "expected ZeroBasedUnit bridge lemma `whileFuel_eq_forRange_nat`:\n{}",
            code_unit
        );
        assert!(
            required_high_imports(&code_unit).contains(&"ProofLib.VDec.High.NatLoops"),
            "expected ProofLib.VDec.High.NatLoops in required_high_imports"
        );

        // 2. AffinePtr stride-8 HeaderBody loop:
        //    header(ptr, end, acc): if ptr == end exit(acc) else body(ptr, end, acc)
        //    body(ptr, end, acc): jump header(ptr + 8, end, acc + ptr)
        let ir_affine = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64],
                    ops: vec![Op::Pure(PureOp::SubFlags64, vec![2, 1])],
                    term: Term::CondBr {
                        cond: Cond::Flags(CondCode::EQ, 0),
                        t_bid: 2,
                        t_args: vec![1],
                        f_bid: 1,
                        f_args: vec![3, 2, 1],
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64],
                    ops: vec![
                        Op::Pure(PureOp::Const64(8), vec![]),
                        Op::Pure(PureOp::Add64, vec![3, 0]), // ptr + 8
                        Op::Pure(PureOp::Add64, vec![2, 4]), // acc + ptr
                    ],
                    term: Term::Jump {
                        target: 0,
                        args: vec![1, 4, 0],
                    },
                },
                BasicBlock {
                    id: 2,
                    params: vec![ParamTy::I64],
                    ops: vec![],
                    term: Term::Ret(vec![0]),
                },
            ],
        };
        let code_affine = emit_high_section("nat_affine", &ir_affine, &opts).unwrap();
        assert!(
            code_affine.contains("def nat_affineHighLoopFor"),
            "expected AffinePtr Nat-indexed helper:\n{}",
            code_affine
        );
        assert!(
            code_affine.contains("VDec.High.AffineIvNoWrap"),
            "expected AffineIvNoWrap hypothesis in affine bridge theorem:\n{}",
            code_affine
        );
        assert!(
            code_affine.contains("VDec.High.whileFuel_eq_forRange_affine"),
            "expected AffinePtr bridge lemma `whileFuel_eq_forRange_affine`:\n{}",
            code_affine
        );
    }

    #[test]
    fn high_emit_unused_loop_ctx_loadpair16_and_multiexit_generalizing_false() {
        let dwarf = DwarfHints::default();
        let opts = HighEmitOptions {
            hints: &dwarf,
            emit_lenses: false,
            rodata: None,
            typed_calls: false,
        };

        // 1. `LoadPair64` emits a single `readMemRegions16` bind (+ `.take 8` / `.drop 8`),
        //    and `count_block_option_binds` counts it as 1.
        let lp_blk = BasicBlock {
            id: 0,
            params: vec![ParamTy::I64],
            ops: vec![
                Op::LoadPair64 { addr: 0 },
                Op::Pure(PureOp::Add64, vec![1, 0]),
            ],
            term: Term::Ret(vec![0]),
        };
        assert_eq!(count_block_option_binds(&lp_blk, false), 1);
        assert_eq!(count_block_option_binds(&lp_blk, true), 1);
        let lp_ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![lp_blk],
        };
        let lp_code = emit_high_section("loadPairFn", &lp_ir, &opts).unwrap();
        assert!(
            lp_code.contains("readMemRegions16 mem"),
            "expected readMemRegions16:\n{}",
            lp_code
        );
        assert!(
            lp_code.contains(".take 8") && lp_code.contains(".drop 8"),
            "expected .take 8 / .drop 8:\n{}",
            lp_code
        );
        assert!(
            !lp_code.contains("readMemRegions mem"),
            "unexpected split readMemRegions:\n{}",
            lp_code
        );

        // 2. `HeaderBody` loop where header is load-free and body loads from `mem`:
        //    `HighLoopCond` binds `_mem` (unused) while `HighLoopBody` binds `mem`.
        let hb_ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64, ParamTy::I64],
                    ops: vec![],
                    term: Term::CondBr {
                        cond: Cond::NeZero64(0),
                        t_bid: 1,
                        t_args: vec![1, 0],
                        f_bid: 2,
                        f_args: vec![1],
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![ParamTy::I64, ParamTy::I64],
                    ops: vec![
                        Op::Load {
                            width: MemWidth::X64,
                            signed: false,
                            out64: true,
                            addr: 1,
                        },
                        Op::Pure(PureOp::Const64(1), vec![]),
                        Op::Pure(PureOp::Sub64, vec![2, 0]),
                    ],
                    term: Term::Jump {
                        target: 0,
                        args: vec![2, 0],
                    },
                },
                BasicBlock {
                    id: 2,
                    params: vec![ParamTy::I64],
                    ops: vec![],
                    term: Term::Ret(vec![0]),
                },
            ],
        };
        let hb_code = emit_high_section("hbLoop", &hb_ir, &opts).unwrap();
        assert!(
            hb_code.contains("def hbLoopHighLoopCond (_mem : List ReadRegion)"),
            "expected underscored `_mem` in load-free HighLoopCond:\n{}",
            hb_code
        );
        assert!(
            hb_code.contains("def hbLoopHighLoopBody (mem : List ReadRegion)"),
            "expected live `mem` in HighLoopBody:\n{}",
            hb_code
        );

        // 3. `SelfLoop` that does NOT load from `mem`, while an exit block DOES load from `mem`:
        //    `HighLoopStep` must bind `_mem`.
        let sl_ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64, ParamTy::I64],
                    ops: vec![
                        Op::Pure(PureOp::Const64(1), vec![]),
                        Op::Pure(PureOp::Sub64, vec![1, 0]),
                    ],
                    term: Term::CondBr {
                        cond: Cond::NeZero64(0),
                        t_bid: 0,
                        t_args: vec![3, 0],
                        f_bid: 1,
                        f_args: vec![3],
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![ParamTy::I64],
                    ops: vec![Op::Load {
                        width: MemWidth::X64,
                        signed: false,
                        out64: true,
                        addr: 0,
                    }],
                    term: Term::Ret(vec![0]),
                },
            ],
        };
        let sl_code = emit_high_section("slLoop", &sl_ir, &opts).unwrap();
        assert!(
            sl_code.contains("def slLoopHighLoopStep (_mem : List ReadRegion)"),
            "expected underscored `_mem` in load-free SelfLoop HighLoopStep:\n{}",
            sl_code
        );

        // 4. Multi-exit loop with a 0-param exit block emits `match (generalizing := false)`
        //    and `| .exit<e> _ =>`.
        let me_ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64],
                    ops: vec![],
                    term: Term::CondBr {
                        cond: Cond::EqZero64(0),
                        t_bid: 2,
                        t_args: vec![],
                        f_bid: 1,
                        f_args: vec![0],
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![ParamTy::I64],
                    ops: vec![
                        Op::Pure(PureOp::Const64(1), vec![]),
                        Op::Pure(PureOp::Sub64, vec![1, 0]),
                    ],
                    term: Term::CondBr {
                        cond: Cond::EqZero64(0),
                        t_bid: 3,
                        t_args: vec![0],
                        f_bid: 0,
                        f_args: vec![0],
                    },
                },
                BasicBlock {
                    id: 2,
                    params: vec![],
                    ops: vec![Op::Pure(PureOp::Const64(7), vec![])],
                    term: Term::Ret(vec![0]),
                },
                BasicBlock {
                    id: 3,
                    params: vec![ParamTy::I64],
                    ops: vec![Op::Pure(PureOp::Const64(9), vec![])],
                    term: Term::Ret(vec![0]),
                },
            ],
        };
        let me_code = emit_high_section("meLoop", &me_ir, &opts).unwrap();
        assert!(
            me_code.contains("(match (generalizing := false) r with"),
            "expected non-dependent `match (generalizing := false)` on multi-exit loop:\n{}",
            me_code
        );
        assert!(
            me_code.contains("| .exit2 _ =>"),
            "expected `| .exit2 _ =>` for 0-param exit block:\n{}",
            me_code
        );
    }

    #[test]
    fn monadic_high_loop_emits_while_step_m_and_refines_bridge_for_calls_and_call_free() {
        // Loop with a 1-return Op::Call inside the loop body (header = blk 1, body = blk 2, exit = blk 3).
        let call_loop_ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64, ParamTy::I64],
                    ops: vec![],
                    term: Term::Jump {
                        target: 1,
                        args: vec![0, 1],
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![ParamTy::I64, ParamTy::I64],
                    ops: vec![],
                    term: Term::CondBr {
                        cond: Cond::EqZero64(1),
                        t_bid: 3,
                        t_args: vec![0],
                        f_bid: 2,
                        f_args: vec![0, 1],
                    },
                },
                BasicBlock {
                    id: 2,
                    params: vec![ParamTy::I64, ParamTy::I64],
                    ops: vec![
                        Op::Call {
                            sym: 0,
                            args: vec![0],
                            ret_count: 1,
                vret_count: 0,
                        },
                        Op::Pure(PureOp::Const64(1), vec![]),
                        Op::Pure(PureOp::Sub64, vec![1, 3]),
                        Op::Store {
                            width: MemWidth::X64,
                            addr: 0,
                            val: 2,
                        },
                    ],
                    term: Term::Jump {
                        target: 1,
                        args: vec![2, 4],
                    },
                },
                BasicBlock {
                    id: 3,
                    params: vec![ParamTy::I64],
                    ops: vec![],
                    term: Term::Ret(vec![0]),
                },
            ],
        };
        let dwarf = DwarfHints::default();
        let opts = HighEmitOptions {
            hints: &dwarf,
            emit_lenses: false,
            rodata: None,
            typed_calls: false,
        };
        let code = emit_monadic_high_section("callLoop", &call_loop_ir, &opts)
            .expect("call-containing natural loop should emit MonadicHigh");
        assert!(
            code.contains("VDec.Transfer.whileStepM (callLoopMonadicHighLoopStep"),
            "expected whileStepM loop definition:\n{}",
            code
        );
        assert!(
            code.contains("VDec.Extract.doCall1 0"),
            "expected typed VDec.Extract.doCall1 in loop body:\n{}",
            code
        );
        assert!(
            code.contains("theorem callLoopMonadicHighLoop_refines_blk1"),
            "expected kernel-checked loop refinement bridge theorem:\n{}",
            code
        );
        assert!(
            code.contains("VDec.Extract.MProgTypedRefines.call1_match"),
            "expected call1_match in step refinement proof:\n{}",
            code
        );
        let imports = required_high_imports(&code);
        assert!(
            imports.iter().any(|imp| *imp == "ProofLib.VDec.Extract.MonadicRefines"),
            "expected MonadicRefines auto-import, got {:?}",
            imports
        );
    }

    #[test]
    fn high_emit_factors_licm_loop_ctx_for_pure_and_monadic_multiblock_loops() {
        // 5-param 3-block natural loop (header 0 -> branch blk 1 -> diamond blk 2 -> backedge blk 0, exit blk 3):
        //   p0 = mutable counter (decrements by 1)
        //   p1 = mutable accumulator (updates using p2, p3)
        //   p2, p3, p4 = read-only LICM loop invariants passed unchanged across all intra-loop paths
        let p5 = vec![
            ParamTy::I64,
            ParamTy::I64,
            ParamTy::I64,
            ParamTy::I64,
            ParamTy::I64,
        ];
        let pure_ir = IrFn {
            entry: 0,
            params: p5.clone(),
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: p5.clone(),
                    ops: vec![
                        Op::Pure(PureOp::Add64, vec![3, 0]), // p1 + p4 -> env[5]
                    ],
                    term: Term::CondBr {
                        cond: Cond::EqZero64(5), // p0 == 0
                        t_bid: 3,
                        t_args: vec![0],
                        f_bid: 1,
                        f_args: vec![5, 4, 3, 2, 1],
                    },
                },
                BasicBlock {
                    id: 1,
                    params: p5.clone(),
                    ops: vec![
                        Op::Pure(PureOp::Const64(1), vec![]), // env[5]
                        Op::Pure(PureOp::Sub64, vec![5, 0]),  // p0 - 1 -> env[6]
                    ],
                    term: Term::CondBr {
                        cond: Cond::EqZero64(0), // (p0 - 1) == 0 -> jump blk 2 else direct backedge blk 0
                        t_bid: 2,
                        // env_len=7: p0=6, p1=5, p2=4, p3=3, p4=2, env[6]=0
                        t_args: vec![0, 5, 4, 3, 2],
                        f_bid: 0,
                        f_args: vec![0, 5, 4, 3, 2],
                    },
                },
                BasicBlock {
                    id: 2,
                    params: p5,
                    ops: vec![
                        Op::Pure(PureOp::Xor64, vec![2, 1]), // p2 ^ p3 -> env[5]
                        Op::Pure(PureOp::Add64, vec![4, 0]), // p1 + (p2 ^ p3) -> env[6]
                    ],
                    term: Term::Jump {
                        target: 0,
                        // env_len=7: p0=6, p1=5, p2=4, p3=3, p4=2, env[6]=0
                        args: vec![6, 0, 4, 3, 2],
                    },
                },
                BasicBlock {
                    id: 3,
                    params: vec![ParamTy::I64],
                    ops: vec![],
                    term: Term::Ret(vec![0]),
                },
            ],
        };

        let opts = HighEmitOptions {
            hints: &DwarfHints::default(),
            emit_lenses: false,
            rodata: None,
            typed_calls: false,
        };
        let pure_code = emit_high_section("licmDemo", &pure_ir, &opts).unwrap();
        assert!(
            pure_code.contains("structure licmDemoHighLoopCtx where"),
            "expected named LoopCtx struct:\n{}",
            pure_code
        );
        assert!(
            pure_code.contains("structure licmDemoHighLoopState where"),
            "expected named LoopState struct:\n{}",
            pure_code
        );
        assert!(
            pure_code.contains("VDec.High.whileStepFuelCtx ctx"),
            "expected whileStepFuelCtx combinator:\n{}",
            pure_code
        );
        assert!(
            pure_code.contains("VDec.High.whileStepFuelCtx_eq_of_rec_le_k ctx"),
            "expected whileStepFuelCtx bridge theorem:\n{}",
            pure_code
        );
        assert!(
            required_high_imports(&pure_code)
                .iter()
                .any(|imp| *imp == "ProofLib.VDec.High.LoopCtx"),
            "expected ProofLib.VDec.High.LoopCtx auto-import"
        );

        // Monadic call-containing variant of the same 5-param LICM loop -> `whileStepMCtx`:
        let mut mon_ir = pure_ir.clone();
        mon_ir.blocks[2].ops.push(Op::Call {
            sym: 0,
            args: vec![4], // pass invariant p2 (env_len=7 -> db=4)
            ret_count: 0,
                vret_count: 0,
        });
        let mon_code =
            emit_monadic_high_section_with_sharding("licmMon", &mon_ir, &opts, false).unwrap();
        assert!(
            mon_code.contains("structure licmMonMonadicHighLoopCtx where"),
            "expected named Monadic LoopCtx struct:\n{}",
            mon_code
        );
        assert!(
            mon_code.contains("structure licmMonMonadicHighLoopState where"),
            "expected named Monadic LoopState struct:\n{}",
            mon_code
        );
        assert!(
            mon_code.contains("VDec.Transfer.whileStepMCtx ctx"),
            "expected whileStepMCtx combinator:\n{}",
            mon_code
        );
        assert!(
            mon_code.contains("VDec.Transfer.whileStepMCtx_succ"),
            "expected whileStepMCtx_succ in bridge theorem:\n{}",
            mon_code
        );
        let mon_imps = required_high_imports(&mon_code);
        assert!(
            mon_imps.iter().any(|imp| *imp == "ProofLib.VDec.Transfer.CallLoop"),
            "expected ProofLib.VDec.Transfer.CallLoop auto-import, got {:?}",
            mon_imps
        );
    }

    #[test]
    fn state_rw_store_pair64_emits_single_16byte_write() {
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64],
            ret_tys: vec![],
            allocas: vec![],
            blocks: vec![BasicBlock {
                id: 0,
                params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64],
                ops: vec![Op::StorePair64 {
                    addr: 2, // p0
                    val1: 1, // p1
                    val2: 0, // p2
                }],
                term: Term::Ret(vec![]),
            }],
        };
        let hints = DwarfHints::default();
        let opts = HighEmitOptions {
            hints: &hints,
            emit_lenses: false,
            rodata: None,
            typed_calls: false,
        };
        let code = emit_high_section("stpRw", &ir, &opts).unwrap();
        assert!(
            code.contains("writeRWRegions rw arg0 (Arm64.leBytes64 arg1 ++ Arm64.leBytes64 arg2)"),
            "expected single 16-byte writeRWRegions for StorePair64:\n{}",
            code
        );
        assert_eq!(
            code.matches("writeRWRegions").count(),
            1,
            "StorePair64 must not be split into two 8-byte writes:\n{}",
            code
        );
    }

    #[test]
    fn monadic_high_loop_step_refines_targets_outer_condbr_over_inner_csel() {
        // Loop header (blk 0): computes `v2 = (p0 < p1 ? p0 : p1)` via csel (`if ... then ... else ...`),
        // then branches on `v2 != 0` to either continue (blk 0) or exit (blk 1).
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64, ParamTy::I64],
                    ops: vec![
                        Op::Pure(PureOp::SubFlags64, vec![1, 0]), // v2: flags(p0 - p1)
                        Op::Pure(PureOp::Csel64(CondCode::CC), vec![0, 2, 1]), // v3: if p0 < p1 then p0 else p1
                        Op::Call {
                            sym: 0,
                            args: vec![0],
                            ret_count: 0,
                vret_count: 0,
                        },
                    ],
                    term: Term::CondBr {
                        cond: Cond::NeZero64(0), // v3 != 0
                        t_bid: 0,
                        t_args: vec![0, 2],
                        f_bid: 1,
                        f_args: vec![0],
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![ParamTy::I64],
                    ops: vec![],
                    term: Term::Ret(vec![0]),
                },
            ],
        };
        let hints = DwarfHints::default();
        let opts = HighEmitOptions {
            hints: &hints,
            emit_lenses: false,
            rodata: None,
            typed_calls: false,
        };
        let code = emit_monadic_high_section_with_sharding("cselLoop", &ir, &opts, false).unwrap();
        assert!(
            code.contains("by_cases h : p <;> simp only [h, ↓reduceIte] <;> assumption"),
            "expected targeted outer-ite refine in MonadicHighLoop*_step_refines:\n{}",
            code
        );
        assert!(
            !code.contains("\n    split\n") && !code.contains("\n  split\n"),
            "must not emit bare `split` that can split an inner csel `if`:\n{}",
            code
        );
    }

    #[test]
    fn monadic_high_eq_call_block_destructures_rv_before_norm() {
        // Cyclic function with a call followed by trailing ops so the `| _ =>` fallback arm
        // contains `(evalMonadicOps ... ops.drop K ...).bind ...`.
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64],
                    ops: vec![
                        Op::Call {
                            sym: 0,
                            args: vec![0],
                            ret_count: 0,
                vret_count: 0,
                        },
                        Op::Pure(PureOp::Const64(1), vec![]),
                        Op::Pure(PureOp::Sub64, vec![1, 0]),
                    ],
                    term: Term::CondBr {
                        cond: Cond::NeZero64(0),
                        t_bid: 0,
                        t_args: vec![0],
                        f_bid: 1,
                        f_args: vec![0],
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![ParamTy::I64],
                    ops: vec![],
                    term: Term::Ret(vec![0]),
                },
            ],
        };
        let hints = DwarfHints::default();
        let opts = HighEmitOptions {
            hints: &hints,
            emit_lenses: false,
            rodata: None,
            typed_calls: false,
        };
        let code = emit_monadic_high_section_with_sharding("callDrop", &ir, &opts, false).unwrap();
        let eq_start = code
            .find("MonadicHighBlk0Step_eq")
            .expect("expected MonadicHighBlk0Step_eq");
        let eq_body = &code[eq_start..];
        let cases_pos = eq_body
            .find("cases _rv0 with")
            .expect("expected `cases _rv0 with` in MonadicHighBlk0Step_eq");
        let congr_pos = eq_body
            .find("congrArg (fun _e => (evalMonadicOps _ _ _ _e).bind _)")
            .expect("expected fallback arm isolation via congrArg");
        assert!(
            cases_pos < congr_pos,
            "`cases _rv0` must destructure `_rv0` before isolating the `ops.drop` fallback arm:\n{}",
            eq_body
        );
        // Bug 14: cyclic monadic-high also emits `<fn>MonadicHigh_eval_eq`.
        assert!(
            code.contains("theorem callDropMonadicHigh_eval_eq"),
            "expected cyclic MonadicHigh_eval_eq helper:\n{}",
            code
        );
    }

    #[test]
    fn folds_ground_consts_bfm64_alloca_addr_and_emits_acyclic_eval_eq() {
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![32],
            blocks: vec![BasicBlock {
                id: 0,
                params: vec![ParamTy::I64, ParamTy::I64],
                ops: vec![
                    // Ground MOVZ/MOVK chain: 0x0000_0000_0000_2493 ||| 0x2492_4924_9249_0000
                    Op::Pure(PureOp::Const64(0x0000_0000_0000_2493), vec![]),
                    Op::Pure(PureOp::Const64(0x2492_4924_9249_0000), vec![]),
                    Op::Pure(PureOp::Or64, vec![1, 0]),
                    // Constant-immr/imms Bfm64 (BFI immr=56, imms=7): insert low 8 bits at [8..15]
                    Op::Pure(PureOp::Bfm64(56, 7), vec![4, 3]),
                    // AllocaAddr(0, 0) + 16 -> allocaBase 0 + 16#64 (and AllocaAddr(0, 0) -> allocaBase 0)
                    Op::Pure(PureOp::AllocaAddr(0, 0), vec![]),
                    Op::Pure(PureOp::Const64(16), vec![]),
                    Op::Pure(PureOp::Add64, vec![1, 0]),
                    Op::Store {
                        width: MemWidth::X64,
                        addr: 0,
                        val: 3,
                    },
                    Op::Store {
                        width: MemWidth::X64,
                        addr: 2,
                        val: 4,
                    },
                ],
                term: Term::Ret(vec![4]),
            }],
        };
        let hints = DwarfHints::default();
        let opts = HighEmitOptions {
            hints: &hints,
            emit_lenses: false,
            rodata: None,
            typed_calls: false,
        };
        let code = emit_monadic_high_section_with_sharding("foldTest", &ir, &opts, false).unwrap();
        assert!(
            code.contains("0x2492492492492493#64"),
            "expected ground 64-bit OR chain folded to single literal:\n{}",
            code
        );
        assert!(
            !code.contains("evalBitfield .W64 .BFM"),
            "expected constant-immr/imms Bfm64 fused in High:\n{}",
            code
        );
        assert!(
            code.contains("(allocaBase 0 + 16#64)") || code.contains("allocaBase 0 + 16#64"),
            "expected folded allocaBase offset as n#64:\n{}",
            code
        );
        assert!(
            !code.contains("BitVec.ofInt 64"),
            "must not emit BitVec.ofInt 64 for non-negative alloca offsets:\n{}",
            code
        );
        assert!(
            code.contains("theorem foldTestMonadicHigh_eval_eq"),
            "expected acyclic MonadicHigh_eval_eq helper:\n{}",
            code
        );
    }

    #[test]
    fn monadic_high_loop_call2_match_uses_try_dsimp_only() {
        // Loop with a 2-return Op::Call whose return values are both dead (no `_r.1`/`_r.2`
        // projection `let`s) and a second loop where a return value is live.
        let make_ir = |use_rets: bool| IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64, ParamTy::I64],
                    ops: vec![],
                    term: Term::Jump {
                        target: 1,
                        args: vec![0, 1],
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![ParamTy::I64, ParamTy::I64],
                    ops: vec![],
                    term: Term::CondBr {
                        cond: Cond::EqZero64(0),
                        t_bid: 3,
                        t_args: vec![1],
                        f_bid: 2,
                        f_args: vec![1, 0],
                    },
                },
                BasicBlock {
                    id: 2,
                    params: vec![ParamTy::I64, ParamTy::I64],
                    ops: vec![
                        Op::Call {
                            sym: 0,
                            args: vec![1],
                            ret_count: 2,
                vret_count: 0,
                        },
                        Op::Pure(PureOp::Const64(1), vec![]),
                        // env = [p0, p1, r0, r1, 1] -> p1 is db=3, const 1 is db=0
                        Op::Pure(PureOp::Sub64, vec![3, 0]),
                    ],
                    term: Term::Jump {
                        target: 1,
                        // env = [p0, p1, r0, r1, 1, p1-1]:
                        // db: 0=p1-1, 1=1, 2=r1, 3=r0, 4=p1, 5=p0
                        args: if use_rets { vec![3, 0] } else { vec![5, 0] },
                    },
                },
                BasicBlock {
                    id: 3,
                    params: vec![ParamTy::I64],
                    ops: vec![],
                    term: Term::Ret(vec![0]),
                },
            ],
        };

        let dwarf = DwarfHints::default();
        let opts = HighEmitOptions {
            hints: &dwarf,
            emit_lenses: false,
            rodata: None,
            typed_calls: false,
        };

        for (name, use_rets) in [("call2DeadLoop", false), ("call2LiveLoop", true)] {
            let ir = make_ir(use_rets);
            let code = emit_monadic_high_section(name, &ir, &opts)
                .expect("2-return call loop should emit MonadicHigh");
            if use_rets {
                assert!(
                    code.contains("let _r0 ← VDec.Extract.doCall2 0"),
                    "expected live-return `_r0` binding for {name}:\n{code}"
                );
            } else {
                assert!(
                    code.contains("let _ ← VDec.Extract.doCall2 0"),
                    "expected dead-return `_` binding for {name}:\n{code}"
                );
            }
            let step_refines_start = code
                .find(&format!("{name}MonadicHighLoopBlk2_step_refines"))
                .expect("expected Blk2_step_refines lemma");
            let step_refines = &code[step_refines_start..];
            assert!(
                step_refines.contains(
                    "  refine VDec.Extract.MProgTypedRefines.call2_match fun _ _ => ?_\n  try dsimp only\n"
                ),
                "expected `try dsimp only` after `call2_match` ({name}):\n{step_refines}"
            );
            assert!(
                !step_refines.contains("\n  dsimp only\n"),
                "must not emit bare `dsimp only` in _step_refines ({name}):\n{step_refines}"
            );
        }
    }

    #[test]
    fn typed_calls_opt_in_emits_clean_do_call_and_refines_without_ops_drop() {
        let dwarf = DwarfHints::default();
        // 1. Acyclic 2-block CFG calling 0-ret, 1-ret, and 2-ret callees.
        let acyclic_ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64],
                    ops: vec![
                        Op::Call {
                            sym: 0,
                            args: vec![0],
                            ret_count: 0,
                vret_count: 0,
                        },
                        Op::Call {
                            sym: 1,
                            args: vec![0],
                            ret_count: 1,
                vret_count: 0,
                        },
                    ],
                    term: Term::Jump {
                        target: 1,
                        args: vec![0],
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![ParamTy::I64],
                    ops: vec![
                        Op::Call {
                            sym: 2,
                            args: vec![0],
                            ret_count: 2,
                vret_count: 0,
                        },
                        Op::Pure(PureOp::Add64, vec![0, 1]),
                    ],
                    term: Term::Ret(vec![0]),
                },
            ],
        };

        let opts_default = HighEmitOptions {
            hints: &dwarf,
            emit_lenses: false,
            rodata: None,
            typed_calls: false,
        };
        let code_default = emit_monadic_high_section("acCalls", &acyclic_ir, &opts_default).unwrap();
        assert!(code_default.contains("theorem acCallsMonadicHigh_eval_eq"));
        assert!(code_default.contains("MProg.doCall "));

        let opts_typed = HighEmitOptions {
            hints: &dwarf,
            emit_lenses: false,
            rodata: None,
            typed_calls: true,
        };
        let code_typed = emit_monadic_high_section("acCalls", &acyclic_ir, &opts_typed).unwrap();
        assert!(
            !code_typed.contains("ops.drop"),
            "typed_calls must not emit ops.drop fallbacks:\n{code_typed}"
        );
        assert!(
            !code_typed.contains("MProg.doCall "),
            "typed_calls must not emit untyped MProg.doCall:\n{code_typed}"
        );
        assert!(code_typed.contains("VDec.Extract.doCall0 0"));
        assert!(code_typed.contains("VDec.Extract.doCall1 1"));
        assert!(code_typed.contains("VDec.Extract.doCall2 2"));
        assert!(code_typed.contains("VDec.Extract.MProgTypedRefines.call0_match"));
        assert!(code_typed.contains("VDec.Extract.MProgTypedRefines.call1_match"));
        assert!(code_typed.contains("VDec.Extract.MProgTypedRefines.call2_match"));
        assert!(code_typed.contains("theorem acCallsMonadicHigh_refines"));
        assert!(code_typed.contains("theorem acCallsMonadicHigh_eval_refines"));
        assert!(required_high_imports(&code_typed).contains(&"ProofLib.VDec.Extract.MonadicRefines"));

        // 2. Cyclic CFG with calls in both a non-SCC entry block and inside the loop SCC.
        let cyclic_ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64],
                    ops: vec![Op::Call {
                        sym: 0,
                        args: vec![0],
                        ret_count: 1,
                vret_count: 0,
                    }],
                    term: Term::Jump {
                        target: 1,
                        args: vec![0],
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![ParamTy::I64],
                    ops: vec![
                        Op::Pure(PureOp::Const64(0), vec![]),
                        Op::Pure(PureOp::SubFlags64, vec![1, 0]),
                    ],
                    term: Term::CondBr {
                        cond: Cond::Flags(crate::decode::CondCode::EQ, 0),
                        t_bid: 3,
                        t_args: vec![2],
                        f_bid: 2,
                        f_args: vec![2],
                    },
                },
                BasicBlock {
                    id: 2,
                    params: vec![ParamTy::I64],
                    ops: vec![Op::Call {
                        sym: 1,
                        args: vec![0],
                        ret_count: 1,
                vret_count: 0,
                    }],
                    term: Term::Jump {
                        target: 1,
                        args: vec![0],
                    },
                },
                BasicBlock {
                    id: 3,
                    params: vec![ParamTy::I64],
                    ops: vec![],
                    term: Term::Ret(vec![0]),
                },
            ],
        };
        let cyc_typed = emit_monadic_high_section("cyCalls", &cyclic_ir, &opts_typed).unwrap();
        assert!(
            !cyc_typed.contains("ops.drop"),
            "cyclic typed_calls must not emit ops.drop fallbacks:\n{cyc_typed}"
        );
        assert!(
            !cyc_typed.contains("MProg.doCall "),
            "cyclic typed_calls must not emit untyped MProg.doCall:\n{cyc_typed}"
        );
        assert!(cyc_typed.contains("VDec.Extract.doCall1 0"));
        assert!(cyc_typed.contains("VDec.Extract.doCall1 1"));
        assert!(cyc_typed.contains("theorem cyCallsMonadicHigh_refines"));
        assert!(cyc_typed.contains("theorem cyCallsMonadicHigh_eval_refines"));
        assert!(cyc_typed.contains("cyCallsMonadicHighScc0_refines"));
        assert!(cyc_typed.contains("cyCallsMonadicHighScc0_mono"));

        // 3. Default cyclic monadic-high (`typed_calls: false`) emits `*EvalMonadicFuel_mono`,
        //    which must split `tailCallIndirect` varg/vret counts to match `evalMonadicFuel`.
        let opts_default = HighEmitOptions {
            typed_calls: false,
            ..opts_typed
        };
        let cyc_default =
            emit_monadic_high_section("cyCalls", &cyclic_ir, &opts_default).unwrap();
        assert!(
            cyc_default.contains(
                "| tailCallIndirect _ _ vc vr => cases vc <;> cases vr <;> exact .refl _"
            ),
            "cyclic EvalMonadicFuel_mono must split tailCallIndirect varg/vret counts:\n{cyc_default}"
        );
        assert!(
            !cyc_default.contains("| tailCallIndirect _ _ _ _ => exact .refl _"),
            "cyclic EvalMonadicFuel_mono must not emit unsplit tailCallIndirect wildcard:\n{cyc_default}"
        );
    }
}
