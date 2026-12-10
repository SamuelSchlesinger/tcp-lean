// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Dynamic trace mining and off-kernel Z3 Houdini loop-invariant synthesizer (`[OUTSIDE TCB]`).
//!
//! Executes lifted `IrFn` control-flow graphs over deterministic concrete test corpora to
//! observe loop-header states and DWARF struct fields, mines candidate invariants and
//! termination measures, and filters candidates for 1-step inductiveness via an incremental
//! `z3` Houdini fixed-point loop.
//!
//! All synthesized invariants are pure Lean 4 `Prop` / `Nat` proof hints checked strictly by
//! the Lean kernel—never external solver axioms, `bv_decide`, `bv_oracle`, or `sorry`.

use crate::decode::{AtomicOp, CondCode, MemWidth};
use crate::dwarf_hints::{DwarfHints, StructHint, sanitize_lean_ident};
use crate::high_emit::{NaturalLoopNode, detect_natural_loop_forest};
use crate::lift::{Cond, IrFn, Op, ParamTy, PureOp, Term};
use crate::pure_emit::switch_unique_targets;
use anyhow::{Result, bail};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write as _;
use std::io::{BufRead, BufReader, Write as _};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::time::Instant;

// ---------------------------------------------------------------------------
// Public Data Structures
// ---------------------------------------------------------------------------

/// How a synthesized loop invariant was validated.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum InvariantProvenance {
    /// Verified 1-step inductive by the Z3 Houdini fixed-point filter.
    Z3Inductive,
    /// Consistent with all observed concrete traces (Z3 unavailable or loop body opaque).
    TraceOnly,
}

/// Structural family of a synthesized loop-header invariant.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum CandidateKind {
    /// Loop-head variable equals its initial header-entry value across all iterations.
    UnchangedVar {
        param_idx: usize,
        init_expr_lean: String,
    },
    /// DWARF struct field reachable from a loop-head base pointer is preserved across iterations.
    UnchangedStructField {
        base_param_idx: usize,
        struct_name: String,
        field_name: String,
        byte_offset: u64,
        byte_width: usize,
    },
    /// Loop-head variable advances by multiples of `stride`: `(v - v_0) % stride = 0`.
    StrideAligned { param_idx: usize, stride: u64 },
    /// Loop-head variable is unsigned non-decreasing from entry: `v_0 ≤ v`.
    MonotonicNonDec { param_idx: usize },
    /// Loop-head variable is unsigned non-increasing from entry: `v ≤ v_0`.
    MonotonicNonInc { param_idx: usize },
    /// Loop-head variable stays bounded by another loop-head variable (`v ≤ b` or `v < b`).
    UpperBound {
        param_idx: usize,
        bound_param_idx: usize,
        strict: bool,
    },
    /// Modular sum conservation between two changing loop-head variables: `a + b = a_0 + b_0`.
    SumConservation { lhs_idx: usize, rhs_idx: usize },
    /// Affine lockstep relation between pointer/index and counter (`increasing = true`:
    /// `ptr - ptr_0 = stride * (idx - idx_0)`; `increasing = false`:
    /// `ptr + stride * rem = ptr_0 + stride * rem_0`).
    AffineStep {
        ptr_idx: usize,
        counter_idx: usize,
        stride: u64,
        increasing: bool,
    },
}

/// A single synthesized loop-header invariant candidate.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct SynthesizedInvariant {
    pub kind: CandidateKind,
    /// Clean Lean 4 `Prop` expression over loop-head binder names and initial-state names.
    pub lean_prop: String,
    /// SMT-LIB2 Boolean expression used by Houdini.
    pub smt_expr: String,
    pub provenance: InvariantProvenance,
    /// True if inductiveness depends on unsigned non-overflow or pointer-region separation.
    pub requires_no_wrap: bool,
}

/// A synthesized loop termination measure (`Nat`-valued expression).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct SynthesizedMeasure {
    /// Clean Lean 4 `Nat` expression (e.g., `n.toNat` or `(endPtr - ptr).toNat / 8`).
    pub lean_expr: String,
    /// SMT-LIB2 bitvector expression checked for strict decrease (`bvult meas' meas`).
    pub smt_expr: String,
    pub z3_verified: bool,
}

/// Synthesis results for one natural loop inside a lifted function.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct LoopSynthResult {
    pub header_block: usize,
    pub loop_blocks: Vec<usize>,
    /// Lean binder names aligned 1-to-1 with `ir.blocks[header_block].params`.
    pub state_var_names: Vec<String>,
    pub traces_collected: usize,
    pub iterations_observed: usize,
    pub candidates_mined: usize,
    pub invariants: Vec<SynthesizedInvariant>,
    pub measure: Option<SynthesizedMeasure>,
    pub z3_elapsed_ms: u64,
    pub houdini_rounds: usize,
}

/// Options controlling concrete trace mining and Z3 Houdini filtering.
#[derive(Debug, Clone)]
pub struct SynthOptions<'a> {
    pub fn_name: &'a str,
    pub dwarf_hints: Option<&'a DwarfHints>,
    pub param_names: &'a [String],
    pub param_is_ptr: &'a [bool],
    pub use_z3: bool,
    pub max_runs: usize,
    pub max_steps_per_run: usize,
}

impl<'a> SynthOptions<'a> {
    /// Default synthesis options (`use_z3 = true`, `max_runs = 24`, `max_steps_per_run = 256`).
    pub fn new(fn_name: &'a str) -> Self {
        Self {
            fn_name,
            dwarf_hints: None,
            param_names: &[],
            param_is_ptr: &[],
            use_z3: true,
            max_runs: 24,
            max_steps_per_run: 256,
        }
    }
}

/// Per-function loop-invariant synthesis report.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct FnSynthReport {
    pub fn_name: String,
    pub loops: Vec<LoopSynthResult>,
}

// ---------------------------------------------------------------------------
// Trace Types & Static Analysis Helpers
// ---------------------------------------------------------------------------

/// Key identifying a scalar DWARF struct field attached to a loop-head parameter.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct FieldKey {
    base_param_idx: usize,
    struct_name: String,
    field_name: String,
    byte_offset: u64,
    byte_width: usize,
}

/// Observed execution trace for one dynamic invocation of a natural loop.
#[derive(Debug, Clone)]
struct LoopTrace {
    /// Sequence of header-arrival parameter snapshots (`s_0, s_1, ..., s_T`).
    states: Vec<Vec<u64>>,
    /// Sequence of DWARF struct field snapshots aligned with `states`.
    fields: Vec<BTreeMap<FieldKey, u64>>,
    /// For each state `t`, true if iteration `t` took a back-edge to the header.
    guard_taken: Vec<bool>,
}

/// Per-loop metadata gathered statically from the CFG and DWARF hints.
#[derive(Debug, Clone)]
struct LoopMeta {
    header: usize,
    loop_blocks: Vec<usize>,
    body_set: BTreeSet<usize>,
    state_var_names: Vec<String>,
    param_tys: Vec<ParamTy>,
    /// Mapping `header_param_idx -> (struct_name, StructHint)`.
    param_structs: BTreeMap<usize, StructHint>,
    /// True if header param `i` is dereferenced by a load/store inside the loop body.
    param_derefed: Vec<bool>,
    /// True if header param `i` originates from a pointer entry parameter.
    param_is_ptr: Vec<bool>,
    /// Entry parameter index from which header param `i` originated (directly or via offset).
    root_entry_param: Vec<Option<usize>>,
}

/// Coarse origin tracking through acyclic preheader blocks.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ValOrigin {
    EntryParam(usize),
    DerivedParam(usize),
    ScaledParam(usize),
    Const(u64),
    Other,
}

#[derive(Debug, Clone)]
struct ParamClassification {
    is_ptr: Vec<bool>,
    is_len: Vec<bool>,
    /// Pointer params that are dereferenced (vs. comparison-only end pointers).
    is_derefed_ptr: Vec<bool>,
}

fn mem_width_bytes(w: MemWidth) -> usize {
    match w {
        MemWidth::B8 => 1,
        MemWidth::H16 => 2,
        MemWidth::W32 => 4,
        MemWidth::X64 => 8,
    }
}

fn classify_entry_params(ir: &IrFn, opts: &SynthOptions<'_>) -> ParamClassification {
    let n = ir.params.len();
    let mut is_ptr = vec![false; n];
    let mut is_derefed_ptr = vec![false; n];
    let mut is_len = vec![false; n];

    // 1. Explicit flags and DWARF struct/type hints.
    for i in 0..n {
        if opts.param_is_ptr.get(i).copied().unwrap_or(false) {
            is_ptr[i] = true;
            is_derefed_ptr[i] = true;
        }
        if let Some(dh) = opts.dwarf_hints {
            if dh.param_structs.contains_key(&i) {
                is_ptr[i] = true;
                is_derefed_ptr[i] = true;
            }
            if let Some(ty_str) = dh.param_types.get(i) {
                let lower = ty_str.to_ascii_lowercase();
                if lower.contains('*') || lower.contains("ptr") {
                    is_ptr[i] = true;
                    is_derefed_ptr[i] = true;
                }
            }
        }
    }

    // 2. Forward dataflow across all blocks to find pointer origins and length/count uses.
    let nb = ir.blocks.len();
    let mut blk_in: Vec<Vec<Option<ValOrigin>>> = ir
        .blocks
        .iter()
        .map(|b| vec![None; b.params.len()])
        .collect();
    if ir.entry < nb {
        for i in 0..ir.blocks[ir.entry].params.len().min(n) {
            blk_in[ir.entry][i] = Some(ValOrigin::EntryParam(i));
        }
    }

    let join_origin = |a: Option<ValOrigin>, b: ValOrigin| -> Option<ValOrigin> {
        match a {
            None => Some(b),
            Some(prev) if prev == b => Some(prev),
            Some(ValOrigin::EntryParam(p)) if b == ValOrigin::DerivedParam(p) => {
                Some(ValOrigin::DerivedParam(p))
            }
            Some(ValOrigin::DerivedParam(p)) if b == ValOrigin::EntryParam(p) => {
                Some(ValOrigin::DerivedParam(p))
            }
            Some(_) => Some(ValOrigin::Other),
        }
    };

    let mut compared_to_zero = vec![false; n];
    let mut used_as_scaled_offset = vec![false; n];
    let mut decremented_by_small = vec![false; n];

    for _iter in 0..(nb * 4 + 8) {
        let mut changed = false;
        for (bi, blk) in ir.blocks.iter().enumerate() {
            let mut env: Vec<ValOrigin> = blk_in[bi]
                .iter()
                .map(|o| o.unwrap_or(ValOrigin::Other))
                .collect();
            let lookup = |env: &[ValOrigin], db: usize| -> ValOrigin {
                env.len()
                    .checked_sub(1 + db)
                    .and_then(|idx| env.get(idx))
                    .copied()
                    .unwrap_or(ValOrigin::Other)
            };

            for op in &blk.ops {
                match op {
                    Op::Pure(p, args) => {
                        let out = match p {
                            PureOp::Const32(c) => ValOrigin::Const(*c as u64),
                            PureOp::Const64(c) => ValOrigin::Const(*c),
                            PureOp::Add64 | PureOp::Add32 if args.len() == 2 => {
                                let a = lookup(&env, args[0]);
                                let b = lookup(&env, args[1]);
                                match (a, b) {
                                    (ValOrigin::EntryParam(k) | ValOrigin::DerivedParam(k), _)
                                        if !matches!(
                                            b,
                                            ValOrigin::EntryParam(_) | ValOrigin::DerivedParam(_)
                                        ) =>
                                    {
                                        ValOrigin::DerivedParam(k)
                                    }
                                    (_, ValOrigin::EntryParam(k) | ValOrigin::DerivedParam(k))
                                        if !matches!(
                                            a,
                                            ValOrigin::EntryParam(_) | ValOrigin::DerivedParam(_)
                                        ) =>
                                    {
                                        ValOrigin::DerivedParam(k)
                                    }
                                    _ => ValOrigin::Other,
                                }
                            }
                            PureOp::Sub64 | PureOp::Sub32 if args.len() == 2 => {
                                let a = lookup(&env, args[0]);
                                let b = lookup(&env, args[1]);
                                if let (
                                    ValOrigin::EntryParam(k) | ValOrigin::DerivedParam(k),
                                    ValOrigin::Const(c),
                                ) = (a, b)
                                {
                                    if c > 0 && c <= 16 {
                                        decremented_by_small[k] = true;
                                    }
                                    ValOrigin::DerivedParam(k)
                                } else {
                                    ValOrigin::Other
                                }
                            }
                            PureOp::SubFlags64 | PureOp::SubFlags32 if args.len() == 2 => {
                                let a = lookup(&env, args[0]);
                                let b = lookup(&env, args[1]);
                                if let (
                                    ValOrigin::EntryParam(k) | ValOrigin::DerivedParam(k),
                                    ValOrigin::Const(0),
                                ) = (a, b)
                                {
                                    compared_to_zero[k] = true;
                                }
                                ValOrigin::Other
                            }
                            PureOp::Shl64Imm(sh) | PureOp::Shl32Imm(sh)
                                if *sh >= 1 && *sh <= 4 && args.len() == 1 =>
                            {
                                match lookup(&env, args[0]) {
                                    ValOrigin::EntryParam(k) | ValOrigin::DerivedParam(k) => {
                                        used_as_scaled_offset[k] = true;
                                        ValOrigin::ScaledParam(k)
                                    }
                                    _ => ValOrigin::Other,
                                }
                            }
                            PureOp::Ubfm64(r, s) if args.len() == 1 && *s < *r => {
                                // Left shift encoded as UBFM (e.g., LSL #3 is UBFM 61, 60).
                                match lookup(&env, args[0]) {
                                    ValOrigin::EntryParam(k) | ValOrigin::DerivedParam(k) => {
                                        used_as_scaled_offset[k] = true;
                                        ValOrigin::ScaledParam(k)
                                    }
                                    _ => ValOrigin::Other,
                                }
                            }
                            PureOp::Mul64 | PureOp::Mul32 if args.len() == 2 => {
                                let a = lookup(&env, args[0]);
                                let b = lookup(&env, args[1]);
                                match (a, b) {
                                    (ValOrigin::EntryParam(k), ValOrigin::Const(c))
                                    | (ValOrigin::Const(c), ValOrigin::EntryParam(k))
                                        if c <= 64 =>
                                    {
                                        used_as_scaled_offset[k] = true;
                                        ValOrigin::ScaledParam(k)
                                    }
                                    _ => ValOrigin::Other,
                                }
                            }
                            PureOp::Zext32to64 | PureOp::Trunc64to32 if args.len() == 1 => {
                                lookup(&env, args[0])
                            }
                            _ => ValOrigin::Other,
                        };
                        env.push(out);
                    }
                    Op::Load { addr, .. }
                    | Op::LoadD { addr }
                    | Op::LoadQ { addr }
                    | Op::LoadAtomic { addr, .. }
                    | Op::AtomicRmw { addr, .. }
                    | Op::Cas { addr, .. }
                    | Op::Stxr { addr, .. } => {
                        if let ValOrigin::EntryParam(k) | ValOrigin::DerivedParam(k) =
                            lookup(&env, *addr)
                        {
                            is_ptr[k] = true;
                            is_derefed_ptr[k] = true;
                        }
                        env.push(ValOrigin::Other);
                    }
                    Op::LoadPair64 { addr } | Op::LoadPairQ { addr } => {
                        if let ValOrigin::EntryParam(k) | ValOrigin::DerivedParam(k) =
                            lookup(&env, *addr)
                        {
                            is_ptr[k] = true;
                            is_derefed_ptr[k] = true;
                        }
                        env.push(ValOrigin::Other);
                        env.push(ValOrigin::Other);
                    }
                    Op::LoadVecN { n, addr, .. } => {
                        if let ValOrigin::EntryParam(k) | ValOrigin::DerivedParam(k) =
                            lookup(&env, *addr)
                        {
                            is_ptr[k] = true;
                            is_derefed_ptr[k] = true;
                        }
                        for _ in 0..*n {
                            env.push(ValOrigin::Other);
                        }
                    }
                    Op::Store { addr, .. }
                    | Op::StoreD { addr, .. }
                    | Op::StoreQ { addr, .. }
                    | Op::StorePair64 { addr, .. }
                    | Op::StorePairQ { addr, .. }
                    | Op::StoreVecN { addr, .. }
                    | Op::StoreAtomic { addr, .. } => {
                        if let ValOrigin::EntryParam(k) | ValOrigin::DerivedParam(k) =
                            lookup(&env, *addr)
                        {
                            is_ptr[k] = true;
                            is_derefed_ptr[k] = true;
                        }
                    }
                    Op::Undef64 => env.push(ValOrigin::Other),
                    Op::Call { ret_count, .. } | Op::CallIndirect { ret_count, .. } => {
                        for _ in 0..*ret_count {
                            env.push(ValOrigin::Other);
                        }
                    }
                }
            }

            if let Term::CondBr { cond, .. } = &blk.term {
                match *cond {
                    Cond::EqZero32(db)
                    | Cond::NeZero32(db)
                    | Cond::EqZero64(db)
                    | Cond::NeZero64(db) => {
                        if let ValOrigin::EntryParam(k) | ValOrigin::DerivedParam(k) =
                            lookup(&env, db)
                        {
                            compared_to_zero[k] = true;
                        }
                    }
                    _ => {}
                }
            }

            let mut propagate = |tgt: usize, args: &[usize]| {
                if tgt >= nb {
                    return;
                }
                for (pi, &db) in args.iter().enumerate() {
                    if pi < blk_in[tgt].len() {
                        let o = lookup(&env, db);
                        let merged = join_origin(blk_in[tgt][pi], o);
                        if merged != blk_in[tgt][pi] {
                            blk_in[tgt][pi] = merged;
                            changed = true;
                        }
                    }
                }
            };

            match &blk.term {
                Term::Jump { target, args } => propagate(*target, args),
                Term::CondBr {
                    t_bid,
                    t_args,
                    f_bid,
                    f_args,
                    ..
                } => {
                    propagate(*t_bid, t_args);
                    propagate(*f_bid, f_args);
                }
                Term::Switch { cases, .. } => {
                    for (_, tgt, cargs) in cases {
                        propagate(*tgt, cargs);
                    }
                }
                Term::Ret(_)
                | Term::TailCall { .. }
                | Term::CallNoRet { .. }
                | Term::TailCallIndirect { .. }
                | Term::Unreachable => {}
            }
        }
        if !changed {
            break;
        }
    }

    for i in 0..n {
        if is_ptr[i] {
            continue;
        }
        let pname = resolve_entry_param_name(opts, i).to_ascii_lowercase();
        let name_looks_len = matches!(
            pname.as_str(),
            "n" | "len" | "length" | "count" | "cnt" | "size" | "sz" | "num" | "rem" | "limit"
        ) || pname.ends_with("_len")
            || pname.ends_with("_count")
            || pname.ends_with("_size");
        if name_looks_len
            || compared_to_zero[i]
            || used_as_scaled_offset[i]
            || decremented_by_small[i]
        {
            is_len[i] = true;
        }
    }

    ParamClassification {
        is_ptr,
        is_len,
        is_derefed_ptr,
    }
}

fn resolve_entry_param_name(opts: &SynthOptions<'_>, idx: usize) -> String {
    if let Some(s) = opts.param_names.get(idx).filter(|s| !s.is_empty()) {
        return sanitize_lean_ident(s, &format!("arg{}", idx));
    }
    if let Some(dh) = opts.dwarf_hints {
        return dh.param_name(idx);
    }
    format!("arg{}", idx)
}

fn build_loop_meta(
    ir: &IrFn,
    node: &NaturalLoopNode,
    opts: &SynthOptions<'_>,
    cls: &ParamClassification,
) -> LoopMeta {
    let header = node.header;
    let header_blk = &ir.blocks[header];
    let p_count = header_blk.params.len();
    let nb = ir.blocks.len();

    // Forward origin analysis on non-loop blocks to map preheader edges into `header`.
    let mut blk_in: Vec<Vec<Option<ValOrigin>>> = ir
        .blocks
        .iter()
        .map(|b| vec![None; b.params.len()])
        .collect();
    if ir.entry < nb {
        for i in 0..ir.blocks[ir.entry].params.len().min(ir.params.len()) {
            blk_in[ir.entry][i] = Some(ValOrigin::EntryParam(i));
        }
    }

    let join = |a: Option<ValOrigin>, b: ValOrigin| -> Option<ValOrigin> {
        match a {
            None => Some(b),
            Some(prev) if prev == b => Some(prev),
            Some(ValOrigin::EntryParam(k)) if b == ValOrigin::DerivedParam(k) => {
                Some(ValOrigin::DerivedParam(k))
            }
            Some(ValOrigin::DerivedParam(k)) if b == ValOrigin::EntryParam(k) => {
                Some(ValOrigin::DerivedParam(k))
            }
            Some(_) => Some(ValOrigin::Other),
        }
    };

    let mut header_entry_origins: Vec<Option<ValOrigin>> = vec![None; p_count];
    if header == ir.entry {
        for i in 0..p_count.min(ir.params.len()) {
            header_entry_origins[i] = Some(ValOrigin::EntryParam(i));
        }
    } else {
        for _ in 0..(nb * 3 + 4) {
            let mut changed = false;
            for (bi, blk) in ir.blocks.iter().enumerate() {
                if node.body.contains(&bi) {
                    continue;
                }
                let mut env: Vec<ValOrigin> = blk_in[bi]
                    .iter()
                    .map(|o| o.unwrap_or(ValOrigin::Other))
                    .collect();
                let lookup = |env: &[ValOrigin], db: usize| -> ValOrigin {
                    env.len()
                        .checked_sub(1 + db)
                        .and_then(|idx| env.get(idx))
                        .copied()
                        .unwrap_or(ValOrigin::Other)
                };
                for op in &blk.ops {
                    match op {
                        Op::Pure(p, args) => {
                            let out = match p {
                                PureOp::Const32(c) => ValOrigin::Const(*c as u64),
                                PureOp::Const64(c) => ValOrigin::Const(*c),
                                PureOp::Zext32to64 | PureOp::Trunc64to32 if args.len() == 1 => {
                                    lookup(&env, args[0])
                                }
                                PureOp::Add64 | PureOp::Add32 if args.len() == 2 => {
                                    let a = lookup(&env, args[0]);
                                    let b = lookup(&env, args[1]);
                                    match (a, b) {
                                        (
                                            ValOrigin::EntryParam(k) | ValOrigin::DerivedParam(k),
                                            _,
                                        ) if !matches!(
                                            b,
                                            ValOrigin::EntryParam(_) | ValOrigin::DerivedParam(_)
                                        ) =>
                                        {
                                            ValOrigin::DerivedParam(k)
                                        }
                                        (
                                            _,
                                            ValOrigin::EntryParam(k) | ValOrigin::DerivedParam(k),
                                        ) if !matches!(
                                            a,
                                            ValOrigin::EntryParam(_) | ValOrigin::DerivedParam(_)
                                        ) =>
                                        {
                                            ValOrigin::DerivedParam(k)
                                        }
                                        _ => ValOrigin::Other,
                                    }
                                }
                                PureOp::Sub64 | PureOp::Sub32 if args.len() == 2 => {
                                    match lookup(&env, args[0]) {
                                        ValOrigin::EntryParam(k) | ValOrigin::DerivedParam(k) => {
                                            ValOrigin::DerivedParam(k)
                                        }
                                        _ => ValOrigin::Other,
                                    }
                                }
                                _ => ValOrigin::Other,
                            };
                            env.push(out);
                        }
                        Op::Undef64
                        | Op::Load { .. }
                        | Op::LoadD { .. }
                        | Op::LoadQ { .. }
                        | Op::LoadAtomic { .. }
                        | Op::AtomicRmw { .. }
                        | Op::Cas { .. }
                        | Op::Stxr { .. } => env.push(ValOrigin::Other),
                        Op::LoadPair64 { .. } | Op::LoadPairQ { .. } => {
                            env.push(ValOrigin::Other);
                            env.push(ValOrigin::Other);
                        }
                        Op::LoadVecN { n, .. } => {
                            for _ in 0..*n {
                                env.push(ValOrigin::Other);
                            }
                        }
                        Op::Call { ret_count, .. } | Op::CallIndirect { ret_count, .. } => {
                            for _ in 0..*ret_count {
                                env.push(ValOrigin::Other);
                            }
                        }
                        Op::Store { .. }
                        | Op::StoreD { .. }
                        | Op::StoreQ { .. }
                        | Op::StorePair64 { .. }
                        | Op::StorePairQ { .. }
                        | Op::StoreVecN { .. }
                        | Op::StoreAtomic { .. } => {}
                    }
                }
                let mut prop = |tgt: usize, args: &[usize]| {
                    if tgt == header {
                        for (pi, &db) in args.iter().enumerate() {
                            if pi < p_count {
                                let o = lookup(&env, db);
                                let merged = join(header_entry_origins[pi], o);
                                if merged != header_entry_origins[pi] {
                                    header_entry_origins[pi] = merged;
                                    changed = true;
                                }
                            }
                        }
                    } else if tgt < nb && !node.body.contains(&tgt) {
                        for (pi, &db) in args.iter().enumerate() {
                            if pi < blk_in[tgt].len() {
                                let o = lookup(&env, db);
                                let merged = join(blk_in[tgt][pi], o);
                                if merged != blk_in[tgt][pi] {
                                    blk_in[tgt][pi] = merged;
                                    changed = true;
                                }
                            }
                        }
                    }
                };
                match &blk.term {
                    Term::Jump { target, args } => prop(*target, args),
                    Term::CondBr {
                        t_bid,
                        t_args,
                        f_bid,
                        f_args,
                        ..
                    } => {
                        prop(*t_bid, t_args);
                        prop(*f_bid, f_args);
                    }
                    Term::Switch { cases, .. } => {
                        for (_, tgt, cargs) in cases {
                            prop(*tgt, cargs);
                        }
                    }
                    Term::Ret(_)
                    | Term::TailCall { .. }
                    | Term::CallNoRet { .. }
                    | Term::TailCallIndirect { .. }
                    | Term::Unreachable => {}
                }
            }
            if !changed {
                break;
            }
        }
    }

    // Check which header params are dereferenced inside the loop body.
    let mut param_derefed = vec![false; p_count];
    {
        let mut l_in: BTreeMap<usize, Vec<Option<usize>>> = BTreeMap::new();
        for &b in &node.body {
            l_in.insert(b, vec![None; ir.blocks[b].params.len()]);
        }
        if let Some(h_in) = l_in.get_mut(&header) {
            for (i, slot) in h_in.iter_mut().enumerate() {
                *slot = Some(i);
            }
        }
        for _ in 0..(node.body.len() * 3 + 2) {
            let mut changed = false;
            for &bi in &node.body {
                let blk = &ir.blocks[bi];
                let mut env: Vec<Option<usize>> = l_in[&bi].clone();
                let lookup = |env: &[Option<usize>], db: usize| -> Option<usize> {
                    env.len()
                        .checked_sub(1 + db)
                        .and_then(|idx| env.get(idx))
                        .copied()
                        .flatten()
                };
                for op in &blk.ops {
                    match op {
                        Op::Pure(p, args) => {
                            let out = match p {
                                PureOp::Add64 | PureOp::Sub64 if args.len() == 2 => {
                                    let a = lookup(&env, args[0]);
                                    let b = lookup(&env, args[1]);
                                    match (a, b) {
                                        (Some(k), None) | (None, Some(k)) => Some(k),
                                        _ => None,
                                    }
                                }
                                PureOp::Zext32to64 | PureOp::Trunc64to32 if args.len() == 1 => {
                                    lookup(&env, args[0])
                                }
                                _ => None,
                            };
                            env.push(out);
                        }
                        Op::Load { addr, .. }
                        | Op::LoadD { addr }
                        | Op::LoadQ { addr }
                        | Op::LoadAtomic { addr, .. }
                        | Op::AtomicRmw { addr, .. }
                        | Op::Cas { addr, .. }
                        | Op::Stxr { addr, .. } => {
                            if let Some(hp) = lookup(&env, *addr) {
                                param_derefed[hp] = true;
                            }
                            env.push(None);
                        }
                        Op::LoadPair64 { addr } | Op::LoadPairQ { addr } => {
                            if let Some(hp) = lookup(&env, *addr) {
                                param_derefed[hp] = true;
                            }
                            env.push(None);
                            env.push(None);
                        }
                        Op::LoadVecN { n, addr, .. } => {
                            if let Some(hp) = lookup(&env, *addr) {
                                param_derefed[hp] = true;
                            }
                            for _ in 0..*n {
                                env.push(None);
                            }
                        }
                        Op::Store { addr, .. }
                        | Op::StoreD { addr, .. }
                        | Op::StoreQ { addr, .. }
                        | Op::StorePair64 { addr, .. }
                        | Op::StorePairQ { addr, .. }
                        | Op::StoreVecN { addr, .. }
                        | Op::StoreAtomic { addr, .. } => {
                            if let Some(hp) = lookup(&env, *addr) {
                                param_derefed[hp] = true;
                            }
                        }
                        Op::Undef64 => env.push(None),
                        Op::Call { ret_count, .. } | Op::CallIndirect { ret_count, .. } => {
                            for _ in 0..*ret_count {
                                env.push(None);
                            }
                        }
                    }
                }
                let mut prop_body = |tgt: usize, args: &[usize]| {
                    if tgt != header && node.body.contains(&tgt) {
                        if let Some(t_in) = l_in.get_mut(&tgt) {
                            for (pi, &db) in args.iter().enumerate() {
                                if pi < t_in.len() && t_in[pi].is_none() {
                                    if let Some(hp) = lookup(&env, db) {
                                        t_in[pi] = Some(hp);
                                        changed = true;
                                    }
                                }
                            }
                        }
                    }
                };
                match &blk.term {
                    Term::Jump { target, args } => prop_body(*target, args),
                    Term::CondBr {
                        t_bid,
                        t_args,
                        f_bid,
                        f_args,
                        ..
                    } => {
                        prop_body(*t_bid, t_args);
                        prop_body(*f_bid, f_args);
                    }
                    Term::Switch { cases, .. } => {
                        for (_, tgt, cargs) in cases {
                            prop_body(*tgt, cargs);
                        }
                    }
                    Term::Ret(_)
                    | Term::TailCall { .. }
                    | Term::CallNoRet { .. }
                    | Term::TailCallIndirect { .. }
                    | Term::Unreachable => {}
                }
            }
            if !changed {
                break;
            }
        }
    }

    let mut used_names: BTreeSet<String> = BTreeSet::new();
    let mut state_var_names = Vec::with_capacity(p_count);
    let mut param_structs = BTreeMap::new();
    let mut param_is_ptr = vec![false; p_count];
    let mut root_entry_param = vec![None; p_count];

    for i in 0..p_count {
        let base_name = match header_entry_origins[i] {
            Some(ValOrigin::EntryParam(k)) => {
                root_entry_param[i] = Some(k);
                if cls.is_ptr.get(k).copied().unwrap_or(false) {
                    param_is_ptr[i] = true;
                }
                if let Some(dh) = opts.dwarf_hints {
                    if let Some(sname) = dh.param_structs.get(&k) {
                        if let Some(sh) = dh.find_struct(sname) {
                            param_structs.insert(i, sh.clone());
                            param_is_ptr[i] = true;
                        }
                    }
                }
                resolve_entry_param_name(opts, k)
            }
            Some(ValOrigin::DerivedParam(k)) => {
                root_entry_param[i] = Some(k);
                if cls.is_ptr.get(k).copied().unwrap_or(false) {
                    param_is_ptr[i] = true;
                }
                format!("s{}", i)
            }
            _ => format!("s{}", i),
        };
        if param_derefed[i] {
            param_is_ptr[i] = true;
        }
        let mut unique = sanitize_lean_ident(&base_name, &format!("s{}", i));
        if !used_names.insert(unique.clone()) {
            let mut suffix = 1usize;
            loop {
                let cand = format!("{}_{}", unique, suffix);
                if used_names.insert(cand.clone()) {
                    unique = cand;
                    break;
                }
                suffix += 1;
            }
        }
        state_var_names.push(unique);
    }

    let loop_blocks: Vec<usize> = node.body.iter().copied().collect();

    LoopMeta {
        header,
        loop_blocks,
        body_set: node.body.clone(),
        state_var_names,
        param_tys: header_blk.params.clone(),
        param_structs,
        param_derefed,
        param_is_ptr,
        root_entry_param,
    }
}

// ---------------------------------------------------------------------------
// Deterministic Concrete IrFn Interpreter & Trace Miner
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Val {
    I32(u32),
    I64(u64),
    V128(u128),
    Flags(u8),
}

impl Val {
    fn as_u64(self) -> u64 {
        match self {
            Val::I32(v) => v as u64,
            Val::I64(v) => v,
            Val::V128(v) => v as u64,
            Val::Flags(f) => f as u64,
        }
    }

    fn as_u32(self) -> u32 {
        match self {
            Val::I32(v) => v,
            Val::I64(v) => v as u32,
            Val::V128(v) => v as u32,
            Val::Flags(f) => f as u32,
        }
    }

    fn as_u128(self) -> u128 {
        match self {
            Val::I32(v) => v as u128,
            Val::I64(v) => v as u128,
            Val::V128(v) => v,
            Val::Flags(f) => f as u128,
        }
    }

    fn as_flags(self) -> u8 {
        match self {
            Val::Flags(f) => f & 0xf,
            Val::I32(v) => (v as u8) & 0xf,
            Val::I64(v) => (v as u8) & 0xf,
            Val::V128(v) => (v as u8) & 0xf,
        }
    }

    fn coerce_to(self, ty: ParamTy) -> Self {
        match ty {
            ParamTy::I32 => Val::I32(self.as_u32()),
            ParamTy::I64 => Val::I64(self.as_u64()),
            ParamTy::V128 => Val::V128(self.as_u128()),
            ParamTy::Flags => Val::Flags(self.as_flags()),
        }
    }
}

/// Deterministic byte-addressable virtual memory with explicit valid allocation windows.
struct FlatMem {
    bytes: BTreeMap<u64, u8>,
    regions: Vec<(u64, u64)>,
    alloca_bases: Vec<u64>,
}

impl FlatMem {
    fn new() -> Self {
        Self {
            bytes: BTreeMap::new(),
            regions: Vec::new(),
            alloca_bases: Vec::new(),
        }
    }

    fn add_region(&mut self, base: u64, size: u64, seed: u64) {
        let end = base.saturating_add(size);
        self.regions.push((base, end));
        // Fill region with deterministic pseudo-random non-zero 64-bit words.
        let mut st = splitmix64(seed ^ base);
        let mut off = 0u64;
        while off + 8 <= size {
            st = splitmix64(st);
            let w = (st & 0xffff_ffff) | 1;
            let le = w.to_le_bytes();
            for (i, &b) in le.iter().enumerate() {
                self.bytes.insert(base + off + i as u64, b);
            }
            off += 8;
        }
        while off < size {
            st = splitmix64(st);
            self.bytes.insert(base + off, (st as u8) | 1);
            off += 1;
        }
    }

    fn in_bounds(&self, addr: u64, len: usize) -> bool {
        let Some(end) = addr.checked_add(len as u64) else {
            return false;
        };
        self.regions.iter().any(|&(lo, hi)| addr >= lo && end <= hi)
    }

    fn read_le_u64(&self, addr: u64, nbytes: usize) -> Result<u64> {
        if !self.in_bounds(addr, nbytes) {
            bail!("OOB read at {:#x} ({} bytes)", addr, nbytes);
        }
        let mut acc = 0u64;
        for i in 0..nbytes {
            let b = self.bytes.get(&(addr + i as u64)).copied().unwrap_or(0);
            acc |= (b as u64) << (i * 8);
        }
        Ok(acc)
    }

    fn read_le_u128(&self, addr: u64) -> Result<u128> {
        let lo = self.read_le_u64(addr, 8)? as u128;
        let hi = self.read_le_u64(addr.wrapping_add(8), 8)? as u128;
        Ok(lo | (hi << 64))
    }

    fn write_le_u64(&mut self, addr: u64, nbytes: usize, val: u64) -> Result<()> {
        if !self.in_bounds(addr, nbytes) {
            bail!("OOB write at {:#x} ({} bytes)", addr, nbytes);
        }
        for i in 0..nbytes {
            self.bytes.insert(addr + i as u64, ((val >> (i * 8)) & 0xff) as u8);
        }
        Ok(())
    }

    fn write_le_u128(&mut self, addr: u64, val: u128) -> Result<()> {
        self.write_le_u64(addr, 8, val as u64)?;
        self.write_le_u64(addr.wrapping_add(8), 8, (val >> 64) as u64)
    }
}

fn splitmix64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

fn eval_cond_code(cond: CondCode, flags: u8) -> bool {
    let n = ((flags >> 3) & 1) != 0;
    let z = ((flags >> 2) & 1) != 0;
    let c = ((flags >> 1) & 1) != 0;
    let v = (flags & 1) != 0;
    match cond {
        CondCode::EQ => z,
        CondCode::NE => !z,
        CondCode::CS => c,
        CondCode::CC => !c,
        CondCode::MI => n,
        CondCode::PL => !n,
        CondCode::VS => v,
        CondCode::VC => !v,
        CondCode::HI => c && !z,
        CondCode::LS => !c || z,
        CondCode::GE => n == v,
        CondCode::LT => n != v,
        CondCode::GT => !z && (n == v),
        CondCode::LE => z || (n != v),
        CondCode::AL | CondCode::NV => true,
    }
}

fn pack_nzcv(n: bool, z: bool, c: bool, v: bool) -> u8 {
    ((n as u8) << 3) | ((z as u8) << 2) | ((c as u8) << 1) | (v as u8)
}

fn eval_add_flags_32(x: u32, y: u32, cin: u32) -> u8 {
    let sum = (x as u64) + (y as u64) + (cin as u64);
    let res = sum as u32;
    let n = (res >> 31) != 0;
    let z = res == 0;
    let c = (sum >> 32) != 0;
    let v = ((x >> 31) == (y >> 31)) && ((res >> 31) != (x >> 31));
    pack_nzcv(n, z, c, v)
}

fn eval_add_flags_64(x: u64, y: u64, cin: u64) -> u8 {
    let sum = (x as u128) + (y as u128) + (cin as u128);
    let res = sum as u64;
    let n = (res >> 63) != 0;
    let z = res == 0;
    let c = (sum >> 64) != 0;
    let v = ((x >> 63) == (y >> 63)) && ((res >> 63) != (x >> 63));
    pack_nzcv(n, z, c, v)
}

fn eval_sub_flags_32(x: u32, y: u32) -> u8 {
    let res = x.wrapping_sub(y);
    let n = (res >> 31) != 0;
    let z = res == 0;
    let c = x >= y;
    let v = ((x >> 31) != (y >> 31)) && ((res >> 31) != (x >> 31));
    pack_nzcv(n, z, c, v)
}

fn eval_sub_flags_64(x: u64, y: u64) -> u8 {
    let res = x.wrapping_sub(y);
    let n = (res >> 63) != 0;
    let z = res == 0;
    let c = x >= y;
    let v = ((x >> 63) != (y >> 63)) && ((res >> 63) != (x >> 63));
    pack_nzcv(n, z, c, v)
}

fn eval_bitfield(w: u32, kind: u8, dst: u64, src: u64, immr: u8, imms: u8) -> u64 {
    let mask_w: u64 = if w == 64 { u64::MAX } else { (1u64 << w) - 1 };
    let r = (immr as u32) % w;
    let s = (imms as u32) % w;
    let src = src & mask_w;
    let dst = dst & mask_w;
    let out = if s >= r {
        let len = s - r + 1;
        let field_mask = if len == 64 { u64::MAX } else { (1u64 << len) - 1 };
        let field = (src >> r) & field_mask;
        match kind {
            0 => field,
            1 => {
                if len == 64 {
                    field
                } else {
                    let sign_bit = 1u64 << (len - 1);
                    if (field & sign_bit) != 0 {
                        field | (!field_mask)
                    } else {
                        field
                    }
                }
            }
            _ => (dst & !field_mask) | field,
        }
    } else {
        let pos = w - r;
        let len = (s + 1).min(w - pos);
        let field_mask = if len == 64 { u64::MAX } else { (1u64 << len) - 1 };
        let field = src & field_mask;
        let shifted = field << pos;
        match kind {
            0 => shifted,
            1 => {
                let top_bit = pos + len - 1;
                if top_bit + 1 < w && ((shifted >> top_bit) & 1) != 0 {
                    let hi_mask = !((1u64 << (top_bit + 1)) - 1);
                    shifted | hi_mask
                } else {
                    shifted
                }
            }
            _ => {
                let clear_mask = field_mask << pos;
                (dst & !clear_mask) | shifted
            }
        }
    };
    out & mask_w
}

fn eval_cls(val: u64, w: u32) -> u64 {
    let top = (val >> (w - 1)) & 1;
    let mut count = 0u64;
    for bit in (0..(w - 1)).rev() {
        if ((val >> bit) & 1) == top {
            count += 1;
        } else {
            break;
        }
    }
    count
}

fn eval_pure_op(op: &PureOp, args: &[usize], env: &[Val], mem: &FlatMem) -> Result<Val> {
    let lookup = |db: usize| -> Result<Val> {
        let idx = env
            .len()
            .checked_sub(1 + db)
            .ok_or_else(|| anyhow::anyhow!("De Bruijn index {} out of bounds", db))?;
        Ok(env[idx])
    };
    let g64 = |i: usize| -> Result<u64> { Ok(lookup(args[i])?.as_u64()) };
    let g32 = |i: usize| -> Result<u32> { Ok(lookup(args[i])?.as_u32()) };
    let g128 = |i: usize| -> Result<u128> { Ok(lookup(args[i])?.as_u128()) };
    let gfl = |i: usize| -> Result<u8> { Ok(lookup(args[i])?.as_flags()) };

    match *op {
        PureOp::Const32(v) => Ok(Val::I32(v)),
        PureOp::Const64(v) => Ok(Val::I64(v)),
        PureOp::Const128(v) => Ok(Val::V128(v)),
        PureOp::AllocaAddr(id, off) => {
            let base = *mem
                .alloca_bases
                .get(id)
                .ok_or_else(|| anyhow::anyhow!("alloca id {} out of bounds", id))?;
            Ok(Val::I64(base.wrapping_add(off as u64)))
        }
        PureOp::SymAddr(sym, off) => {
            let base = 0x2000_0000u64.wrapping_add((sym as u64).wrapping_mul(0x0001_0000));
            Ok(Val::I64(base.wrapping_add(off as u64)))
        }
        PureOp::Add32 => Ok(Val::I32(g32(0)?.wrapping_add(g32(1)?))),
        PureOp::Add64 => Ok(Val::I64(g64(0)?.wrapping_add(g64(1)?))),
        PureOp::Sub32 => Ok(Val::I32(g32(0)?.wrapping_sub(g32(1)?))),
        PureOp::Sub64 => Ok(Val::I64(g64(0)?.wrapping_sub(g64(1)?))),
        PureOp::Adc32 => {
            let cin = ((gfl(2)? >> 1) & 1) as u32;
            Ok(Val::I32(g32(0)?.wrapping_add(g32(1)?).wrapping_add(cin)))
        }
        PureOp::Adc64 => {
            let cin = ((gfl(2)? >> 1) & 1) as u64;
            Ok(Val::I64(g64(0)?.wrapping_add(g64(1)?).wrapping_add(cin)))
        }
        PureOp::Sbc32 => {
            let cin = ((gfl(2)? >> 1) & 1) as u32;
            Ok(Val::I32(g32(0)?.wrapping_add(!g32(1)?).wrapping_add(cin)))
        }
        PureOp::Sbc64 => {
            let cin = ((gfl(2)? >> 1) & 1) as u64;
            Ok(Val::I64(g64(0)?.wrapping_add(!g64(1)?).wrapping_add(cin)))
        }
        PureOp::Mul32 => Ok(Val::I32(g32(0)?.wrapping_mul(g32(1)?))),
        PureOp::Mul64 => Ok(Val::I64(g64(0)?.wrapping_mul(g64(1)?))),
        PureOp::Madd32 => Ok(Val::I32(g32(2)?.wrapping_add(g32(0)?.wrapping_mul(g32(1)?)))),
        PureOp::Madd64 => Ok(Val::I64(g64(2)?.wrapping_add(g64(0)?.wrapping_mul(g64(1)?)))),
        PureOp::Msub32 => Ok(Val::I32(g32(2)?.wrapping_sub(g32(0)?.wrapping_mul(g32(1)?)))),
        PureOp::Msub64 => Ok(Val::I64(g64(2)?.wrapping_sub(g64(0)?.wrapping_mul(g64(1)?)))),
        PureOp::Umaddl => Ok(Val::I64(
            g64(2)?.wrapping_add((g32(0)? as u64).wrapping_mul(g32(1)? as u64)),
        )),
        PureOp::Umsubl => Ok(Val::I64(
            g64(2)?.wrapping_sub((g32(0)? as u64).wrapping_mul(g32(1)? as u64)),
        )),
        PureOp::Smaddl => Ok(Val::I64(
            g64(2)?.wrapping_add(((g32(0)? as i32 as i64).wrapping_mul(g32(1)? as i32 as i64)) as u64),
        )),
        PureOp::Smsubl => Ok(Val::I64(
            g64(2)?.wrapping_sub(((g32(0)? as i32 as i64).wrapping_mul(g32(1)? as i32 as i64)) as u64),
        )),
        PureOp::Umulh => {
            let p = (g64(0)? as u128).wrapping_mul(g64(1)? as u128);
            Ok(Val::I64((p >> 64) as u64))
        }
        PureOp::Smulh => {
            let p = (g64(0)? as i64 as i128).wrapping_mul(g64(1)? as i64 as i128);
            Ok(Val::I64((p >> 64) as u64))
        }
        PureOp::Udiv32 => {
            let y = g32(1)?;
            Ok(Val::I32(if y == 0 { 0 } else { g32(0)? / y }))
        }
        PureOp::Udiv64 => {
            let y = g64(1)?;
            Ok(Val::I64(if y == 0 { 0 } else { g64(0)? / y }))
        }
        PureOp::Sdiv32 => {
            let x = g32(0)? as i32;
            let y = g32(1)? as i32;
            let r = if y == 0 { 0 } else { x.wrapping_div(y) };
            Ok(Val::I32(r as u32))
        }
        PureOp::Sdiv64 => {
            let x = g64(0)? as i64;
            let y = g64(1)? as i64;
            let r = if y == 0 { 0 } else { x.wrapping_div(y) };
            Ok(Val::I64(r as u64))
        }
        PureOp::AddFlags32 => Ok(Val::Flags(eval_add_flags_32(g32(0)?, g32(1)?, 0))),
        PureOp::AddFlags64 => Ok(Val::Flags(eval_add_flags_64(g64(0)?, g64(1)?, 0))),
        PureOp::SubFlags32 => Ok(Val::Flags(eval_sub_flags_32(g32(0)?, g32(1)?))),
        PureOp::SubFlags64 => Ok(Val::Flags(eval_sub_flags_64(g64(0)?, g64(1)?))),
        PureOp::AdcFlags32 => {
            let cin = ((gfl(2)? >> 1) & 1) as u32;
            Ok(Val::Flags(eval_add_flags_32(g32(0)?, g32(1)?, cin)))
        }
        PureOp::AdcFlags64 => {
            let cin = ((gfl(2)? >> 1) & 1) as u64;
            Ok(Val::Flags(eval_add_flags_64(g64(0)?, g64(1)?, cin)))
        }
        PureOp::SbcFlags32 => {
            let cin = ((gfl(2)? >> 1) & 1) as u32;
            Ok(Val::Flags(eval_add_flags_32(g32(0)?, !g32(1)?, cin)))
        }
        PureOp::SbcFlags64 => {
            let cin = ((gfl(2)? >> 1) & 1) as u64;
            Ok(Val::Flags(eval_add_flags_64(g64(0)?, !g64(1)?, cin)))
        }
        PureOp::And32 => Ok(Val::I32(g32(0)? & g32(1)?)),
        PureOp::And64 => Ok(Val::I64(g64(0)? & g64(1)?)),
        PureOp::Or32 => Ok(Val::I32(g32(0)? | g32(1)?)),
        PureOp::Or64 => Ok(Val::I64(g64(0)? | g64(1)?)),
        PureOp::Xor32 => Ok(Val::I32(g32(0)? ^ g32(1)?)),
        PureOp::Xor64 => Ok(Val::I64(g64(0)? ^ g64(1)?)),
        PureOp::Bic32 => Ok(Val::I32(g32(0)? & !g32(1)?)),
        PureOp::Bic64 => Ok(Val::I64(g64(0)? & !g64(1)?)),
        PureOp::Orn32 => Ok(Val::I32(g32(0)? | !g32(1)?)),
        PureOp::Orn64 => Ok(Val::I64(g64(0)? | !g64(1)?)),
        PureOp::Eon32 => Ok(Val::I32(g32(0)? ^ !g32(1)?)),
        PureOp::Eon64 => Ok(Val::I64(g64(0)? ^ !g64(1)?)),
        PureOp::Not32 => Ok(Val::I32(!g32(0)?)),
        PureOp::Not64 => Ok(Val::I64(!g64(0)?)),
        PureOp::AndFlags32 => {
            let r = g32(0)? & g32(1)?;
            Ok(Val::Flags(pack_nzcv((r >> 31) != 0, r == 0, false, false)))
        }
        PureOp::AndFlags64 => {
            let r = g64(0)? & g64(1)?;
            Ok(Val::Flags(pack_nzcv((r >> 63) != 0, r == 0, false, false)))
        }
        PureOp::Shl32 => Ok(Val::I32(g32(0)?.wrapping_shl(g32(1)? & 31))),
        PureOp::Shl64 => Ok(Val::I64(g64(0)?.wrapping_shl((g64(1)? & 63) as u32))),
        PureOp::Lsr32 => Ok(Val::I32(g32(0)?.wrapping_shr(g32(1)? & 31))),
        PureOp::Lsr64 => Ok(Val::I64(g64(0)?.wrapping_shr((g64(1)? & 63) as u32))),
        PureOp::Asr32 => Ok(Val::I32((g32(0)? as i32).wrapping_shr(g32(1)? & 31) as u32)),
        PureOp::Asr64 => Ok(Val::I64(
            (g64(0)? as i64).wrapping_shr((g64(1)? & 63) as u32) as u64,
        )),
        PureOp::Ror32 => Ok(Val::I32(g32(0)?.rotate_right(g32(1)? & 31))),
        PureOp::Ror64 => Ok(Val::I64(g64(0)?.rotate_right((g64(1)? & 63) as u32))),
        PureOp::Shl32Imm(n) => Ok(Val::I32(g32(0)?.wrapping_shl((n & 31) as u32))),
        PureOp::Shl64Imm(n) => Ok(Val::I64(g64(0)?.wrapping_shl((n & 63) as u32))),
        PureOp::Lsr32Imm(n) => Ok(Val::I32(g32(0)?.wrapping_shr((n & 31) as u32))),
        PureOp::Lsr64Imm(n) => Ok(Val::I64(g64(0)?.wrapping_shr((n & 63) as u32))),
        PureOp::Asr32Imm(n) => Ok(Val::I32((g32(0)? as i32).wrapping_shr((n & 31) as u32) as u32)),
        PureOp::Asr64Imm(n) => Ok(Val::I64((g64(0)? as i64).wrapping_shr((n & 63) as u32) as u64)),
        PureOp::Ubfm32(r, s) => Ok(Val::I32(eval_bitfield(32, 0, 0, g32(0)? as u64, r, s) as u32)),
        PureOp::Ubfm64(r, s) => Ok(Val::I64(eval_bitfield(64, 0, 0, g64(0)?, r, s))),
        PureOp::Sbfm32(r, s) => Ok(Val::I32(eval_bitfield(32, 1, 0, g32(0)? as u64, r, s) as u32)),
        PureOp::Sbfm64(r, s) => Ok(Val::I64(eval_bitfield(64, 1, 0, g64(0)?, r, s))),
        PureOp::Bfm32(r, s) => Ok(Val::I32(
            eval_bitfield(32, 2, g32(0)? as u64, g32(1)? as u64, r, s) as u32,
        )),
        PureOp::Bfm64(r, s) => Ok(Val::I64(eval_bitfield(64, 2, g64(0)?, g64(1)?, r, s))),
        PureOp::Extr32(lsb) => {
            let sh = (lsb % 32) as u32;
            let cat = ((g32(0)? as u64) << 32) | (g32(1)? as u64);
            Ok(Val::I32((cat >> sh) as u32))
        }
        PureOp::Extr64(lsb) => {
            let sh = (lsb % 64) as u32;
            let cat = ((g64(0)? as u128) << 64) | (g64(1)? as u128);
            Ok(Val::I64((cat >> sh) as u64))
        }
        PureOp::Rbit32 => Ok(Val::I32(g32(0)?.reverse_bits())),
        PureOp::Rbit64 => Ok(Val::I64(g64(0)?.reverse_bits())),
        PureOp::Rev32 => Ok(Val::I32(g32(0)?.swap_bytes())),
        PureOp::Rev64 => Ok(Val::I64(g64(0)?.swap_bytes())),
        PureOp::Rev16_32 => {
            let x = g32(0)?;
            Ok(Val::I32(((x & 0x00ff_00ff) << 8) | ((x >> 8) & 0x00ff_00ff)))
        }
        PureOp::Rev16_64 => {
            let x = g64(0)?;
            Ok(Val::I64(
                ((x & 0x00ff_00ff_00ff_00ff) << 8) | ((x >> 8) & 0x00ff_00ff_00ff_00ff),
            ))
        }
        PureOp::Rev32_64 => {
            let x = g64(0)?;
            let lo = (x as u32).swap_bytes() as u64;
            let hi = ((x >> 32) as u32).swap_bytes() as u64;
            Ok(Val::I64((hi << 32) | lo))
        }
        PureOp::Clz32 => Ok(Val::I32(g32(0)?.leading_zeros())),
        PureOp::Clz64 => Ok(Val::I64(g64(0)?.leading_zeros() as u64)),
        PureOp::Cls32 => Ok(Val::I32(eval_cls(g32(0)? as u64, 32) as u32)),
        PureOp::Cls64 => Ok(Val::I64(eval_cls(g64(0)?, 64))),
        PureOp::Zext32to64 => Ok(Val::I64(g32(0)? as u64)),
        PureOp::Sext32to64 => Ok(Val::I64(g32(0)? as i32 as i64 as u64)),
        PureOp::Trunc64to32 => Ok(Val::I32(g64(0)? as u32)),
        PureOp::Zext8to32 => Ok(Val::I32(g32(0)? & 0xff)),
        PureOp::Zext16to32 => Ok(Val::I32(g32(0)? & 0xffff)),
        PureOp::Sext8to32 => Ok(Val::I32((g32(0)? as u8 as i8 as i32) as u32)),
        PureOp::Sext16to32 => Ok(Val::I32((g32(0)? as u16 as i16 as i32) as u32)),
        PureOp::Zext8to64 => Ok(Val::I64(g64(0)? & 0xff)),
        PureOp::Zext16to64 => Ok(Val::I64(g64(0)? & 0xffff)),
        PureOp::Sext8to64 => Ok(Val::I64((g64(0)? as u8 as i8 as i64) as u64)),
        PureOp::Sext16to64 => Ok(Val::I64((g64(0)? as u16 as i16 as i64) as u64)),
        PureOp::Csel32(c) => Ok(Val::I32(if eval_cond_code(c, gfl(2)?) {
            g32(0)?
        } else {
            g32(1)?
        })),
        PureOp::Csel64(c) => Ok(Val::I64(if eval_cond_code(c, gfl(2)?) {
            g64(0)?
        } else {
            g64(1)?
        })),
        PureOp::Csinc32(c) => Ok(Val::I32(if eval_cond_code(c, gfl(2)?) {
            g32(0)?
        } else {
            g32(1)?.wrapping_add(1)
        })),
        PureOp::Csinc64(c) => Ok(Val::I64(if eval_cond_code(c, gfl(2)?) {
            g64(0)?
        } else {
            g64(1)?.wrapping_add(1)
        })),
        PureOp::Csinv32(c) => Ok(Val::I32(if eval_cond_code(c, gfl(2)?) {
            g32(0)?
        } else {
            !g32(1)?
        })),
        PureOp::Csinv64(c) => Ok(Val::I64(if eval_cond_code(c, gfl(2)?) {
            g64(0)?
        } else {
            !g64(1)?
        })),
        PureOp::Csneg32(c) => Ok(Val::I32(if eval_cond_code(c, gfl(2)?) {
            g32(0)?
        } else {
            g32(1)?.wrapping_neg()
        })),
        PureOp::Csneg64(c) => Ok(Val::I64(if eval_cond_code(c, gfl(2)?) {
            g64(0)?
        } else {
            g64(1)?.wrapping_neg()
        })),
        PureOp::Ccmp32(c, nzcv) => Ok(Val::Flags(if eval_cond_code(c, gfl(2)?) {
            eval_sub_flags_32(g32(0)?, g32(1)?)
        } else {
            nzcv & 0xf
        })),
        PureOp::Ccmp64(c, nzcv) => Ok(Val::Flags(if eval_cond_code(c, gfl(2)?) {
            eval_sub_flags_64(g64(0)?, g64(1)?)
        } else {
            nzcv & 0xf
        })),
        PureOp::Ccmn32(c, nzcv) => Ok(Val::Flags(if eval_cond_code(c, gfl(2)?) {
            eval_add_flags_32(g32(0)?, g32(1)?, 0)
        } else {
            nzcv & 0xf
        })),
        PureOp::Ccmn64(c, nzcv) => Ok(Val::Flags(if eval_cond_code(c, gfl(2)?) {
            eval_add_flags_64(g64(0)?, g64(1)?, 0)
        } else {
            nzcv & 0xf
        })),
        PureOp::Dup8b => {
            let b = (g64(0)? & 0xff) as u8;
            let mut acc = 0u64;
            for i in 0..8 {
                acc |= (b as u64) << (i * 8);
            }
            Ok(Val::V128(acc as u128))
        }
        PureOp::Cmeq8b => {
            let a = g128(0)? as u64;
            let b = g128(1)? as u64;
            let mut acc = 0u64;
            for i in 0..8 {
                let ba = ((a >> (i * 8)) & 0xff) as u8;
                let bb = ((b >> (i * 8)) & 0xff) as u8;
                if ba == bb {
                    acc |= 0xffu64 << (i * 8);
                }
            }
            Ok(Val::V128(acc as u128))
        }
        PureOp::CmltZero8b => {
            let a = g128(0)? as u64;
            let mut acc = 0u64;
            for i in 0..8 {
                let ba = ((a >> (i * 8)) & 0xff) as i8;
                if ba < 0 {
                    acc |= 0xffu64 << (i * 8);
                }
            }
            Ok(Val::V128(acc as u128))
        }
        PureOp::Umaxv8b => {
            let a = g128(0)? as u64;
            let mut mx = 0u8;
            for i in 0..8 {
                let ba = ((a >> (i * 8)) & 0xff) as u8;
                mx = mx.max(ba);
            }
            Ok(Val::V128(mx as u128))
        }
        PureOp::Fmov64FromD => Ok(Val::I64(g128(0)? as u64)),
        PureOp::Fmov32FromS => Ok(Val::I32(g128(0)? as u32)),
        PureOp::FmovDFrom64 => Ok(Val::V128(g64(0)? as u128)),
        PureOp::FmovSFrom32 => Ok(Val::V128(g32(0)? as u128)),
        PureOp::Fmov64FromHiD => Ok(Val::I64((g128(0)? >> 64) as u64)),
        PureOp::FmovHiDFrom64 => {
            let vd = g128(0)? & 0xffff_ffff_ffff_ffff;
            let hi = (g64(1)? as u128) << 64;
            Ok(Val::V128(vd | hi))
        }
        PureOp::SimdThreeSame { .. }
        | PureOp::SimdTwoRegMisc { .. }
        | PureOp::SimdImmShift { .. }
        | PureOp::SimdModImmRmw { .. }
        | PureOp::SimdInsDup { .. }
        | PureOp::SimdAcrossLanes { .. }
        | PureOp::SimdPermute { .. }
        | PureOp::SimdExt { .. }
        | PureOp::SimdTbl { .. }
        | PureOp::SimdThreeDiff { .. }
        | PureOp::SimdDupScalar { .. }
        | PureOp::SimdAddpScalar
        | PureOp::SimdShlScalar { .. }
        | PureOp::SimdPmull { .. }
        | PureOp::SimdReplicate { .. }
        | PureOp::SimdSetLane { .. }
        | PureOp::SimdGetLane { .. }
        | PureOp::SimdDeinterleave { .. }
        | PureOp::SimdInterleave { .. }
        | PureOp::SimdLd4rLane { .. }
        | PureOp::SimdPackSingle { .. }
        | PureOp::SimdSetLaneFromChunk { .. } => bail!("unsupported SIMD pure op in concrete interpreter"),
    }
}

fn apply_atomic_rmw(op: AtomicOp, old: u64, val: u64, bits: u32) -> u64 {
    let mask = if bits == 64 { u64::MAX } else { (1u64 << bits) - 1 };
    let o = old & mask;
    let v = val & mask;
    let sext = |x: u64| -> i64 {
        let sh = 64 - bits;
        ((x << sh) as i64) >> sh
    };
    let out = match op {
        AtomicOp::ADD => o.wrapping_add(v),
        AtomicOp::CLR => o & !v,
        AtomicOp::EOR => o ^ v,
        AtomicOp::SET => o | v,
        AtomicOp::SMAX => (sext(o).max(sext(v))) as u64,
        AtomicOp::SMIN => (sext(o).min(sext(v))) as u64,
        AtomicOp::UMAX => o.max(v),
        AtomicOp::UMIN => o.min(v),
        AtomicOp::SWP => v,
    };
    out & mask
}

fn eval_cond(cond: &Cond, env: &[Val]) -> Result<bool> {
    let lookup = |db: usize| -> Result<Val> {
        let idx = env
            .len()
            .checked_sub(1 + db)
            .ok_or_else(|| anyhow::anyhow!("cond De Bruijn index {} out of bounds", db))?;
        Ok(env[idx])
    };
    match *cond {
        Cond::Flags(c, db) => Ok(eval_cond_code(c, lookup(db)?.as_flags())),
        Cond::EqZero32(db) => Ok(lookup(db)?.as_u32() == 0),
        Cond::NeZero32(db) => Ok(lookup(db)?.as_u32() != 0),
        Cond::EqZero64(db) => Ok(lookup(db)?.as_u64() == 0),
        Cond::NeZero64(db) => Ok(lookup(db)?.as_u64() != 0),
        Cond::BitZero64(db, bit) => Ok(((lookup(db)?.as_u64() >> (bit % 64)) & 1) == 0),
        Cond::BitOne64(db, bit) => Ok(((lookup(db)?.as_u64() >> (bit % 64)) & 1) != 0),
    }
}

fn snapshot_struct_fields(meta: &LoopMeta, state: &[u64], mem: &FlatMem) -> BTreeMap<FieldKey, u64> {
    let mut out = BTreeMap::new();
    for (&base_idx, sh) in &meta.param_structs {
        let Some(&base_addr) = state.get(base_idx) else {
            continue;
        };
        for f in &sh.fields {
            if !matches!(f.size, 1 | 2 | 4 | 8) {
                continue;
            }
            let addr = base_addr.wrapping_add(f.offset as u64);
            if let Ok(val) = mem.read_le_u64(addr, f.size) {
                out.insert(
                    FieldKey {
                        base_param_idx: base_idx,
                        struct_name: sh.name.clone(),
                        field_name: f.name.clone(),
                        byte_offset: f.offset as u64,
                        byte_width: f.size,
                    },
                    val,
                );
            }
        }
    }
    out
}

/// Run the concrete `IrFn` interpreter over a coverage-guided input corpus and collect
/// loop-header state traces for every natural loop in `ir`.
fn mine_loop_traces(
    ir: &IrFn,
    metas: &[LoopMeta],
    cls: &ParamClassification,
    opts: &SynthOptions<'_>,
) -> Vec<Vec<LoopTrace>> {
    const LEN_CORPUS: &[u64] = &[0, 1, 2, 3, 4, 5, 7, 8, 12, 16, 6, 9, 10, 11, 13, 15];
    const SCALAR_CORPUS: &[u64] = &[
        1, 2, 3, 5, 7, 11, 13, 17, 23, 29, 37, 42, 73, 101, 255, 0x1337, 0, 4, 9, 19, 64, 127,
        512, 999,
    ];

    let max_runs = opts.max_runs.max(1);
    let max_steps = opts.max_steps_per_run.max(16);
    let num_loops = metas.len();
    let mut all_traces: Vec<Vec<LoopTrace>> = vec![Vec::new(); num_loops];

    if ir.blocks.is_empty() || ir.entry >= ir.blocks.len() || num_loops == 0 {
        return all_traces;
    }

    // Collect symbol IDs referenced via SymAddr so we can back them with readable regions.
    let mut sym_ids: BTreeSet<usize> = BTreeSet::new();
    for blk in &ir.blocks {
        for op in &blk.ops {
            if let Op::Pure(PureOp::SymAddr(s, _), _) = op {
                sym_ids.insert(*s);
            }
        }
    }

    // Map header block -> loop indices with that header.
    let mut header_to_loops: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for (li, m) in metas.iter().enumerate() {
        header_to_loops.entry(m.header).or_default().push(li);
    }

    let any_len_param = cls.is_len.iter().any(|&b| b);

    for run_idx in 0..max_runs {
        let mut mem = FlatMem::new();
        let seed_base = 0x517c_c1b7_2722_0a95u64.wrapping_mul((run_idx as u64) + 1);

        // Allocate stack regions for `ir.allocas` at `0x7fff_0000`.
        if !ir.allocas.is_empty() {
            let mut cursor = 0x7fff_0000u64;
            for (ai, &sz) in ir.allocas.iter().enumerate() {
                let alloc_sz = ((sz.max(16) + 15) & !15) as u64;
                mem.add_region(cursor, alloc_sz, seed_base ^ (0x1000 + ai as u64));
                mem.alloca_bases.push(cursor);
                cursor = cursor.wrapping_add(alloc_sz.max(64));
            }
        }

        // Allocate read-only regions for SymAddr symbols.
        for &sym in &sym_ids {
            let base = 0x2000_0000u64.wrapping_add((sym as u64).wrapping_mul(0x0001_0000));
            mem.add_region(base, 4096, seed_base ^ (0x2000 + sym as u64));
        }

        // Build concrete entry arguments.
        // Alternate pointer base-address ordering across even/odd runs so unrelated pointer
        // parameters do not exhibit artificial address ordering (`p0 < p1`).
        let num_ptr_regions: u64 = (0..ir.params.len())
            .filter(|&pi| {
                cls.is_ptr.get(pi).copied().unwrap_or(false)
                    && (any_len_param || cls.is_derefed_ptr.get(pi).copied().unwrap_or(true))
            })
            .count() as u64;
        let reverse_ptrs = (run_idx & 1) == 1 && num_ptr_regions > 1;
        let mut entry_vals = Vec::with_capacity(ir.params.len());
        let mut ptr_slot = 0u64;
        let mut first_ptr_base: Option<u64> = None;
        for (pi, &ty) in ir.params.iter().enumerate() {
            let v = if cls.is_ptr.get(pi).copied().unwrap_or(false) {
                // If there are no length params and this pointer is non-dereferenced,
                // pair it as an end pointer into the first buffer.
                if !any_len_param
                    && !cls.is_derefed_ptr.get(pi).copied().unwrap_or(true)
                    && first_ptr_base.is_some()
                {
                    let len = LEN_CORPUS[run_idx % LEN_CORPUS.len()];
                    first_ptr_base.unwrap().wrapping_add(len * 8)
                } else {
                    let effective_slot = if reverse_ptrs {
                        num_ptr_regions.saturating_sub(1).saturating_sub(ptr_slot)
                    } else {
                        ptr_slot
                    };
                    let base = 0x1000_0000u64.wrapping_add(effective_slot * 0x0001_0000);
                    ptr_slot += 1;
                    if first_ptr_base.is_none() {
                        first_ptr_base = Some(base);
                    }
                    mem.add_region(base, 4096, seed_base ^ (pi as u64 + 1));
                    base
                }
            } else if cls.is_len.get(pi).copied().unwrap_or(false) {
                LEN_CORPUS[(run_idx + pi * 3) % LEN_CORPUS.len()]
            } else {
                SCALAR_CORPUS[(run_idx + pi * 5) % SCALAR_CORPUS.len()]
            };
            entry_vals.push(Val::I64(v).coerce_to(ty));
        }

        // Execute concrete run.
        let mut active: Vec<Option<LoopTrace>> = vec![None; num_loops];
        let mut cur_bid = ir.entry;
        let mut cur_args = entry_vals;
        let mut prev_bid: Option<usize> = None;

        for step in 0..max_steps {
            if cur_bid >= ir.blocks.len() {
                break;
            }

            // Finalize any active loop we just exited.
            if let Some(pb) = prev_bid {
                for li in 0..num_loops {
                    if metas[li].body_set.contains(&pb) && !metas[li].body_set.contains(&cur_bid) {
                        if let Some(tr) = active[li].take() {
                            if !tr.states.is_empty() {
                                all_traces[li].push(tr);
                            }
                        }
                    }
                }
            }

            // Log header arrival for any loop whose header is `cur_bid`.
            if let Some(loop_idxs) = header_to_loops.get(&cur_bid) {
                let raw_state: Vec<u64> = cur_args.iter().map(|v| v.as_u64()).collect();
                for &li in loop_idxs {
                    let is_back_edge =
                        prev_bid.is_some_and(|pb| metas[li].body_set.contains(&pb));
                    let fields = snapshot_struct_fields(&metas[li], &raw_state, &mem);
                    if is_back_edge {
                        if let Some(tr) = active[li].as_mut() {
                            if let Some(last_g) = tr.guard_taken.last_mut() {
                                *last_g = true;
                            }
                            tr.states.push(raw_state.clone());
                            tr.fields.push(fields);
                            tr.guard_taken.push(false);
                        }
                    } else {
                        if let Some(old) = active[li].take() {
                            if !old.states.is_empty() {
                                all_traces[li].push(old);
                            }
                        }
                        active[li] = Some(LoopTrace {
                            states: vec![raw_state.clone()],
                            fields: vec![fields],
                            guard_taken: vec![false],
                        });
                    }
                }
            }

            let blk = &ir.blocks[cur_bid];
            let mut env: Vec<Val> = Vec::with_capacity(blk.params.len() + blk.ops.len());
            for (pi, &ty) in blk.params.iter().enumerate() {
                let val = cur_args.get(pi).copied().unwrap_or(Val::I64(0)).coerce_to(ty);
                env.push(val);
            }

            let mut aborted = false;
            for (oi, op) in blk.ops.iter().enumerate() {
                let lookup_val = |env: &[Val], db: usize| -> Result<Val> {
                    let idx = env
                        .len()
                        .checked_sub(1 + db)
                        .ok_or_else(|| anyhow::anyhow!("De Bruijn index {} OOB", db))?;
                    Ok(env[idx])
                };
                match op {
                    Op::Pure(p, args) => match eval_pure_op(p, args, &env, &mem) {
                        Ok(v) => env.push(v),
                        Err(_) => {
                            aborted = true;
                            break;
                        }
                    },
                    Op::Undef64 => {
                        let u = splitmix64(seed_base ^ ((step as u64) << 16) ^ (oi as u64));
                        env.push(Val::I64(u));
                    }
                    Op::Load {
                        width,
                        signed,
                        out64,
                        addr,
                    } => {
                        let Ok(a) = lookup_val(&env, *addr).map(Val::as_u64) else {
                            aborted = true;
                            break;
                        };
                        let nb = mem_width_bytes(*width);
                        let Ok(raw) = mem.read_le_u64(a, nb) else {
                            aborted = true;
                            break;
                        };
                        let val = if *signed {
                            let bits = (nb * 8) as u32;
                            let sh = 64 - bits;
                            let ext = (((raw << sh) as i64) >> sh) as u64;
                            if *out64 {
                                Val::I64(ext)
                            } else {
                                Val::I32(ext as u32)
                            }
                        } else if *out64 {
                            Val::I64(raw)
                        } else {
                            Val::I32(raw as u32)
                        };
                        env.push(val);
                    }
                    Op::LoadD { addr } => {
                        let Ok(a) = lookup_val(&env, *addr).map(Val::as_u64) else {
                            aborted = true;
                            break;
                        };
                        let Ok(raw) = mem.read_le_u64(a, 8) else {
                            aborted = true;
                            break;
                        };
                        env.push(Val::V128(raw as u128));
                    }
                    Op::LoadQ { addr } => {
                        let Ok(a) = lookup_val(&env, *addr).map(Val::as_u64) else {
                            aborted = true;
                            break;
                        };
                        let Ok(raw) = mem.read_le_u128(a) else {
                            aborted = true;
                            break;
                        };
                        env.push(Val::V128(raw));
                    }
                    Op::LoadPair64 { addr } => {
                        let Ok(a) = lookup_val(&env, *addr).map(Val::as_u64) else {
                            aborted = true;
                            break;
                        };
                        let (Ok(v1), Ok(v2)) = (mem.read_le_u64(a, 8), mem.read_le_u64(a.wrapping_add(8), 8)) else {
                            aborted = true;
                            break;
                        };
                        env.push(Val::I64(v1));
                        env.push(Val::I64(v2));
                    }
                    Op::LoadPairQ { addr } => {
                        let Ok(a) = lookup_val(&env, *addr).map(Val::as_u64) else {
                            aborted = true;
                            break;
                        };
                        let (Ok(v1), Ok(v2)) = (mem.read_le_u128(a), mem.read_le_u128(a.wrapping_add(16))) else {
                            aborted = true;
                            break;
                        };
                        env.push(Val::V128(v1));
                        env.push(Val::V128(v2));
                    }
                    Op::LoadVecN { q, n, addr } => {
                        let Ok(a) = lookup_val(&env, *addr).map(Val::as_u64) else {
                            aborted = true;
                            break;
                        };
                        let step = if *q { 16u64 } else { 8u64 };
                        for k in 0..*n {
                            let ea = a.wrapping_add((k as u64).wrapping_mul(step));
                            let v = if *q {
                                mem.read_le_u128(ea)
                            } else {
                                mem.read_le_u64(ea, 8).map(|x| x as u128)
                            };
                            let Ok(val) = v else {
                                aborted = true;
                                break;
                            };
                            env.push(Val::V128(val));
                        }
                        if aborted {
                            break;
                        }
                    }
                    Op::Store { width, addr, val } => {
                        let (Ok(a), Ok(v)) = (
                            lookup_val(&env, *addr).map(Val::as_u64),
                            lookup_val(&env, *val).map(Val::as_u64),
                        ) else {
                            aborted = true;
                            break;
                        };
                        if mem.write_le_u64(a, mem_width_bytes(*width), v).is_err() {
                            aborted = true;
                            break;
                        }
                    }
                    Op::StoreD { addr, val } => {
                        let (Ok(a), Ok(v)) = (
                            lookup_val(&env, *addr).map(Val::as_u64),
                            lookup_val(&env, *val).map(Val::as_u64),
                        ) else {
                            aborted = true;
                            break;
                        };
                        if mem.write_le_u64(a, 8, v).is_err() {
                            aborted = true;
                            break;
                        }
                    }
                    Op::StoreQ { addr, val } => {
                        let (Ok(a), Ok(v)) = (
                            lookup_val(&env, *addr).map(Val::as_u64),
                            lookup_val(&env, *val).map(Val::as_u128),
                        ) else {
                            aborted = true;
                            break;
                        };
                        if mem.write_le_u128(a, v).is_err() {
                            aborted = true;
                            break;
                        }
                    }
                    Op::StorePair64 { addr, val1, val2 } => {
                        let (Ok(a), Ok(v1), Ok(v2)) = (
                            lookup_val(&env, *addr).map(Val::as_u64),
                            lookup_val(&env, *val1).map(Val::as_u64),
                            lookup_val(&env, *val2).map(Val::as_u64),
                        ) else {
                            aborted = true;
                            break;
                        };
                        if mem.write_le_u64(a, 8, v1).is_err()
                            || mem.write_le_u64(a.wrapping_add(8), 8, v2).is_err()
                        {
                            aborted = true;
                            break;
                        }
                    }
                    Op::StorePairQ { addr, val1, val2 } => {
                        let (Ok(a), Ok(v1), Ok(v2)) = (
                            lookup_val(&env, *addr).map(Val::as_u64),
                            lookup_val(&env, *val1).map(Val::as_u128),
                            lookup_val(&env, *val2).map(Val::as_u128),
                        ) else {
                            aborted = true;
                            break;
                        };
                        if mem.write_le_u128(a, v1).is_err()
                            || mem.write_le_u128(a.wrapping_add(16), v2).is_err()
                        {
                            aborted = true;
                            break;
                        }
                    }
                    Op::StoreVecN { q, addr, vals } => {
                        let Ok(a) = lookup_val(&env, *addr).map(Val::as_u64) else {
                            aborted = true;
                            break;
                        };
                        let step = if *q { 16u64 } else { 8u64 };
                        for (k, &vdb) in vals.iter().enumerate() {
                            let Ok(v) = lookup_val(&env, vdb).map(Val::as_u128) else {
                                aborted = true;
                                break;
                            };
                            let ea = a.wrapping_add((k as u64).wrapping_mul(step));
                            let res = if *q {
                                mem.write_le_u128(ea, v)
                            } else {
                                mem.write_le_u64(ea, 8, v as u64)
                            };
                            if res.is_err() {
                                aborted = true;
                                break;
                            }
                        }
                        if aborted {
                            break;
                        }
                    }
                    Op::LoadAtomic { width, out64, addr } => {
                        let Ok(a) = lookup_val(&env, *addr).map(Val::as_u64) else {
                            aborted = true;
                            break;
                        };
                        let Ok(raw) = mem.read_le_u64(a, mem_width_bytes(*width)) else {
                            aborted = true;
                            break;
                        };
                        env.push(if *out64 {
                            Val::I64(raw)
                        } else {
                            Val::I32(raw as u32)
                        });
                    }
                    Op::StoreAtomic { width, addr, val } => {
                        let (Ok(a), Ok(v)) = (
                            lookup_val(&env, *addr).map(Val::as_u64),
                            lookup_val(&env, *val).map(Val::as_u64),
                        ) else {
                            aborted = true;
                            break;
                        };
                        if mem.write_le_u64(a, mem_width_bytes(*width), v).is_err() {
                            aborted = true;
                            break;
                        }
                    }
                    Op::AtomicRmw {
                        op: aop,
                        width,
                        out64,
                        addr,
                        val,
                    } => {
                        let (Ok(a), Ok(v)) = (
                            lookup_val(&env, *addr).map(Val::as_u64),
                            lookup_val(&env, *val).map(Val::as_u64),
                        ) else {
                            aborted = true;
                            break;
                        };
                        let nb = mem_width_bytes(*width);
                        let Ok(old) = mem.read_le_u64(a, nb) else {
                            aborted = true;
                            break;
                        };
                        let next = apply_atomic_rmw(*aop, old, v, (nb * 8) as u32);
                        if mem.write_le_u64(a, nb, next).is_err() {
                            aborted = true;
                            break;
                        }
                        env.push(if *out64 {
                            Val::I64(old)
                        } else {
                            Val::I32(old as u32)
                        });
                    }
                    Op::Cas {
                        width,
                        out64,
                        addr,
                        cmp,
                        new_val,
                    } => {
                        let (Ok(a), Ok(c), Ok(nv)) = (
                            lookup_val(&env, *addr).map(Val::as_u64),
                            lookup_val(&env, *cmp).map(Val::as_u64),
                            lookup_val(&env, *new_val).map(Val::as_u64),
                        ) else {
                            aborted = true;
                            break;
                        };
                        let nb = mem_width_bytes(*width);
                        let Ok(old) = mem.read_le_u64(a, nb) else {
                            aborted = true;
                            break;
                        };
                        let mask = if nb == 8 { u64::MAX } else { (1u64 << (nb * 8)) - 1 };
                        if (old & mask) == (c & mask) {
                            if mem.write_le_u64(a, nb, nv).is_err() {
                                aborted = true;
                                break;
                            }
                        }
                        env.push(if *out64 {
                            Val::I64(old)
                        } else {
                            Val::I32(old as u32)
                        });
                    }
                    Op::Stxr { width, addr, val } => {
                        let (Ok(a), Ok(v)) = (
                            lookup_val(&env, *addr).map(Val::as_u64),
                            lookup_val(&env, *val).map(Val::as_u64),
                        ) else {
                            aborted = true;
                            break;
                        };
                        if mem.write_le_u64(a, mem_width_bytes(*width), v).is_err() {
                            aborted = true;
                            break;
                        }
                        env.push(Val::I32(0));
                    }
                    Op::Call { .. } | Op::CallIndirect { .. } => {
                        aborted = true;
                        break;
                    }
                }
            }

            if aborted {
                break;
            }

            let gather_args = |target: usize, dbs: &[usize]| -> Result<Vec<Val>> {
                let tparams = &ir.blocks[target].params;
                let mut next_args = Vec::with_capacity(dbs.len());
                for (i, &db) in dbs.iter().enumerate() {
                    let idx = env
                        .len()
                        .checked_sub(1 + db)
                        .ok_or_else(|| anyhow::anyhow!("jump arg {} OOB", db))?;
                    let tty = tparams.get(i).copied().unwrap_or(ParamTy::I64);
                    next_args.push(env[idx].coerce_to(tty));
                }
                Ok(next_args)
            };

            prev_bid = Some(cur_bid);
            match &blk.term {
                Term::Jump { target, args } => {
                    if *target >= ir.blocks.len() {
                        break;
                    }
                    let Ok(na) = gather_args(*target, args) else {
                        break;
                    };
                    cur_bid = *target;
                    cur_args = na;
                }
                Term::CondBr {
                    cond,
                    t_bid,
                    t_args,
                    f_bid,
                    f_args,
                } => {
                    let Ok(taken) = eval_cond(cond, &env) else {
                        break;
                    };
                    let (tgt, targs) = if taken {
                        (*t_bid, t_args.as_slice())
                    } else {
                        (*f_bid, f_args.as_slice())
                    };
                    if tgt >= ir.blocks.len() {
                        break;
                    }
                    let Ok(na) = gather_args(tgt, targs) else {
                        break;
                    };
                    cur_bid = tgt;
                    cur_args = na;
                }
                Term::Switch { scrut, cases } => {
                    let Some(idx) = env.len().checked_sub(1 + *scrut) else {
                        break;
                    };
                    let sv = env[idx].as_u64();
                    let Some(&(_, tgt, ref cargs)) = cases.iter().find(|(v, _, _)| *v == sv) else {
                        break;
                    };
                    if tgt >= ir.blocks.len() {
                        break;
                    }
                    let Ok(na) = gather_args(tgt, cargs) else {
                        break;
                    };
                    cur_bid = tgt;
                    cur_args = na;
                }
                Term::Ret(_)
                | Term::TailCall { .. }
                | Term::CallNoRet { .. }
                | Term::TailCallIndirect { .. }
                | Term::Unreachable => {
                    break;
                }
            }
        }

        // Flush any still-active traces at end of run.
        for li in 0..num_loops {
            if let Some(tr) = active[li].take() {
                if !tr.states.is_empty() {
                    all_traces[li].push(tr);
                }
            }
        }
    }

    all_traces
}

// ---------------------------------------------------------------------------
// Daikon-Style Candidate Invariant & Termination Measure Mining
// ---------------------------------------------------------------------------

/// Internal candidate bundle carrying both the public `SynthesizedInvariant` and its
/// symbolic `(current, next)` SMT-LIB2 predicates for Houdini.
#[derive(Debug, Clone)]
struct CandidateEntry {
    inv: SynthesizedInvariant,
    smt_cur: String,
    smt_next: String,
}

/// Auxiliary internal Houdini predicate (e.g., `s_i != 0` on bottom-tested loops) that
/// strengthens the inductive conjunction without polluting the public invariant list.
#[derive(Debug, Clone)]
struct AuxPredicate {
    smt_cur: String,
    smt_next: String,
}

/// Candidate termination measure paired with its `(current, next)` SMT expressions.
#[derive(Debug, Clone)]
struct MeasureCandidate {
    lean_expr: String,
    smt_cur: String,
    smt_next: String,
}

fn is_int_param(ty: ParamTy) -> bool {
    matches!(ty, ParamTy::I32 | ParamTy::I64)
}

fn smt_bv_hex(val: u64, bits: u32) -> String {
    match bits {
        32 => format!("#x{:08x}", val as u32),
        64 => format!("#x{:016x}", val),
        _ => format!("(_ bv{} {})", val, bits),
    }
}

fn smt_param_u64(prefix: &str, idx: usize, ty: ParamTy) -> String {
    let name = format!("{}_{}", prefix, idx);
    match ty {
        ParamTy::I64 => name,
        ParamTy::I32 => format!("((_ zero_extend 32) {})", name),
        ParamTy::V128 => format!("((_ extract 63 0) {})", name),
        ParamTy::Flags => format!("((_ zero_extend 60) {})", name),
    }
}

fn lean_var_u64(var: &str, ty: ParamTy) -> String {
    match ty {
        ParamTy::I64 => var.to_string(),
        ParamTy::I32 => format!("({}.zeroExtend 64)", var),
        _ => var.to_string(),
    }
}

fn smt_field_read(mem_name: &str, base_expr: &str, byte_offset: u64, byte_width: usize) -> String {
    let addr = if byte_offset == 0 {
        base_expr.to_string()
    } else {
        format!("(bvadd {} {})", base_expr, smt_bv_hex(byte_offset, 64))
    };
    let helper = match byte_width {
        1 => "mem_ld8",
        2 => "mem_ld16",
        4 => "mem_ld32",
        _ => "mem_ld64",
    };
    format!("({} {} {})", helper, mem_name, addr)
}

fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

fn mine_candidates(
    meta: &LoopMeta,
    traces: &[LoopTrace],
) -> (Vec<CandidateEntry>, Vec<AuxPredicate>, Vec<MeasureCandidate>) {
    let mut cands = Vec::new();
    let mut aux = Vec::new();
    let mut measures = Vec::new();

    let p_count = meta.param_tys.len();
    let total_back_edges: usize = traces
        .iter()
        .map(|t| t.states.len().saturating_sub(1))
        .sum();
    if traces.is_empty() || total_back_edges == 0 || p_count == 0 {
        return (cands, aux, measures);
    }

    let int_params: Vec<usize> = (0..p_count)
        .filter(|&i| is_int_param(meta.param_tys[i]))
        .collect();

    // Per-parameter summary across all traces.
    let mut unchanged = vec![true; p_count];
    let mut always_nonzero = vec![true; p_count];
    let mut mono_non_dec = vec![true; p_count];
    let mut mono_non_inc = vec![true; p_count];
    let mut strict_dec_step = vec![true; p_count];
    let mut strict_inc_step = vec![true; p_count];
    let mut delta_gcd = vec![0u64; p_count];

    for tr in traces {
        let s0 = &tr.states[0];
        for s in &tr.states {
            for &i in &int_params {
                if s[i] != s0[i] {
                    unchanged[i] = false;
                }
                if s[i] == 0 {
                    always_nonzero[i] = false;
                }
                if s[i] < s0[i] {
                    mono_non_dec[i] = false;
                }
                if s[i] > s0[i] {
                    mono_non_inc[i] = false;
                }
            }
        }
        for w in tr.states.windows(2) {
            let (cur, nxt) = (&w[0], &w[1]);
            for &i in &int_params {
                if nxt[i] < cur[i] {
                    mono_non_dec[i] = false;
                }
                if nxt[i] > cur[i] {
                    mono_non_inc[i] = false;
                }
                if !(nxt[i] < cur[i]) {
                    strict_dec_step[i] = false;
                }
                if !(nxt[i] > cur[i]) {
                    strict_inc_step[i] = false;
                }
                let diff = nxt[i].abs_diff(cur[i]);
                if diff > 0 {
                    delta_gcd[i] = gcd_u64(delta_gcd[i], diff);
                }
            }
        }
    }

    // Auxiliary NonZero predicates for decreasing non-pointer counters (crucial for
    // bottom-tested loops where `rem' = rem - 1; b.ne loop` guarantees `rem != 0`).
    for &i in &int_params {
        if !unchanged[i] && always_nonzero[i] && mono_non_inc[i] && !meta.param_is_ptr[i] {
            let ty = meta.param_tys[i];
            let s_cur = smt_param_u64("s", i, ty);
            let s_nxt = smt_param_u64("s1", i, ty);
            aux.push(AuxPredicate {
                smt_cur: format!("(distinct {} #x0000000000000000)", s_cur),
                smt_next: format!("(distinct {} #x0000000000000000)", s_nxt),
            });
        }
    }

    // 1. UnchangedVar
    for &i in &int_params {
        if unchanged[i] {
            let v = &meta.state_var_names[i];
            let init_lean = format!("{}_0", v);
            let ty = meta.param_tys[i];
            let s_cur = smt_param_u64("s", i, ty);
            let s_nxt = smt_param_u64("s1", i, ty);
            let s_0 = smt_param_u64("s0", i, ty);
            let smt_cur = format!("(= {} {})", s_cur, s_0);
            let smt_next = format!("(= {} {})", s_nxt, s_0);
            cands.push(CandidateEntry {
                inv: SynthesizedInvariant {
                    kind: CandidateKind::UnchangedVar {
                        param_idx: i,
                        init_expr_lean: init_lean.clone(),
                    },
                    lean_prop: format!("{} = {}", v, init_lean),
                    smt_expr: smt_cur.clone(),
                    provenance: InvariantProvenance::TraceOnly,
                    requires_no_wrap: false,
                },
                smt_cur,
                smt_next,
            });
        }
    }

    // 2. UnchangedStructField (DWARF struct fields on loop-head pointer params)
    let mut candidate_fields: BTreeSet<FieldKey> = BTreeSet::new();
    for tr in traces {
        if let Some(f0) = tr.fields.first() {
            for k in f0.keys() {
                candidate_fields.insert(k.clone());
            }
        }
    }
    for fk in candidate_fields {
        let mut observed_any = false;
        let mut preserved = true;
        for tr in traces {
            let Some(&v0) = tr.fields.first().and_then(|m| m.get(&fk)) else {
                continue;
            };
            observed_any = true;
            for fm in &tr.fields {
                match fm.get(&fk) {
                    Some(&vt) if vt == v0 => {}
                    _ => {
                        preserved = false;
                        break;
                    }
                }
            }
            if !preserved {
                break;
            }
        }
        if observed_any && preserved {
            let base_v = &meta.state_var_names[fk.base_param_idx];
            let base_ty = meta.param_tys[fk.base_param_idx];
            let b_cur = smt_param_u64("s", fk.base_param_idx, base_ty);
            let b_nxt = smt_param_u64("s1", fk.base_param_idx, base_ty);
            let b_0 = smt_param_u64("s0", fk.base_param_idx, base_ty);
            let rd_0 = smt_field_read("mem_0", &b_0, fk.byte_offset, fk.byte_width);
            let smt_cur = format!(
                "(= {} {})",
                smt_field_read("mem_cur", &b_cur, fk.byte_offset, fk.byte_width),
                rd_0
            );
            let smt_next = format!(
                "(= {} {})",
                smt_field_read("mem_next", &b_nxt, fk.byte_offset, fk.byte_width),
                rd_0
            );
            let lean_prop = format!(
                "VDec.High.readFieldRW {}.{}Lens ro rw {} = VDec.High.readFieldRW {}.{}Lens ro rw_0 {}_0",
                fk.struct_name, fk.field_name, base_v, fk.struct_name, fk.field_name, base_v
            );
            cands.push(CandidateEntry {
                inv: SynthesizedInvariant {
                    kind: CandidateKind::UnchangedStructField {
                        base_param_idx: fk.base_param_idx,
                        struct_name: fk.struct_name,
                        field_name: fk.field_name,
                        byte_offset: fk.byte_offset,
                        byte_width: fk.byte_width,
                    },
                    lean_prop,
                    smt_expr: smt_cur.clone(),
                    provenance: InvariantProvenance::TraceOnly,
                    requires_no_wrap: false,
                },
                smt_cur,
                smt_next,
            });
        }
    }

    // 3. StrideAligned (largest power-of-2 stride in {2, 4, 8, 16, 32, 64} dividing all deltas)
    const POW2_STRIDES: &[u64] = &[64, 32, 16, 8, 4, 2];
    let mut best_stride = vec![1u64; p_count];
    for &i in &int_params {
        if unchanged[i] || delta_gcd[i] < 2 {
            continue;
        }
        if let Some(&stride) = POW2_STRIDES.iter().find(|&&s| delta_gcd[i] % s == 0) {
            best_stride[i] = stride;
            let v = &meta.state_var_names[i];
            let ty = meta.param_tys[i];
            let lv = lean_var_u64(v, ty);
            let lv0 = lean_var_u64(&format!("{}_0", v), ty);
            let s_cur = smt_param_u64("s", i, ty);
            let s_nxt = smt_param_u64("s1", i, ty);
            let s_0 = smt_param_u64("s0", i, ty);
            let mask_hex = smt_bv_hex(stride - 1, 64);
            let smt_cur = format!(
                "(= (bvand (bvsub {} {}) {}) #x0000000000000000)",
                s_cur, s_0, mask_hex
            );
            let smt_next = format!(
                "(= (bvand (bvsub {} {}) {}) #x0000000000000000)",
                s_nxt, s_0, mask_hex
            );
            cands.push(CandidateEntry {
                inv: SynthesizedInvariant {
                    kind: CandidateKind::StrideAligned {
                        param_idx: i,
                        stride,
                    },
                    lean_prop: format!("({} - {}) % {}#64 = 0#64", lv, lv0, stride),
                    smt_expr: smt_cur.clone(),
                    provenance: InvariantProvenance::TraceOnly,
                    requires_no_wrap: false,
                },
                smt_cur,
                smt_next,
            });
        }
    }

    // 4. MonotonicNonDec & MonotonicNonInc
    for &i in &int_params {
        if unchanged[i] {
            continue;
        }
        let v = &meta.state_var_names[i];
        let ty = meta.param_tys[i];
        let lv = lean_var_u64(v, ty);
        let lv0 = lean_var_u64(&format!("{}_0", v), ty);
        let s_cur = smt_param_u64("s", i, ty);
        let s_nxt = smt_param_u64("s1", i, ty);
        let s_0 = smt_param_u64("s0", i, ty);

        if mono_non_dec[i] {
            let smt_cur = format!("(bvule {} {})", s_0, s_cur);
            let smt_next = format!("(bvule {} {})", s_0, s_nxt);
            cands.push(CandidateEntry {
                inv: SynthesizedInvariant {
                    kind: CandidateKind::MonotonicNonDec { param_idx: i },
                    lean_prop: format!("{} ≤ {}", lv0, lv),
                    smt_expr: smt_cur.clone(),
                    provenance: InvariantProvenance::TraceOnly,
                    requires_no_wrap: true,
                },
                smt_cur,
                smt_next,
            });
        }
        if mono_non_inc[i] {
            let smt_cur = format!("(bvule {} {})", s_cur, s_0);
            let smt_next = format!("(bvule {} {})", s_nxt, s_0);
            cands.push(CandidateEntry {
                inv: SynthesizedInvariant {
                    kind: CandidateKind::MonotonicNonInc { param_idx: i },
                    lean_prop: format!("{} ≤ {}", lv, lv0),
                    smt_expr: smt_cur.clone(),
                    provenance: InvariantProvenance::TraceOnly,
                    requires_no_wrap: false,
                },
                smt_cur,
                smt_next,
            });
        }
    }

    // 5. UpperBound (v_i < v_j or v_i ≤ v_j) + auxiliary Neq & DiffStrideAligned
    for &i in &int_params {
        if unchanged[i] {
            continue;
        }
        for &j in &int_params {
            if i == j {
                continue;
            }
            // Skip cross pointer/scalar bounds to avoid coincidental address-space inequalities.
            if meta.param_is_ptr[i] != meta.param_is_ptr[j] {
                continue;
            }
            let mut all_lt = true;
            let mut all_le = true;
            let mut all_ne = true;
            let mut diff_gcd = 0u64;
            for tr in traces {
                for s in &tr.states {
                    if !(s[i] < s[j]) {
                        all_lt = false;
                    }
                    if !(s[i] <= s[j]) {
                        all_le = false;
                    }
                    if s[i] == s[j] {
                        all_ne = false;
                    }
                    if s[j] >= s[i] {
                        diff_gcd = gcd_u64(diff_gcd, s[j] - s[i]);
                    }
                }
            }
            let ty_i = meta.param_tys[i];
            let ty_j = meta.param_tys[j];
            let si_cur = smt_param_u64("s", i, ty_i);
            let si_nxt = smt_param_u64("s1", i, ty_i);
            let sj_cur = smt_param_u64("s", j, ty_j);
            let sj_nxt = smt_param_u64("s1", j, ty_j);

            if all_ne && unchanged[j] {
                aux.push(AuxPredicate {
                    smt_cur: format!("(distinct {} {})", si_cur, sj_cur),
                    smt_next: format!("(distinct {} {})", si_nxt, sj_nxt),
                });
            }
            if all_le && unchanged[j] && best_stride[i] >= 2 && diff_gcd % best_stride[i] == 0 {
                let mask_hex = smt_bv_hex(best_stride[i] - 1, 64);
                aux.push(AuxPredicate {
                    smt_cur: format!(
                        "(= (bvand (bvsub {} {}) {}) #x0000000000000000)",
                        sj_cur, si_cur, mask_hex
                    ),
                    smt_next: format!(
                        "(= (bvand (bvsub {} {}) {}) #x0000000000000000)",
                        sj_nxt, si_nxt, mask_hex
                    ),
                });
            }

            if all_lt || all_le {
                let strict = all_lt;
                let vi = lean_var_u64(&meta.state_var_names[i], ty_i);
                let vj = lean_var_u64(&meta.state_var_names[j], ty_j);
                let (op_lean, op_smt) = if strict { ("<", "bvult") } else { ("≤", "bvule") };
                let smt_cur = format!("({} {} {})", op_smt, si_cur, sj_cur);
                let smt_next = format!("({} {} {})", op_smt, si_nxt, sj_nxt);
                cands.push(CandidateEntry {
                    inv: SynthesizedInvariant {
                        kind: CandidateKind::UpperBound {
                            param_idx: i,
                            bound_param_idx: j,
                            strict,
                        },
                        lean_prop: format!("{} {} {}", vi, op_lean, vj),
                        smt_expr: smt_cur.clone(),
                        provenance: InvariantProvenance::TraceOnly,
                        requires_no_wrap: true,
                    },
                    smt_cur,
                    smt_next,
                });
            }
        }
    }

    // 6. SumConservation: a + b = a_0 + b_0 (for two changing variables)
    for (ai, &i) in int_params.iter().enumerate() {
        if unchanged[i] {
            continue;
        }
        for &j in &int_params[ai + 1..] {
            if unchanged[j] {
                continue;
            }
            let holds = traces.iter().all(|tr| {
                let sum0 = tr.states[0][i].wrapping_add(tr.states[0][j]);
                tr.states
                    .iter()
                    .all(|s| s[i].wrapping_add(s[j]) == sum0)
            });
            if holds {
                let ty_i = meta.param_tys[i];
                let ty_j = meta.param_tys[j];
                let vi = lean_var_u64(&meta.state_var_names[i], ty_i);
                let vj = lean_var_u64(&meta.state_var_names[j], ty_j);
                let vi0 = lean_var_u64(&format!("{}_0", meta.state_var_names[i]), ty_i);
                let vj0 = lean_var_u64(&format!("{}_0", meta.state_var_names[j]), ty_j);
                let si_cur = smt_param_u64("s", i, ty_i);
                let sj_cur = smt_param_u64("s", j, ty_j);
                let si_nxt = smt_param_u64("s1", i, ty_i);
                let sj_nxt = smt_param_u64("s1", j, ty_j);
                let si_0 = smt_param_u64("s0", i, ty_i);
                let sj_0 = smt_param_u64("s0", j, ty_j);
                let smt_cur = format!("(= (bvadd {} {}) (bvadd {} {}))", si_cur, sj_cur, si_0, sj_0);
                let smt_next = format!("(= (bvadd {} {}) (bvadd {} {}))", si_nxt, sj_nxt, si_0, sj_0);
                cands.push(CandidateEntry {
                    inv: SynthesizedInvariant {
                        kind: CandidateKind::SumConservation {
                            lhs_idx: i,
                            rhs_idx: j,
                        },
                        lean_prop: format!("{} + {} = {} + {}", vi, vj, vi0, vj0),
                        smt_expr: smt_cur.clone(),
                        provenance: InvariantProvenance::TraceOnly,
                        requires_no_wrap: false,
                    },
                    smt_cur,
                    smt_next,
                });
            }
        }
    }

    // 7. AffineStep: ptr - ptr_0 = stride * (idx - idx_0) or ptr + stride * rem = ptr_0 + stride * rem_0
    const AFFINE_STRIDES: &[u64] = &[1, 2, 4, 8, 16, 32, 64];
    for &p in &int_params {
        if unchanged[p] {
            continue;
        }
        for &c in &int_params {
            if p == c || unchanged[c] {
                continue;
            }
            for &stride in AFFINE_STRIDES {
                // Avoid duplicating SumConservation when stride == 1 and increasing == false.
                // Also break symmetry for stride == 1, increasing == true by requiring p < c.
                if stride > 1 || p < c {
                    let holds_inc = traces.iter().all(|tr| {
                        let p0 = tr.states[0][p];
                        let c0 = tr.states[0][c];
                        tr.states.iter().all(|s| {
                            s[p].wrapping_sub(p0) == stride.wrapping_mul(s[c].wrapping_sub(c0))
                        })
                    });
                    if holds_inc {
                        let ty_p = meta.param_tys[p];
                        let ty_c = meta.param_tys[c];
                        let vp = lean_var_u64(&meta.state_var_names[p], ty_p);
                        let vc = lean_var_u64(&meta.state_var_names[c], ty_c);
                        let vp0 = lean_var_u64(&format!("{}_0", meta.state_var_names[p]), ty_p);
                        let vc0 = lean_var_u64(&format!("{}_0", meta.state_var_names[c]), ty_c);
                        let sp_cur = smt_param_u64("s", p, ty_p);
                        let sc_cur = smt_param_u64("s", c, ty_c);
                        let sp_nxt = smt_param_u64("s1", p, ty_p);
                        let sc_nxt = smt_param_u64("s1", c, ty_c);
                        let sp_0 = smt_param_u64("s0", p, ty_p);
                        let sc_0 = smt_param_u64("s0", c, ty_c);
                        let (lean_prop, smt_cur, smt_next) = if stride == 1 {
                            (
                                format!("{} - {} = {} - {}", vp, vp0, vc, vc0),
                                format!("(= (bvsub {} {}) (bvsub {} {}))", sp_cur, sp_0, sc_cur, sc_0),
                                format!("(= (bvsub {} {}) (bvsub {} {}))", sp_nxt, sp_0, sc_nxt, sc_0),
                            )
                        } else {
                            let sh = smt_bv_hex(stride, 64);
                            (
                                format!("{} - {} = {}#64 * ({} - {})", vp, vp0, stride, vc, vc0),
                                format!(
                                    "(= (bvsub {} {}) (bvmul {} (bvsub {} {})))",
                                    sp_cur, sp_0, sh, sc_cur, sc_0
                                ),
                                format!(
                                    "(= (bvsub {} {}) (bvmul {} (bvsub {} {})))",
                                    sp_nxt, sp_0, sh, sc_nxt, sc_0
                                ),
                            )
                        };
                        cands.push(CandidateEntry {
                            inv: SynthesizedInvariant {
                                kind: CandidateKind::AffineStep {
                                    ptr_idx: p,
                                    counter_idx: c,
                                    stride,
                                    increasing: true,
                                },
                                lean_prop,
                                smt_expr: smt_cur.clone(),
                                provenance: InvariantProvenance::TraceOnly,
                                requires_no_wrap: false,
                            },
                            smt_cur,
                            smt_next,
                        });
                    }
                }
                if stride > 1 {
                    let holds_dec = traces.iter().all(|tr| {
                        let lhs0 = tr.states[0][p]
                            .wrapping_add(stride.wrapping_mul(tr.states[0][c]));
                        tr.states.iter().all(|s| {
                            s[p].wrapping_add(stride.wrapping_mul(s[c])) == lhs0
                        })
                    });
                    if holds_dec {
                        let ty_p = meta.param_tys[p];
                        let ty_c = meta.param_tys[c];
                        let vp = lean_var_u64(&meta.state_var_names[p], ty_p);
                        let vc = lean_var_u64(&meta.state_var_names[c], ty_c);
                        let vp0 = lean_var_u64(&format!("{}_0", meta.state_var_names[p]), ty_p);
                        let vc0 = lean_var_u64(&format!("{}_0", meta.state_var_names[c]), ty_c);
                        let sp_cur = smt_param_u64("s", p, ty_p);
                        let sc_cur = smt_param_u64("s", c, ty_c);
                        let sp_nxt = smt_param_u64("s1", p, ty_p);
                        let sc_nxt = smt_param_u64("s1", c, ty_c);
                        let sp_0 = smt_param_u64("s0", p, ty_p);
                        let sc_0 = smt_param_u64("s0", c, ty_c);
                        let sh = smt_bv_hex(stride, 64);
                        let smt_cur = format!(
                            "(= (bvadd {} (bvmul {} {})) (bvadd {} (bvmul {} {})))",
                            sp_cur, sh, sc_cur, sp_0, sh, sc_0
                        );
                        let smt_next = format!(
                            "(= (bvadd {} (bvmul {} {})) (bvadd {} (bvmul {} {})))",
                            sp_nxt, sh, sc_nxt, sp_0, sh, sc_0
                        );
                        cands.push(CandidateEntry {
                            inv: SynthesizedInvariant {
                                kind: CandidateKind::AffineStep {
                                    ptr_idx: p,
                                    counter_idx: c,
                                    stride,
                                    increasing: false,
                                },
                                lean_prop: format!(
                                    "{} + {}#64 * {} = {} + {}#64 * {}",
                                    vp, stride, vc, vp0, stride, vc0
                                ),
                                smt_expr: smt_cur.clone(),
                                provenance: InvariantProvenance::TraceOnly,
                                requires_no_wrap: false,
                            },
                            smt_cur,
                            smt_next,
                        });
                    }
                }
            }
        }
    }

    // 8. Candidate Termination Measures
    // Priority 1: Single strictly decreasing integer counter `v_j.toNat` (non-pointer preferred).
    for &i in &int_params {
        if !unchanged[i] && strict_dec_step[i] && !meta.param_is_ptr[i] {
            let ty = meta.param_tys[i];
            let v = &meta.state_var_names[i];
            measures.push(MeasureCandidate {
                lean_expr: format!("{}.toNat", v),
                smt_cur: smt_param_u64("s", i, ty),
                smt_next: smt_param_u64("s1", i, ty),
            });
        }
    }
    // Priority 2: Strictly increasing counter/pointer bounded by an unchanged variable.
    for &i in &int_params {
        if unchanged[i] || !strict_inc_step[i] {
            continue;
        }
        for &b in &int_params {
            if i == b || !unchanged[b] || meta.param_is_ptr[i] != meta.param_is_ptr[b] {
                continue;
            }
            let bounded = traces
                .iter()
                .all(|tr| tr.states.iter().all(|s| s[i] <= s[b]));
            if !bounded {
                continue;
            }
            let ty_i = meta.param_tys[i];
            let ty_b = meta.param_tys[b];
            let vi = lean_var_u64(&meta.state_var_names[i], ty_i);
            let vb = lean_var_u64(&meta.state_var_names[b], ty_b);
            let si_cur = smt_param_u64("s", i, ty_i);
            let si_nxt = smt_param_u64("s1", i, ty_i);
            let sb_cur = smt_param_u64("s", b, ty_b);
            let sb_nxt = smt_param_u64("s1", b, ty_b);
            let stride = best_stride[i];
            if stride > 1 {
                let shift = stride.trailing_zeros() as u64;
                measures.push(MeasureCandidate {
                    lean_expr: format!("({} - {}).toNat / {}", vb, vi, stride),
                    smt_cur: format!(
                        "(bvlshr (bvsub {} {}) {})",
                        sb_cur,
                        si_cur,
                        smt_bv_hex(shift, 64)
                    ),
                    smt_next: format!(
                        "(bvlshr (bvsub {} {}) {})",
                        sb_nxt,
                        si_nxt,
                        smt_bv_hex(shift, 64)
                    ),
                });
            } else {
                measures.push(MeasureCandidate {
                    lean_expr: format!("({} - {}).toNat", vb, vi),
                    smt_cur: format!("(bvsub {} {})", sb_cur, si_cur),
                    smt_next: format!("(bvsub {} {})", sb_nxt, si_nxt),
                });
            }
        }
    }
    // Priority 3: Strictly decreasing pointer (if no counter/bounded measure found).
    for &i in &int_params {
        if !unchanged[i] && strict_dec_step[i] && meta.param_is_ptr[i] {
            let ty = meta.param_tys[i];
            let v = &meta.state_var_names[i];
            measures.push(MeasureCandidate {
                lean_expr: format!("{}.toNat", v),
                smt_cur: smt_param_u64("s", i, ty),
                smt_next: smt_param_u64("s1", i, ty),
            });
        }
    }

    (cands, aux, measures)
}

// ---------------------------------------------------------------------------
// SMT-LIB2 Loop-Step Encoder & Incremental Z3 Houdini Pre-Filter
// ---------------------------------------------------------------------------

fn smt_sort(ty: ParamTy) -> &'static str {
    match ty {
        ParamTy::I32 => "(_ BitVec 32)",
        ParamTy::I64 => "(_ BitVec 64)",
        ParamTy::V128 => "(_ BitVec 128)",
        ParamTy::Flags => "(_ BitVec 4)",
    }
}

fn smt_coerce_to(expr: &str, from: ParamTy, to: ParamTy) -> String {
    if from == to {
        return expr.to_string();
    }
    match (from, to) {
        (ParamTy::I32, ParamTy::I64) => format!("((_ zero_extend 32) {})", expr),
        (ParamTy::I64, ParamTy::I32) => format!("((_ extract 31 0) {})", expr),
        (ParamTy::I64, ParamTy::V128) => format!("((_ zero_extend 64) {})", expr),
        (ParamTy::V128, ParamTy::I64) => format!("((_ extract 63 0) {})", expr),
        (ParamTy::V128, ParamTy::I32) => format!("((_ extract 31 0) {})", expr),
        (ParamTy::I32, ParamTy::V128) => format!("((_ zero_extend 96) {})", expr),
        _ => expr.to_string(),
    }
}

fn smt_cond_holds(cond: CondCode, flags_expr: &str) -> String {
    let n = format!("(= ((_ extract 3 3) {}) #b1)", flags_expr);
    let z = format!("(= ((_ extract 2 2) {}) #b1)", flags_expr);
    let c = format!("(= ((_ extract 1 1) {}) #b1)", flags_expr);
    let v = format!("(= ((_ extract 0 0) {}) #b1)", flags_expr);
    match cond {
        CondCode::EQ => z,
        CondCode::NE => format!("(not {})", z),
        CondCode::CS => c,
        CondCode::CC => format!("(not {})", c),
        CondCode::MI => n,
        CondCode::PL => format!("(not {})", n),
        CondCode::VS => v,
        CondCode::VC => format!("(not {})", v),
        CondCode::HI => format!("(and {} (not {}))", c, z),
        CondCode::LS => format!("(or (not {}) {})", c, z),
        CondCode::GE => format!("(= {} {})", n, v),
        CondCode::LT => format!("(distinct {} {})", n, v),
        CondCode::GT => format!("(and (not {}) (= {} {}))", z, n, v),
        CondCode::LE => format!("(or {} (distinct {} {}))", z, n, v),
        CondCode::AL | CondCode::NV => "true".to_string(),
    }
}

fn smt_pack_nzcv(n: &str, z: &str, c: &str, v: &str) -> String {
    format!(
        "(concat (ite {} #b1 #b0) (concat (ite {} #b1 #b0) (concat (ite {} #b1 #b0) (ite {} #b1 #b0))))",
        n, z, c, v
    )
}

fn smt_add_flags(w: u32, x: &str, y: &str) -> String {
    let top = w - 1;
    let zero = format!("(_ bv0 {})", w);
    let sum_ext = format!("(bvadd ((_ zero_extend 1) {}) ((_ zero_extend 1) {}))", x, y);
    let res = format!("(bvadd {} {})", x, y);
    let n = format!("(= ((_ extract {} {}) {}) #b1)", top, top, res);
    let z = format!("(= {} {})", res, zero);
    let c = format!("(= ((_ extract {} {}) {}) #b1)", w, w, sum_ext);
    let v = format!(
        "(and (= ((_ extract {} {}) {}) ((_ extract {} {}) {})) (distinct ((_ extract {} {}) {}) ((_ extract {} {}) {})))",
        top, top, x, top, top, y, top, top, res, top, top, x
    );
    smt_pack_nzcv(&n, &z, &c, &v)
}

fn smt_sub_flags(w: u32, x: &str, y: &str) -> String {
    let top = w - 1;
    let zero = format!("(_ bv0 {})", w);
    let res = format!("(bvsub {} {})", x, y);
    let n = format!("(= ((_ extract {} {}) {}) #b1)", top, top, res);
    let z = format!("(= {} {})", res, zero);
    let c = format!("(bvuge {} {})", x, y);
    let v = format!(
        "(and (distinct ((_ extract {} {}) {}) ((_ extract {} {}) {})) (distinct ((_ extract {} {}) {}) ((_ extract {} {}) {})))",
        top, top, x, top, top, y, top, top, res, top, top, x
    );
    smt_pack_nzcv(&n, &z, &c, &v)
}

fn smt_adc_flags(w: u32, x: &str, y: &str, fl: &str) -> String {
    let top = w - 1;
    let zero = format!("(_ bv0 {})", w);
    let cin = format!(
        "(ite (= ((_ extract 1 1) {}) #b1) (_ bv1 {}) (_ bv0 {}))",
        fl,
        w + 1,
        w + 1
    );
    let sum_ext = format!(
        "(bvadd (bvadd ((_ zero_extend 1) {}) ((_ zero_extend 1) {})) {})",
        x, y, cin
    );
    let res = format!("((_ extract {} 0) {})", top, sum_ext);
    let n = format!("(= ((_ extract {} {}) {}) #b1)", top, top, res);
    let z = format!("(= {} {})", res, zero);
    let c = format!("(= ((_ extract {} {}) {}) #b1)", w, w, sum_ext);
    let v = format!(
        "(and (= ((_ extract {} {}) {}) ((_ extract {} {}) {})) (distinct ((_ extract {} {}) {}) ((_ extract {} {}) {})))",
        top, top, x, top, top, y, top, top, res, top, top, x
    );
    smt_pack_nzcv(&n, &z, &c, &v)
}

fn smt_logical_flags(w: u32, res: &str) -> String {
    let top = w - 1;
    let zero = format!("(_ bv0 {})", w);
    let n = format!("(= ((_ extract {} {}) {}) #b1)", top, top, res);
    let z = format!("(= {} {})", res, zero);
    smt_pack_nzcv(&n, &z, "false", "false")
}

fn smt_bitfield(w: u32, kind: u8, dst: Option<&str>, src: &str, immr: u8, imms: u8) -> Result<String> {
    let r = (immr as u32) % w;
    let s = (imms as u32) % w;
    if s >= r {
        let len = s - r + 1;
        let field = format!("((_ extract {} {}) {})", s, r, src);
        let pad = w - len;
        match kind {
            0 => Ok(if pad == 0 {
                field
            } else {
                format!("((_ zero_extend {}) {})", pad, field)
            }),
            1 => Ok(if pad == 0 {
                field
            } else {
                format!("((_ sign_extend {}) {})", pad, field)
            }),
            2 => {
                let d = dst.unwrap_or(src);
                if pad == 0 {
                    Ok(field)
                } else {
                    Ok(format!("(concat ((_ extract {} {}) {}) {})", w - 1, len, d, field))
                }
            }
            _ => bail!("invalid bitfield kind"),
        }
    } else {
        let pos = w - r;
        let len = s + 1;
        let eff_len = len.min(w - pos);
        let field = format!("((_ extract {} 0) {})", eff_len - 1, src);
        let low_zeros = format!("(_ bv0 {})", pos);
        let top_pad = w - pos - eff_len;
        match kind {
            0 => {
                let shifted = format!("(concat {} {})", field, low_zeros);
                if top_pad == 0 {
                    Ok(shifted)
                } else {
                    Ok(format!("((_ zero_extend {}) {})", top_pad, shifted))
                }
            }
            1 => {
                let top_ext = if top_pad == 0 {
                    field
                } else {
                    format!("((_ sign_extend {}) {})", top_pad, field)
                };
                Ok(format!("(concat {} {})", top_ext, low_zeros))
            }
            2 => {
                let d = dst.unwrap_or(src);
                let low_d = format!("((_ extract {} 0) {})", pos - 1, d);
                if top_pad == 0 {
                    Ok(format!("(concat {} {})", field, low_d))
                } else {
                    let hi_d = format!("((_ extract {} {}) {})", w - 1, pos + eff_len, d);
                    Ok(format!("(concat {} (concat {} {}))", hi_d, field, low_d))
                }
            }
            _ => bail!("invalid bitfield kind"),
        }
    }
}

fn smt_rev_bytes(w: u32, x: &str) -> String {
    let nbytes = w / 8;
    let mut parts = Vec::with_capacity(nbytes as usize);
    for b in 0..nbytes {
        parts.push(format!("((_ extract {} {}) {})", b * 8 + 7, b * 8, x));
    }
    let mut acc = parts.pop().unwrap();
    while let Some(p) = parts.pop() {
        acc = format!("(concat {} {})", p, acc);
    }
    acc
}

fn smt_pure_op(
    op: &PureOp,
    args: &[usize],
    env: &[(String, ParamTy)],
    uses_sym: &mut bool,
    uses_alloca: &mut bool,
) -> Result<(ParamTy, String)> {
    let lookup = |db: usize| -> Result<(&str, ParamTy)> {
        let idx = env
            .len()
            .checked_sub(1 + db)
            .ok_or_else(|| anyhow::anyhow!("De Bruijn index {} out of bounds", db))?;
        Ok((env[idx].0.as_str(), env[idx].1))
    };
    let g64 = |i: usize| -> Result<String> {
        let (n, t) = lookup(args[i])?;
        Ok(smt_coerce_to(n, t, ParamTy::I64))
    };
    let g32 = |i: usize| -> Result<String> {
        let (n, t) = lookup(args[i])?;
        Ok(smt_coerce_to(n, t, ParamTy::I32))
    };
    let gfl = |i: usize| -> Result<String> {
        let (n, t) = lookup(args[i])?;
        if t != ParamTy::Flags {
            bail!("expected Flags operand");
        }
        Ok(n.to_string())
    };

    match *op {
        PureOp::Const32(v) => Ok((ParamTy::I32, smt_bv_hex(v as u64, 32))),
        PureOp::Const64(v) => Ok((ParamTy::I64, smt_bv_hex(v, 64))),
        PureOp::Const128(v) => {
            let lo = v as u64;
            let hi = (v >> 64) as u64;
            Ok((
                ParamTy::V128,
                format!("(concat {} {})", smt_bv_hex(hi, 64), smt_bv_hex(lo, 64)),
            ))
        }
        PureOp::AllocaAddr(id, off) => {
            *uses_alloca = true;
            let base = format!("(alloca_addr {})", smt_bv_hex(id as u64, 64));
            let expr = if off == 0 {
                base
            } else {
                format!("(bvadd {} {})", base, smt_bv_hex(off as u64, 64))
            };
            Ok((ParamTy::I64, expr))
        }
        PureOp::SymAddr(sym, off) => {
            *uses_sym = true;
            let base = format!("(sym_addr {})", smt_bv_hex(sym as u64, 64));
            let expr = if off == 0 {
                base
            } else {
                format!("(bvadd {} {})", base, smt_bv_hex(off as u64, 64))
            };
            Ok((ParamTy::I64, expr))
        }
        PureOp::Add64 => Ok((ParamTy::I64, format!("(bvadd {} {})", g64(0)?, g64(1)?))),
        PureOp::Add32 => Ok((ParamTy::I32, format!("(bvadd {} {})", g32(0)?, g32(1)?))),
        PureOp::Sub64 => Ok((ParamTy::I64, format!("(bvsub {} {})", g64(0)?, g64(1)?))),
        PureOp::Sub32 => Ok((ParamTy::I32, format!("(bvsub {} {})", g32(0)?, g32(1)?))),
        PureOp::Adc64 => {
            let cin = format!(
                "(ite (= ((_ extract 1 1) {}) #b1) #x0000000000000001 #x0000000000000000)",
                gfl(2)?
            );
            Ok((ParamTy::I64, format!("(bvadd (bvadd {} {}) {})", g64(0)?, g64(1)?, cin)))
        }
        PureOp::Adc32 => {
            let cin = format!("(ite (= ((_ extract 1 1) {}) #b1) #x00000001 #x00000000)", gfl(2)?);
            Ok((ParamTy::I32, format!("(bvadd (bvadd {} {}) {})", g32(0)?, g32(1)?, cin)))
        }
        PureOp::Sbc64 => {
            let cin = format!(
                "(ite (= ((_ extract 1 1) {}) #b1) #x0000000000000001 #x0000000000000000)",
                gfl(2)?
            );
            Ok((
                ParamTy::I64,
                format!("(bvadd (bvadd {} (bvnot {})) {})", g64(0)?, g64(1)?, cin),
            ))
        }
        PureOp::Sbc32 => {
            let cin = format!("(ite (= ((_ extract 1 1) {}) #b1) #x00000001 #x00000000)", gfl(2)?);
            Ok((
                ParamTy::I32,
                format!("(bvadd (bvadd {} (bvnot {})) {})", g32(0)?, g32(1)?, cin),
            ))
        }
        PureOp::Mul64 => Ok((ParamTy::I64, format!("(bvmul {} {})", g64(0)?, g64(1)?))),
        PureOp::Mul32 => Ok((ParamTy::I32, format!("(bvmul {} {})", g32(0)?, g32(1)?))),
        PureOp::Madd64 => Ok((
            ParamTy::I64,
            format!("(bvadd {} (bvmul {} {}))", g64(2)?, g64(0)?, g64(1)?),
        )),
        PureOp::Madd32 => Ok((
            ParamTy::I32,
            format!("(bvadd {} (bvmul {} {}))", g32(2)?, g32(0)?, g32(1)?),
        )),
        PureOp::Msub64 => Ok((
            ParamTy::I64,
            format!("(bvsub {} (bvmul {} {}))", g64(2)?, g64(0)?, g64(1)?),
        )),
        PureOp::Msub32 => Ok((
            ParamTy::I32,
            format!("(bvsub {} (bvmul {} {}))", g32(2)?, g32(0)?, g32(1)?),
        )),
        PureOp::Umaddl => Ok((
            ParamTy::I64,
            format!(
                "(bvadd {} (bvmul ((_ zero_extend 32) {}) ((_ zero_extend 32) {})))",
                g64(2)?,
                g32(0)?,
                g32(1)?
            ),
        )),
        PureOp::Umsubl => Ok((
            ParamTy::I64,
            format!(
                "(bvsub {} (bvmul ((_ zero_extend 32) {}) ((_ zero_extend 32) {})))",
                g64(2)?,
                g32(0)?,
                g32(1)?
            ),
        )),
        PureOp::Smaddl => Ok((
            ParamTy::I64,
            format!(
                "(bvadd {} (bvmul ((_ sign_extend 32) {}) ((_ sign_extend 32) {})))",
                g64(2)?,
                g32(0)?,
                g32(1)?
            ),
        )),
        PureOp::Smsubl => Ok((
            ParamTy::I64,
            format!(
                "(bvsub {} (bvmul ((_ sign_extend 32) {}) ((_ sign_extend 32) {})))",
                g64(2)?,
                g32(0)?,
                g32(1)?
            ),
        )),
        PureOp::Umulh => Ok((
            ParamTy::I64,
            format!(
                "((_ extract 127 64) (bvmul ((_ zero_extend 64) {}) ((_ zero_extend 64) {})))",
                g64(0)?,
                g64(1)?
            ),
        )),
        PureOp::Smulh => Ok((
            ParamTy::I64,
            format!(
                "((_ extract 127 64) (bvmul ((_ sign_extend 64) {}) ((_ sign_extend 64) {})))",
                g64(0)?,
                g64(1)?
            ),
        )),
        PureOp::Udiv64 => {
            let x = g64(0)?;
            let y = g64(1)?;
            Ok((
                ParamTy::I64,
                format!(
                    "(ite (= {} #x0000000000000000) #x0000000000000000 (bvudiv {} {}))",
                    y, x, y
                ),
            ))
        }
        PureOp::Udiv32 => {
            let x = g32(0)?;
            let y = g32(1)?;
            Ok((
                ParamTy::I32,
                format!("(ite (= {} #x00000000) #x00000000 (bvudiv {} {}))", y, x, y),
            ))
        }
        PureOp::Sdiv64 => {
            let x = g64(0)?;
            let y = g64(1)?;
            Ok((
                ParamTy::I64,
                format!(
                    "(ite (= {} #x0000000000000000) #x0000000000000000 (ite (and (= {} #x8000000000000000) (= {} #xffffffffffffffff)) #x8000000000000000 (bvsdiv {} {})))",
                    y, x, y, x, y
                ),
            ))
        }
        PureOp::Sdiv32 => {
            let x = g32(0)?;
            let y = g32(1)?;
            Ok((
                ParamTy::I32,
                format!(
                    "(ite (= {} #x00000000) #x00000000 (ite (and (= {} #x80000000) (= {} #xffffffff)) #x80000000 (bvsdiv {} {})))",
                    y, x, y, x, y
                ),
            ))
        }
        PureOp::And64 => Ok((ParamTy::I64, format!("(bvand {} {})", g64(0)?, g64(1)?))),
        PureOp::And32 => Ok((ParamTy::I32, format!("(bvand {} {})", g32(0)?, g32(1)?))),
        PureOp::Or64 => Ok((ParamTy::I64, format!("(bvor {} {})", g64(0)?, g64(1)?))),
        PureOp::Or32 => Ok((ParamTy::I32, format!("(bvor {} {})", g32(0)?, g32(1)?))),
        PureOp::Xor64 => Ok((ParamTy::I64, format!("(bvxor {} {})", g64(0)?, g64(1)?))),
        PureOp::Xor32 => Ok((ParamTy::I32, format!("(bvxor {} {})", g32(0)?, g32(1)?))),
        PureOp::Bic64 => Ok((ParamTy::I64, format!("(bvand {} (bvnot {}))", g64(0)?, g64(1)?))),
        PureOp::Bic32 => Ok((ParamTy::I32, format!("(bvand {} (bvnot {}))", g32(0)?, g32(1)?))),
        PureOp::Orn64 => Ok((ParamTy::I64, format!("(bvor {} (bvnot {}))", g64(0)?, g64(1)?))),
        PureOp::Orn32 => Ok((ParamTy::I32, format!("(bvor {} (bvnot {}))", g32(0)?, g32(1)?))),
        PureOp::Eon64 => Ok((ParamTy::I64, format!("(bvxor {} (bvnot {}))", g64(0)?, g64(1)?))),
        PureOp::Eon32 => Ok((ParamTy::I32, format!("(bvxor {} (bvnot {}))", g32(0)?, g32(1)?))),
        PureOp::Not64 => Ok((ParamTy::I64, format!("(bvnot {})", g64(0)?))),
        PureOp::Not32 => Ok((ParamTy::I32, format!("(bvnot {})", g32(0)?))),
        PureOp::Shl64 => Ok((
            ParamTy::I64,
            format!("(bvshl {} (bvand {} #x000000000000003f))", g64(0)?, g64(1)?),
        )),
        PureOp::Shl32 => Ok((
            ParamTy::I32,
            format!("(bvshl {} (bvand {} #x0000001f))", g32(0)?, g32(1)?),
        )),
        PureOp::Lsr64 => Ok((
            ParamTy::I64,
            format!("(bvlshr {} (bvand {} #x000000000000003f))", g64(0)?, g64(1)?),
        )),
        PureOp::Lsr32 => Ok((
            ParamTy::I32,
            format!("(bvlshr {} (bvand {} #x0000001f))", g32(0)?, g32(1)?),
        )),
        PureOp::Asr64 => Ok((
            ParamTy::I64,
            format!("(bvashr {} (bvand {} #x000000000000003f))", g64(0)?, g64(1)?),
        )),
        PureOp::Asr32 => Ok((
            ParamTy::I32,
            format!("(bvashr {} (bvand {} #x0000001f))", g32(0)?, g32(1)?),
        )),
        PureOp::Ror64 => {
            let x = g64(0)?;
            let s = format!("(bvand {} #x000000000000003f)", g64(1)?);
            Ok((
                ParamTy::I64,
                format!(
                    "(ite (= {} #x0000000000000000) {} (bvor (bvlshr {} {}) (bvshl {} (bvsub #x0000000000000040 {}))))",
                    s, x, x, s, x, s
                ),
            ))
        }
        PureOp::Ror32 => {
            let x = g32(0)?;
            let s = format!("(bvand {} #x0000001f)", g32(1)?);
            Ok((
                ParamTy::I32,
                format!(
                    "(ite (= {} #x00000000) {} (bvor (bvlshr {} {}) (bvshl {} (bvsub #x00000020 {}))))",
                    s, x, x, s, x, s
                ),
            ))
        }
        PureOp::Shl64Imm(n) => Ok((
            ParamTy::I64,
            format!("(bvshl {} {})", g64(0)?, smt_bv_hex((n % 64) as u64, 64)),
        )),
        PureOp::Shl32Imm(n) => Ok((
            ParamTy::I32,
            format!("(bvshl {} {})", g32(0)?, smt_bv_hex((n % 32) as u64, 32)),
        )),
        PureOp::Lsr64Imm(n) => Ok((
            ParamTy::I64,
            format!("(bvlshr {} {})", g64(0)?, smt_bv_hex((n % 64) as u64, 64)),
        )),
        PureOp::Lsr32Imm(n) => Ok((
            ParamTy::I32,
            format!("(bvlshr {} {})", g32(0)?, smt_bv_hex((n % 32) as u64, 32)),
        )),
        PureOp::Asr64Imm(n) => Ok((
            ParamTy::I64,
            format!("(bvashr {} {})", g64(0)?, smt_bv_hex((n % 64) as u64, 64)),
        )),
        PureOp::Asr32Imm(n) => Ok((
            ParamTy::I32,
            format!("(bvashr {} {})", g32(0)?, smt_bv_hex((n % 32) as u64, 32)),
        )),
        PureOp::Ubfm64(r, s) => Ok((ParamTy::I64, smt_bitfield(64, 0, None, &g64(0)?, r, s)?)),
        PureOp::Ubfm32(r, s) => Ok((ParamTy::I32, smt_bitfield(32, 0, None, &g32(0)?, r, s)?)),
        PureOp::Sbfm64(r, s) => Ok((ParamTy::I64, smt_bitfield(64, 1, None, &g64(0)?, r, s)?)),
        PureOp::Sbfm32(r, s) => Ok((ParamTy::I32, smt_bitfield(32, 1, None, &g32(0)?, r, s)?)),
        PureOp::Bfm64(r, s) => Ok((
            ParamTy::I64,
            smt_bitfield(64, 2, Some(&g64(0)?), &g64(1)?, r, s)?,
        )),
        PureOp::Bfm32(r, s) => Ok((
            ParamTy::I32,
            smt_bitfield(32, 2, Some(&g32(0)?), &g32(1)?, r, s)?,
        )),
        PureOp::Extr64(lsb) => {
            let sh = (lsb % 64) as u32;
            Ok((
                ParamTy::I64,
                format!("((_ extract {} {}) (concat {} {}))", sh + 63, sh, g64(0)?, g64(1)?),
            ))
        }
        PureOp::Extr32(lsb) => {
            let sh = (lsb % 32) as u32;
            Ok((
                ParamTy::I32,
                format!("((_ extract {} {}) (concat {} {}))", sh + 31, sh, g32(0)?, g32(1)?),
            ))
        }
        PureOp::Rev64 => Ok((ParamTy::I64, smt_rev_bytes(64, &g64(0)?))),
        PureOp::Rev32 => Ok((ParamTy::I32, smt_rev_bytes(32, &g32(0)?))),
        PureOp::Zext32to64 => Ok((ParamTy::I64, format!("((_ zero_extend 32) {})", g32(0)?))),
        PureOp::Sext32to64 => Ok((ParamTy::I64, format!("((_ sign_extend 32) {})", g32(0)?))),
        PureOp::Trunc64to32 => Ok((ParamTy::I32, format!("((_ extract 31 0) {})", g64(0)?))),
        PureOp::Zext8to32 => Ok((
            ParamTy::I32,
            format!("((_ zero_extend 24) ((_ extract 7 0) {}))", g32(0)?),
        )),
        PureOp::Zext16to32 => Ok((
            ParamTy::I32,
            format!("((_ zero_extend 16) ((_ extract 15 0) {}))", g32(0)?),
        )),
        PureOp::Sext8to32 => Ok((
            ParamTy::I32,
            format!("((_ sign_extend 24) ((_ extract 7 0) {}))", g32(0)?),
        )),
        PureOp::Sext16to32 => Ok((
            ParamTy::I32,
            format!("((_ sign_extend 16) ((_ extract 15 0) {}))", g32(0)?),
        )),
        PureOp::Zext8to64 => Ok((
            ParamTy::I64,
            format!("((_ zero_extend 56) ((_ extract 7 0) {}))", g64(0)?),
        )),
        PureOp::Zext16to64 => Ok((
            ParamTy::I64,
            format!("((_ zero_extend 48) ((_ extract 15 0) {}))", g64(0)?),
        )),
        PureOp::Sext8to64 => Ok((
            ParamTy::I64,
            format!("((_ sign_extend 56) ((_ extract 7 0) {}))", g64(0)?),
        )),
        PureOp::Sext16to64 => Ok((
            ParamTy::I64,
            format!("((_ sign_extend 48) ((_ extract 15 0) {}))", g64(0)?),
        )),
        PureOp::AddFlags64 => Ok((ParamTy::Flags, smt_add_flags(64, &g64(0)?, &g64(1)?))),
        PureOp::AddFlags32 => Ok((ParamTy::Flags, smt_add_flags(32, &g32(0)?, &g32(1)?))),
        PureOp::SubFlags64 => Ok((ParamTy::Flags, smt_sub_flags(64, &g64(0)?, &g64(1)?))),
        PureOp::SubFlags32 => Ok((ParamTy::Flags, smt_sub_flags(32, &g32(0)?, &g32(1)?))),
        PureOp::AdcFlags64 => Ok((
            ParamTy::Flags,
            smt_adc_flags(64, &g64(0)?, &g64(1)?, &gfl(2)?),
        )),
        PureOp::AdcFlags32 => Ok((
            ParamTy::Flags,
            smt_adc_flags(32, &g32(0)?, &g32(1)?, &gfl(2)?),
        )),
        PureOp::SbcFlags64 => Ok((
            ParamTy::Flags,
            smt_adc_flags(64, &g64(0)?, &format!("(bvnot {})", g64(1)?), &gfl(2)?),
        )),
        PureOp::SbcFlags32 => Ok((
            ParamTy::Flags,
            smt_adc_flags(32, &g32(0)?, &format!("(bvnot {})", g32(1)?), &gfl(2)?),
        )),
        PureOp::AndFlags64 => Ok((
            ParamTy::Flags,
            smt_logical_flags(64, &format!("(bvand {} {})", g64(0)?, g64(1)?)),
        )),
        PureOp::AndFlags32 => Ok((
            ParamTy::Flags,
            smt_logical_flags(32, &format!("(bvand {} {})", g32(0)?, g32(1)?)),
        )),
        PureOp::Csel64(c) => Ok((
            ParamTy::I64,
            format!("(ite {} {} {})", smt_cond_holds(c, &gfl(2)?), g64(0)?, g64(1)?),
        )),
        PureOp::Csel32(c) => Ok((
            ParamTy::I32,
            format!("(ite {} {} {})", smt_cond_holds(c, &gfl(2)?), g32(0)?, g32(1)?),
        )),
        PureOp::Csinc64(c) => Ok((
            ParamTy::I64,
            format!(
                "(ite {} {} (bvadd {} #x0000000000000001))",
                smt_cond_holds(c, &gfl(2)?),
                g64(0)?,
                g64(1)?
            ),
        )),
        PureOp::Csinc32(c) => Ok((
            ParamTy::I32,
            format!(
                "(ite {} {} (bvadd {} #x00000001))",
                smt_cond_holds(c, &gfl(2)?),
                g32(0)?,
                g32(1)?
            ),
        )),
        PureOp::Csinv64(c) => Ok((
            ParamTy::I64,
            format!("(ite {} {} (bvnot {}))", smt_cond_holds(c, &gfl(2)?), g64(0)?, g64(1)?),
        )),
        PureOp::Csinv32(c) => Ok((
            ParamTy::I32,
            format!("(ite {} {} (bvnot {}))", smt_cond_holds(c, &gfl(2)?), g32(0)?, g32(1)?),
        )),
        PureOp::Csneg64(c) => Ok((
            ParamTy::I64,
            format!("(ite {} {} (bvneg {}))", smt_cond_holds(c, &gfl(2)?), g64(0)?, g64(1)?),
        )),
        PureOp::Csneg32(c) => Ok((
            ParamTy::I32,
            format!("(ite {} {} (bvneg {}))", smt_cond_holds(c, &gfl(2)?), g32(0)?, g32(1)?),
        )),
        PureOp::Ccmp64(c, nzcv) => Ok((
            ParamTy::Flags,
            format!(
                "(ite {} {} (_ bv{} 4))",
                smt_cond_holds(c, &gfl(2)?),
                smt_sub_flags(64, &g64(0)?, &g64(1)?),
                nzcv & 0xf
            ),
        )),
        PureOp::Ccmp32(c, nzcv) => Ok((
            ParamTy::Flags,
            format!(
                "(ite {} {} (_ bv{} 4))",
                smt_cond_holds(c, &gfl(2)?),
                smt_sub_flags(32, &g32(0)?, &g32(1)?),
                nzcv & 0xf
            ),
        )),
        PureOp::Ccmn64(c, nzcv) => Ok((
            ParamTy::Flags,
            format!(
                "(ite {} {} (_ bv{} 4))",
                smt_cond_holds(c, &gfl(2)?),
                smt_add_flags(64, &g64(0)?, &g64(1)?),
                nzcv & 0xf
            ),
        )),
        PureOp::Ccmn32(c, nzcv) => Ok((
            ParamTy::Flags,
            format!(
                "(ite {} {} (_ bv{} 4))",
                smt_cond_holds(c, &gfl(2)?),
                smt_add_flags(32, &g32(0)?, &g32(1)?),
                nzcv & 0xf
            ),
        )),
        ref other => bail!("unsupported PureOp in loop SMT encoding: {:?}", other),
    }
}

fn smt_cond(cond: &Cond, env: &[(String, ParamTy)]) -> Result<String> {
    let lookup = |db: usize| -> Result<(&str, ParamTy)> {
        let idx = env
            .len()
            .checked_sub(1 + db)
            .ok_or_else(|| anyhow::anyhow!("De Bruijn index {} out of bounds", db))?;
        Ok((env[idx].0.as_str(), env[idx].1))
    };
    match *cond {
        Cond::Flags(c, db) => {
            let (n, t) = lookup(db)?;
            if t != ParamTy::Flags {
                bail!("Cond::Flags requires Flags operand");
            }
            Ok(smt_cond_holds(c, n))
        }
        Cond::EqZero32(db) => {
            let (n, t) = lookup(db)?;
            Ok(format!("(= {} #x00000000)", smt_coerce_to(n, t, ParamTy::I32)))
        }
        Cond::NeZero32(db) => {
            let (n, t) = lookup(db)?;
            Ok(format!("(distinct {} #x00000000)", smt_coerce_to(n, t, ParamTy::I32)))
        }
        Cond::EqZero64(db) => {
            let (n, t) = lookup(db)?;
            Ok(format!(
                "(= {} #x0000000000000000)",
                smt_coerce_to(n, t, ParamTy::I64)
            ))
        }
        Cond::NeZero64(db) => {
            let (n, t) = lookup(db)?;
            Ok(format!(
                "(distinct {} #x0000000000000000)",
                smt_coerce_to(n, t, ParamTy::I64)
            ))
        }
        Cond::BitZero64(db, bit) => {
            let (n, t) = lookup(db)?;
            let b = (bit % 64) as u32;
            Ok(format!(
                "(= ((_ extract {} {}) {}) #b0)",
                b,
                b,
                smt_coerce_to(n, t, ParamTy::I64)
            ))
        }
        Cond::BitOne64(db, bit) => {
            let (n, t) = lookup(db)?;
            let b = (bit % 64) as u32;
            Ok(format!(
                "(= ((_ extract {} {}) {}) #b1)",
                b,
                b,
                smt_coerce_to(n, t, ParamTy::I64)
            ))
        }
    }
}

/// Topologically sort the acyclic loop-body DAG formed by removing all back-edges `(_ -> header)`.
fn loop_body_topo(ir: &IrFn, meta: &LoopMeta) -> Result<Vec<usize>> {
    let mut in_deg: BTreeMap<usize, usize> = BTreeMap::new();
    let mut succs: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for &b in &meta.body_set {
        in_deg.insert(b, 0);
        succs.insert(b, Vec::new());
    }
    for &b in &meta.body_set {
        let blk = &ir.blocks[b];
        let mut add_edge = |tgt: usize| {
            if tgt != meta.header && meta.body_set.contains(&tgt) {
                let s = succs.get_mut(&b).unwrap();
                if !s.contains(&tgt) {
                    s.push(tgt);
                    *in_deg.get_mut(&tgt).unwrap() += 1;
                }
            }
        };
        match &blk.term {
            Term::Jump { target, .. } => add_edge(*target),
            Term::CondBr { t_bid, f_bid, .. } => {
                add_edge(*t_bid);
                add_edge(*f_bid);
            }
            Term::Switch { cases, .. } => {
                for tgt in switch_unique_targets(cases) {
                    add_edge(tgt);
                }
            }
            Term::Ret(_) | Term::Unreachable => {}
            Term::TailCall { .. }
            | Term::CallNoRet { .. }
            | Term::TailCallIndirect { .. } => {
                bail!("loop body contains tail call");
            }
        }
    }

    let mut q: VecDeque<usize> = in_deg
        .iter()
        .filter_map(|(&b, &d)| if d == 0 { Some(b) } else { None })
        .collect();
    let mut order = Vec::with_capacity(meta.body_set.len());
    while let Some(u) = q.pop_front() {
        order.push(u);
        for &v in &succs[&u] {
            let d = in_deg.get_mut(&v).unwrap();
            *d -= 1;
            if *d == 0 {
                q.push_back(v);
            }
        }
    }
    if order.len() != meta.body_set.len() {
        bail!("loop body contains a nested cycle");
    }
    Ok(order)
}

/// One memory write site recorded during symbolic encoding of a loop iteration.
#[derive(Debug, Clone)]
struct RecordedStore {
    reach: String,
    addr: String,
    byte_width: u64,
}

/// Build an exact modular `BitVec 64` non-overlap check proving that a struct field
/// `[s_base + byte_offset, s_base + byte_offset + byte_width)` is untouched across the loop step
/// and that `s1_base = s_base`.
fn smt_field_preserved_step(
    base_param_idx: usize,
    base_ty: ParamTy,
    byte_offset: u64,
    byte_width: usize,
    stores: &[RecordedStore],
) -> String {
    let b_cur = smt_param_u64("s", base_param_idx, base_ty);
    let b_nxt = smt_param_u64("s1", base_param_idx, base_ty);
    let field_addr = if byte_offset == 0 {
        b_cur.clone()
    } else {
        format!("(bvadd {} {})", b_cur, smt_bv_hex(byte_offset, 64))
    };
    let field_w_hex = smt_bv_hex(byte_width as u64, 64);

    let mut clauses = Vec::with_capacity(1 + stores.len());
    clauses.push(format!("(= {} {})", b_nxt, b_cur));
    for st in stores {
        let store_w_hex = smt_bv_hex(st.byte_width, 64);
        let disjoint = format!(
            "(and (bvuge (bvsub {} {}) {}) (bvuge (bvsub {} {}) {}))",
            st.addr, field_addr, field_w_hex, field_addr, st.addr, store_w_hex
        );
        if st.reach == "true" {
            clauses.push(disjoint);
        } else {
            clauses.push(format!("(=> {} {})", st.reach, disjoint));
        }
    }
    if clauses.len() == 1 {
        clauses.pop().unwrap()
    } else {
        format!("(and {})", clauses.join(" "))
    }
}

/// Encode the single-iteration loop transition `(s) -> (loop_guard, s1)` plus recorded store sites
/// as a pure `QF_BV` (or `QF_UFBV` when `SymAddr`/`AllocaAddr` appear) SMT-LIB2 preamble.
///
/// Memory loads are soundly over-approximated as fresh unconstrained bitvector constants, and
/// memory stores are recorded as `(reach, addr, byte_width)` intervals so `UnchangedStructField`
/// preservation is checked via exact modular byte-interval disjointness with zero array-theory
/// overhead.
fn encode_loop_step_smt2(ir: &IrFn, meta: &LoopMeta) -> Result<(String, Vec<RecordedStore>)> {
    let topo = loop_body_topo(ir, meta)?;
    let mut uses_sym = false;
    let mut uses_alloca = false;

    for &b in &topo {
        for op in &ir.blocks[b].ops {
            match op {
                Op::Call { .. } | Op::CallIndirect { .. } => {
                    bail!("loop body contains opaque call");
                }
                Op::AtomicRmw { .. } | Op::Cas { .. } | Op::Stxr { .. } => {
                    bail!("loop body contains unsupported atomic RMW/CAS/STXR in SMT step");
                }
                _ => {}
            }
        }
    }

    let mut body_defs = String::new();
    let mut fresh_decls = String::new();
    let mut stores: Vec<RecordedStore> = Vec::new();
    let mut next_id = 0usize;

    struct IncomingEdge {
        cond: String,
        args: Vec<String>,
    }
    let mut incoming: BTreeMap<usize, Vec<IncomingEdge>> = BTreeMap::new();
    let mut back_edges: Vec<IncomingEdge> = Vec::new();

    for &bi in &topo {
        let blk = &ir.blocks[bi];
        let (reach_name, cur_params) = if bi == meta.header {
            let ps: Vec<(String, ParamTy)> = blk
                .params
                .iter()
                .enumerate()
                .map(|(pi, &ty)| (format!("s_{}", pi), ty))
                .collect();
            ("true".to_string(), ps)
        } else {
            let edges = incoming.remove(&bi).unwrap_or_default();
            if edges.is_empty() {
                continue;
            }
            let rname = format!("reach_b{}", bi);
            let r_expr = if edges.len() == 1 {
                edges[0].cond.clone()
            } else {
                let parts: Vec<&str> = edges.iter().map(|e| e.cond.as_str()).collect();
                format!("(or {})", parts.join(" "))
            };
            writeln!(body_defs, "(define-fun {} () Bool {})", rname, r_expr).unwrap();

            let mut ps = Vec::with_capacity(blk.params.len());
            for (pi, &ty) in blk.params.iter().enumerate() {
                let pname = format!("b{}_p{}", bi, pi);
                let mut expr = edges.last().unwrap().args[pi].clone();
                for e in edges[..edges.len() - 1].iter().rev() {
                    expr = format!("(ite {} {} {})", e.cond, e.args[pi], expr);
                }
                writeln!(body_defs, "(define-fun {} () {} {})", pname, smt_sort(ty), expr).unwrap();
                ps.push((pname, ty));
            }
            (rname, ps)
        };

        let mut env: Vec<(String, ParamTy)> = cur_params;
        // Track flag-producing pure ops so `Cond::Flags` can fuse directly into compact
        // comparisons (`distinct`, `bvult`, etc.) instead of extracting from 4-bit packed NZCV.
        #[derive(Clone)]
        enum FlagOrigin {
            Sub(u32, String, String),
            And(u32, String, String),
        }
        let mut flag_origins: BTreeMap<usize, FlagOrigin> = BTreeMap::new();
        fn lookup_smt_env<'a>(
            env: &'a [(String, ParamTy)],
            db: usize,
        ) -> Result<(&'a str, ParamTy)> {
            let idx = env
                .len()
                .checked_sub(1 + db)
                .ok_or_else(|| anyhow::anyhow!("De Bruijn index {} OOB", db))?;
            Ok((env[idx].0.as_str(), env[idx].1))
        }
        let lookup = lookup_smt_env;

        for op in &blk.ops {
            match op {
                Op::Pure(p, args) => {
                    let (ty, expr) =
                        smt_pure_op(p, args, &env, &mut uses_sym, &mut uses_alloca)?;
                    let vname = format!("v_{}", next_id);
                    next_id += 1;
                    let env_idx = env.len();
                    match p {
                        PureOp::SubFlags64 if args.len() == 2 => {
                            let (a, ta) = lookup(&env, args[0])?;
                            let (b, tb) = lookup(&env, args[1])?;
                            flag_origins.insert(
                                env_idx,
                                FlagOrigin::Sub(
                                    64,
                                    smt_coerce_to(a, ta, ParamTy::I64),
                                    smt_coerce_to(b, tb, ParamTy::I64),
                                ),
                            );
                        }
                        PureOp::SubFlags32 if args.len() == 2 => {
                            let (a, ta) = lookup(&env, args[0])?;
                            let (b, tb) = lookup(&env, args[1])?;
                            flag_origins.insert(
                                env_idx,
                                FlagOrigin::Sub(
                                    32,
                                    smt_coerce_to(a, ta, ParamTy::I32),
                                    smt_coerce_to(b, tb, ParamTy::I32),
                                ),
                            );
                        }
                        PureOp::AndFlags64 if args.len() == 2 => {
                            let (a, ta) = lookup(&env, args[0])?;
                            let (b, tb) = lookup(&env, args[1])?;
                            flag_origins.insert(
                                env_idx,
                                FlagOrigin::And(
                                    64,
                                    smt_coerce_to(a, ta, ParamTy::I64),
                                    smt_coerce_to(b, tb, ParamTy::I64),
                                ),
                            );
                        }
                        PureOp::AndFlags32 if args.len() == 2 => {
                            let (a, ta) = lookup(&env, args[0])?;
                            let (b, tb) = lookup(&env, args[1])?;
                            flag_origins.insert(
                                env_idx,
                                FlagOrigin::And(
                                    32,
                                    smt_coerce_to(a, ta, ParamTy::I32),
                                    smt_coerce_to(b, tb, ParamTy::I32),
                                ),
                            );
                        }
                        _ => {}
                    }
                    writeln!(body_defs, "(define-fun {} () {} {})", vname, smt_sort(ty), expr)
                        .unwrap();
                    env.push((vname, ty));
                }
                Op::Undef64 => {
                    let vname = format!("undef_{}", next_id);
                    next_id += 1;
                    writeln!(fresh_decls, "(declare-const {} (_ BitVec 64))", vname).unwrap();
                    env.push((vname, ParamTy::I64));
                }
                Op::Load { out64, .. } | Op::LoadAtomic { out64, .. } => {
                    let ty = if *out64 { ParamTy::I64 } else { ParamTy::I32 };
                    let vname = format!("ld_{}", next_id);
                    next_id += 1;
                    writeln!(fresh_decls, "(declare-const {} {})", vname, smt_sort(ty)).unwrap();
                    env.push((vname, ty));
                }
                Op::LoadD { .. } | Op::LoadQ { .. } => {
                    let vname = format!("ld_{}", next_id);
                    next_id += 1;
                    writeln!(fresh_decls, "(declare-const {} (_ BitVec 128))", vname).unwrap();
                    env.push((vname, ParamTy::V128));
                }
                Op::LoadPair64 { .. } => {
                    let v1 = format!("ld_{}", next_id);
                    next_id += 1;
                    let v2 = format!("ld_{}", next_id);
                    next_id += 1;
                    writeln!(fresh_decls, "(declare-const {} (_ BitVec 64))", v1).unwrap();
                    writeln!(fresh_decls, "(declare-const {} (_ BitVec 64))", v2).unwrap();
                    env.push((v1, ParamTy::I64));
                    env.push((v2, ParamTy::I64));
                }
                Op::LoadPairQ { .. } => {
                    let v1 = format!("ld_{}", next_id);
                    next_id += 1;
                    let v2 = format!("ld_{}", next_id);
                    next_id += 1;
                    writeln!(fresh_decls, "(declare-const {} (_ BitVec 128))", v1).unwrap();
                    writeln!(fresh_decls, "(declare-const {} (_ BitVec 128))", v2).unwrap();
                    env.push((v1, ParamTy::V128));
                    env.push((v2, ParamTy::V128));
                }
                Op::LoadVecN { n, .. } => {
                    for _ in 0..*n {
                        let v = format!("ld_{}", next_id);
                        next_id += 1;
                        writeln!(fresh_decls, "(declare-const {} (_ BitVec 128))", v).unwrap();
                        env.push((v, ParamTy::V128));
                    }
                }
                Op::Store { width, addr, .. } | Op::StoreAtomic { width, addr, .. } => {
                    let (an, at) = lookup(&env, *addr)?;
                    stores.push(RecordedStore {
                        reach: reach_name.clone(),
                        addr: smt_coerce_to(an, at, ParamTy::I64),
                        byte_width: mem_width_bytes(*width) as u64,
                    });
                }
                Op::StoreD { addr, .. } => {
                    let (an, at) = lookup(&env, *addr)?;
                    stores.push(RecordedStore {
                        reach: reach_name.clone(),
                        addr: smt_coerce_to(an, at, ParamTy::I64),
                        byte_width: 8,
                    });
                }
                Op::StoreQ { addr, .. } | Op::StorePair64 { addr, .. } => {
                    let (an, at) = lookup(&env, *addr)?;
                    stores.push(RecordedStore {
                        reach: reach_name.clone(),
                        addr: smt_coerce_to(an, at, ParamTy::I64),
                        byte_width: 16,
                    });
                }
                Op::StorePairQ { addr, .. } => {
                    let (an, at) = lookup(&env, *addr)?;
                    stores.push(RecordedStore {
                        reach: reach_name.clone(),
                        addr: smt_coerce_to(an, at, ParamTy::I64),
                        byte_width: 32,
                    });
                }
                Op::StoreVecN { q, addr, vals } => {
                    let (an, at) = lookup(&env, *addr)?;
                    let step = if *q { 16u64 } else { 8u64 };
                    stores.push(RecordedStore {
                        reach: reach_name.clone(),
                        addr: smt_coerce_to(an, at, ParamTy::I64),
                        byte_width: (vals.len() as u64) * step,
                    });
                }
                _ => bail!("unsupported op in loop SMT encoding"),
            }
        }

        let mut emit_edge = |edge_cond: String, tgt: usize, dbs: &[usize]| -> Result<()> {
            if tgt != meta.header && !meta.body_set.contains(&tgt) {
                return Ok(());
            }
            let tparams = &ir.blocks[tgt].params;
            let mut e_args = Vec::with_capacity(dbs.len());
            for (ci, &db) in dbs.iter().enumerate() {
                let (n, t) = lookup(&env, db)?;
                let tty = tparams.get(ci).copied().unwrap_or(t);
                e_args.push(smt_coerce_to(n, t, tty));
            }
            let full_cond = if reach_name == "true" {
                edge_cond
            } else if edge_cond == "true" {
                reach_name.clone()
            } else {
                format!("(and {} {})", reach_name, edge_cond)
            };
            let edge = IncomingEdge {
                cond: full_cond,
                args: e_args,
            };
            if tgt == meta.header {
                back_edges.push(edge);
            } else {
                incoming.entry(tgt).or_default().push(edge);
            }
            Ok(())
        };

        match &blk.term {
            Term::Jump { target, args } => {
                emit_edge("true".to_string(), *target, args)?;
            }
            Term::CondBr {
                cond,
                t_bid,
                t_args,
                f_bid,
                f_args,
            } => {
                let cname = format!("c_b{}", bi);
                let fused = match *cond {
                    Cond::Flags(cc, db) => env
                        .len()
                        .checked_sub(1 + db)
                        .and_then(|idx| flag_origins.get(&idx))
                        .and_then(|fo| match fo {
                            FlagOrigin::Sub(_w, x, y) => match cc {
                                CondCode::EQ => Some(format!("(= {} {})", x, y)),
                                CondCode::NE => Some(format!("(distinct {} {})", x, y)),
                                CondCode::CS => Some(format!("(bvuge {} {})", x, y)),
                                CondCode::CC => Some(format!("(bvult {} {})", x, y)),
                                CondCode::HI => Some(format!("(bvugt {} {})", x, y)),
                                CondCode::LS => Some(format!("(bvule {} {})", x, y)),
                                CondCode::GE => Some(format!("(bvsge {} {})", x, y)),
                                CondCode::LT => Some(format!("(bvslt {} {})", x, y)),
                                CondCode::GT => Some(format!("(bvsgt {} {})", x, y)),
                                CondCode::LE => Some(format!("(bvsle {} {})", x, y)),
                                CondCode::AL | CondCode::NV => Some("true".to_string()),
                                _ => None,
                            },
                            FlagOrigin::And(w, x, y) => {
                                let z = smt_bv_hex(0, *w);
                                match cc {
                                    CondCode::EQ => Some(format!("(= (bvand {} {}) {})", x, y, z)),
                                    CondCode::NE => {
                                        Some(format!("(distinct (bvand {} {}) {})", x, y, z))
                                    }
                                    _ => None,
                                }
                            }
                        }),
                    _ => None,
                };
                let cexpr = match fused {
                    Some(e) => e,
                    None => smt_cond(cond, &env)?,
                };
                writeln!(body_defs, "(define-fun {} () Bool {})", cname, cexpr).unwrap();
                emit_edge(cname.clone(), *t_bid, t_args)?;
                emit_edge(format!("(not {})", cname), *f_bid, f_args)?;
            }
            Term::Switch { scrut, cases } => {
                let (sn, st) = lookup(&env, *scrut)?;
                let se = smt_coerce_to(sn, st, ParamTy::I64);
                for (val, tgt, cargs) in cases {
                    emit_edge(format!("(= {} {})", se, smt_bv_hex(*val, 64)), *tgt, cargs)?;
                }
            }
            Term::Ret(_) | Term::Unreachable => {}
            Term::TailCall { .. }
            | Term::CallNoRet { .. }
            | Term::TailCallIndirect { .. } => {
                bail!("tail call inside loop body");
            }
        }
    }

    if back_edges.is_empty() {
        bail!("no back-edges encoded for loop header {}", meta.header);
    }

    let mut smt = String::new();
    writeln!(smt, "(set-option :produce-models false)").unwrap();
    // Omit `(set-logic QF_BV)` so Z3 uses its fast incremental default solver with
    // learned-clause reuse across `check-sat-assuming`.
    if uses_sym {
        writeln!(smt, "(declare-fun sym_addr ((_ BitVec 64)) (_ BitVec 64))").unwrap();
    }
    if uses_alloca {
        writeln!(smt, "(declare-fun alloca_addr ((_ BitVec 64)) (_ BitVec 64))").unwrap();
    }

    for (pi, &ty) in meta.param_tys.iter().enumerate() {
        writeln!(smt, "(declare-const s0_{} {})", pi, smt_sort(ty)).unwrap();
        writeln!(smt, "(declare-const s_{} {})", pi, smt_sort(ty)).unwrap();
    }
    smt.push_str(&fresh_decls);
    smt.push_str(&body_defs);

    let guard_expr = if back_edges.len() == 1 {
        back_edges[0].cond.clone()
    } else {
        let parts: Vec<&str> = back_edges.iter().map(|e| e.cond.as_str()).collect();
        format!("(or {})", parts.join(" "))
    };
    writeln!(smt, "(define-fun loop_guard () Bool {})", guard_expr).unwrap();

    for (pi, &ty) in meta.param_tys.iter().enumerate() {
        let mut expr = back_edges.last().unwrap().args[pi].clone();
        for e in back_edges[..back_edges.len() - 1].iter().rev() {
            expr = format!("(ite {} {} {})", e.cond, e.args[pi], expr);
        }
        writeln!(smt, "(define-fun s1_{} () {} {})", pi, smt_sort(ty), expr).unwrap();
    }

    writeln!(smt, "(assert loop_guard)").unwrap();
    Ok((smt, stores))
}

/// Interactive single-process Z3 session using `check-sat-assuming` for zero-reset incremental
/// Houdini queries with learned-clause reuse.
struct Z3Session {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
    next_tag: usize,
}

impl Z3Session {
    fn start(preamble: &str) -> Result<Self> {
        let mut child = Command::new("z3")
            .args(["-smt2", "-T:2", "-in"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()?;
        let mut stdin = child
            .stdin
            .take()
            .ok_or_else(|| anyhow::anyhow!("failed to open z3 stdin"))?;
        let stdout = child
            .stdout
            .take()
            .ok_or_else(|| anyhow::anyhow!("failed to open z3 stdout"))?;
        stdin.write_all(preamble.as_bytes())?;
        stdin.flush()?;
        Ok(Self {
            child,
            stdin,
            stdout: BufReader::new(stdout),
            next_tag: 0,
        })
    }

    fn send(&mut self, script: &str) -> Result<()> {
        self.stdin.write_all(script.as_bytes())?;
        Ok(())
    }

    fn check_assuming_single(&mut self, assumptions: &[String]) -> Result<bool> {
        writeln!(self.stdin, "(check-sat-assuming ({}))", assumptions.join(" "))?;
        self.stdin.flush()?;
        let mut line = String::new();
        let n = self.stdout.read_line(&mut line)?;
        if n == 0 {
            bail!("unexpected EOF from z3");
        }
        Ok(line.trim() == "unsat")
    }

    fn check_assuming_batch(
        &mut self,
        base_assumptions: &[String],
        goal_lits: &[String],
    ) -> Result<Vec<bool>> {
        if goal_lits.is_empty() {
            return Ok(Vec::new());
        }
        let base_str = base_assumptions.join(" ");
        let mut batch = String::with_capacity(goal_lits.len() * (base_str.len() + 36));
        for g in goal_lits {
            if base_str.is_empty() {
                writeln!(batch, "(check-sat-assuming ({}))", g).unwrap();
            } else {
                writeln!(batch, "(check-sat-assuming ({} {}))", base_str, g).unwrap();
            }
        }
        self.stdin.write_all(batch.as_bytes())?;
        self.stdin.flush()?;

        let mut results = Vec::with_capacity(goal_lits.len());
        let mut line = String::new();
        for _ in 0..goal_lits.len() {
            line.clear();
            let n = self.stdout.read_line(&mut line)?;
            if n == 0 {
                bail!("unexpected EOF from z3");
            }
            results.push(line.trim() == "unsat");
        }
        Ok(results)
    }

    fn finish(mut self) {
        let _ = self.stdin.write_all(b"(exit)\n");
        let _ = self.stdin.flush();
        drop(self.stdin);
        let _ = self.child.wait();
    }
}

/// Build unsigned non-overflow assumptions (`a_nowrap`) for monotonic/bounded induction variables.
/// Contains NO inter-pointer ordering assumptions so `UpperBound` can never be proved spuriously.
fn build_no_wrap_conj(meta: &LoopMeta, cands: &[CandidateEntry]) -> String {
    let mut clauses: Vec<String> = Vec::new();
    let mut bounded_vars: BTreeSet<usize> = BTreeSet::new();
    for ce in cands {
        match ce.inv.kind {
            CandidateKind::MonotonicNonDec { param_idx }
            | CandidateKind::UpperBound { param_idx, .. } => {
                if is_int_param(meta.param_tys[param_idx]) {
                    bounded_vars.insert(param_idx);
                }
            }
            _ => {}
        }
    }
    for i in bounded_vars {
        let sc = smt_param_u64("s", i, meta.param_tys[i]);
        let s0 = smt_param_u64("s0", i, meta.param_tys[i]);
        clauses.push(format!("(bvult {} #x0001000000000000)", sc));
        clauses.push(format!("(bvult {} #x0001000000000000)", s0));
    }
    if clauses.is_empty() {
        "true".to_string()
    } else if clauses.len() == 1 {
        clauses.pop().unwrap()
    } else {
        format!("(and {})", clauses.join(" "))
    }
}

/// Build separation-logic region disjointness assumptions (`a_disj`) strictly for checking
/// `UnchangedStructField` candidates across distinct pointer parameters.
///
/// Assigns each distinct root pointer parameter a distinct 36-bit base prefix (`bits 63..28`)
/// while leaving all low 28 bits completely symbolic, enabling sub-millisecond unit propagation
/// in Z3 for cross-pointer store disjointness while keeping same-pointer aliasing exact.
fn build_ptr_disjoint_conj(meta: &LoopMeta) -> String {
    let mut clauses: Vec<String> = Vec::new();
    let mut root_to_tag: BTreeMap<usize, u64> = BTreeMap::new();
    let mut next_tag: u64 = 1;

    for i in 0..meta.param_tys.len() {
        if !is_int_param(meta.param_tys[i])
            || !(meta.param_derefed[i] || meta.param_structs.contains_key(&i))
        {
            continue;
        }
        let tag = if let Some(root) = meta.root_entry_param[i] {
            *root_to_tag.entry(root).or_insert_with(|| {
                let t = next_tag;
                next_tag += 1;
                t
            })
        } else {
            let t = next_tag;
            next_tag += 1;
            t
        };
        let prefix_hex = format!("#x{:08x}0", tag as u32);
        let s0 = smt_param_u64("s0", i, meta.param_tys[i]);
        let sc = smt_param_u64("s", i, meta.param_tys[i]);
        clauses.push(format!("(= ((_ extract 63 28) {}) {})", s0, prefix_hex));
        clauses.push(format!("(= ((_ extract 63 28) {}) {})", sc, prefix_hex));
    }

    if clauses.is_empty() {
        "true".to_string()
    } else if clauses.len() == 1 {
        clauses.pop().unwrap()
    } else {
        format!("(and {})", clauses.join(" "))
    }
}

fn run_houdini_rounds(
    session: &mut Z3Session,
    fixed_assumptions: &[String],
    active_cands: &mut Vec<usize>,
    active_aux: &mut Vec<usize>,
    extra_goal_lit: Option<&str>,
    extra_goal_ok: &mut bool,
    rounds_out: &mut usize,
) -> Result<()> {
    const MAX_ROUNDS: usize = 16;
    for _ in 0..MAX_ROUNDS {
        if active_cands.is_empty() && active_aux.is_empty() {
            break;
        }
        *rounds_out += 1;

        let mut base_assumps: Vec<String> =
            Vec::with_capacity(fixed_assumptions.len() + active_cands.len() + active_aux.len());
        base_assumps.extend(fixed_assumptions.iter().cloned());
        for &ci in active_cands.iter() {
            base_assumps.push(format!("a_c{}", ci));
        }
        for &ai in active_aux.iter() {
            base_assumps.push(format!("a_x{}", ai));
        }

        let mut goal_lits: Vec<String> =
            Vec::with_capacity(active_cands.len() + active_aux.len() + 1);
        for &ci in active_cands.iter() {
            goal_lits.push(format!("g_c{}", ci));
        }
        for &ai in active_aux.iter() {
            goal_lits.push(format!("g_x{}", ai));
        }

        // Fast-path: test disjunction of all active negated goals (+ optional primary measure)
        // in one single incremental `check-sat-assuming` call.
        let try_with_extra = extra_goal_lit.is_some() && !*extra_goal_ok;
        if goal_lits.len() > 1 || try_with_extra {
            let tag = session.next_tag;
            session.next_tag += 1;
            let all_lit = format!("g_all_{}", tag);
            let mut disj = goal_lits.clone();
            if let Some(eg) = extra_goal_lit.filter(|_| !*extra_goal_ok) {
                disj.push(eg.to_string());
            }
            let decl = format!(
                "(declare-const {} Bool)\n(assert (=> {} (or {})))\n",
                all_lit,
                all_lit,
                disj.join(" ")
            );
            session.send(&decl)?;
            let mut fast_assumps = base_assumps.clone();
            fast_assumps.push(all_lit);
            if session.check_assuming_single(&fast_assumps)? {
                if try_with_extra {
                    *extra_goal_ok = true;
                }
                break;
            }
        }

        let ok = session.check_assuming_batch(&base_assumps, &goal_lits)?;

        let n_c = active_cands.len();
        let mut next_cands = Vec::with_capacity(n_c);
        for (pos, &ci) in active_cands.iter().enumerate() {
            if ok[pos] {
                next_cands.push(ci);
            }
        }
        let mut next_aux = Vec::with_capacity(active_aux.len());
        for (pos, &ai) in active_aux.iter().enumerate() {
            if ok[n_c + pos] {
                next_aux.push(ai);
            }
        }

        let changed = next_cands.len() != active_cands.len() || next_aux.len() != active_aux.len();
        *active_cands = next_cands;
        *active_aux = next_aux;
        if !changed {
            break;
        }
    }
    Ok(())
}

/// Run the two-phase incremental Z3 Houdini fixed-point pre-filter on a single natural loop.
///
/// Phase 1 filters modular candidates unconditionally over exact `BitVec` semantics
/// (`requires_no_wrap = false`). Phase 2 activates unsigned non-overflow (`a_nowrap`) for
/// monotonic/bound candidates and pointer-region separation (`a_disj`) for cross-pointer
/// struct-field candidates (`requires_no_wrap = true`) inside the same `z3` process.
fn houdini_z3_filter(
    ir: &IrFn,
    meta: &LoopMeta,
    mut cands: Vec<CandidateEntry>,
    aux: Vec<AuxPredicate>,
    measures: Vec<MeasureCandidate>,
    use_z3: bool,
) -> (Vec<SynthesizedInvariant>, Option<SynthesizedMeasure>, u64, usize) {
    let fallback = |cands: Vec<CandidateEntry>, measures: Vec<MeasureCandidate>| {
        let invs: Vec<SynthesizedInvariant> = cands.into_iter().map(|c| c.inv).collect();
        let meas = measures.into_iter().next().map(|m| SynthesizedMeasure {
            lean_expr: m.lean_expr,
            smt_expr: m.smt_cur,
            z3_verified: false,
        });
        (invs, meas, 0u64, 0usize)
    };

    if !use_z3 || (cands.is_empty() && measures.is_empty()) {
        return fallback(cands, measures);
    }

    let Ok((mut preamble, stores)) = encode_loop_step_smt2(ir, meta) else {
        return fallback(cands, measures);
    };

    // Lower `UnchangedStructField` candidates to pure QF_BV store-disjointness goals.
    for ce in &mut cands {
        if let CandidateKind::UnchangedStructField {
            base_param_idx,
            byte_offset,
            byte_width,
            ..
        } = ce.inv.kind
        {
            let base_ty = meta.param_tys[base_param_idx];
            let step_goal =
                smt_field_preserved_step(base_param_idx, base_ty, byte_offset, byte_width, &stores);
            ce.smt_cur = "true".to_string();
            ce.smt_next = step_goal.clone();
            ce.inv.smt_expr = step_goal;
        }
    }

    // Declare assumption/goal activation literals up front so Z3 reuses learned clauses.
    for (ci, ce) in cands.iter().enumerate() {
        writeln!(preamble, "(declare-const a_c{} Bool)", ci).unwrap();
        if ce.smt_cur != "true" {
            writeln!(preamble, "(assert (=> a_c{} {}))", ci, ce.smt_cur).unwrap();
        }
        writeln!(preamble, "(declare-const g_c{} Bool)", ci).unwrap();
        writeln!(preamble, "(assert (=> g_c{} (not {})))", ci, ce.smt_next).unwrap();
    }
    for (ai, ax) in aux.iter().enumerate() {
        writeln!(preamble, "(declare-const a_x{} Bool)", ai).unwrap();
        writeln!(preamble, "(assert (=> a_x{} {}))", ai, ax.smt_cur).unwrap();
        writeln!(preamble, "(declare-const g_x{} Bool)", ai).unwrap();
        writeln!(preamble, "(assert (=> g_x{} (not {})))", ai, ax.smt_next).unwrap();
    }
    for (mi, m) in measures.iter().enumerate() {
        writeln!(preamble, "(declare-const g_m{} Bool)", mi).unwrap();
        writeln!(
            preamble,
            "(assert (=> g_m{} (not (bvult {} {}))))",
            mi, m.smt_next, m.smt_cur
        )
        .unwrap();
    }
    let nowrap_conj = build_no_wrap_conj(meta, &cands);
    writeln!(preamble, "(declare-const a_nowrap Bool)").unwrap();
    writeln!(preamble, "(assert (=> a_nowrap {}))", nowrap_conj).unwrap();
    let disj_conj = build_ptr_disjoint_conj(meta);
    writeln!(preamble, "(declare-const a_disj Bool)").unwrap();
    writeln!(preamble, "(assert (=> a_disj {}))", disj_conj).unwrap();

    // Detect whether a struct-field candidate can hold unconditionally in Phase 1
    // (no stores, or every store base matches the same struct base param `s_{base}`)
    // versus needing cross-pointer separation (`a_disj`) in Phase 2b.
    let field_needs_disj = |base_idx: usize| -> bool {
        if stores.is_empty() {
            return false;
        }
        let base_tok = format!("s_{}", base_idx);
        !stores.iter().all(|st| st.addr == base_tok)
    };

    let t0 = Instant::now();
    let Ok(mut session) = Z3Session::start(&preamble) else {
        return fallback(cands, measures);
    };

    let mut total_rounds = 0usize;

    // Phase 1: Unconditional Houdini on modular candidates (+ same-struct field preservation).
    let mut p1_cands: Vec<usize> = (0..cands.len())
        .filter(|&i| match cands[i].inv.kind {
            CandidateKind::MonotonicNonDec { .. } | CandidateKind::UpperBound { .. } => false,
            CandidateKind::UnchangedStructField { base_param_idx, .. } => {
                !field_needs_disj(base_param_idx)
            }
            _ => true,
        })
        .collect();
    let mut p1_aux: Vec<usize> = (0..aux.len()).collect();

    let first_meas_lit = if measures.is_empty() { None } else { Some("g_m0") };
    let mut first_meas_ok = false;

    if run_houdini_rounds(
        &mut session,
        &[],
        &mut p1_cands,
        &mut p1_aux,
        first_meas_lit,
        &mut first_meas_ok,
        &mut total_rounds,
    )
    .is_err()
    {
        session.finish();
        return fallback(cands, measures);
    }

    let p1_set: BTreeSet<usize> = p1_cands.iter().copied().collect();
    // Lightweight Phase-1 assumptions (omitting `AffineStep` `bvmul` equations that Phase 2
    // monotonicity/measure checks do not need, avoiding redundant multiplier bit-blasting).
    let mut p1_light: Vec<String> = Vec::with_capacity(p1_cands.len() + p1_aux.len());
    for &ci in &p1_cands {
        if !matches!(cands[ci].inv.kind, CandidateKind::AffineStep { .. }) {
            p1_light.push(format!("a_c{}", ci));
        }
    }
    for &ai in &p1_aux {
        p1_light.push(format!("a_x{}", ai));
    }

    let mut best_measure: Option<SynthesizedMeasure> = if first_meas_ok {
        Some(SynthesizedMeasure {
            lean_expr: measures[0].lean_expr.clone(),
            smt_expr: measures[0].smt_cur.clone(),
            z3_verified: true,
        })
    } else {
        None
    };

    if best_measure.is_none() && !measures.is_empty() {
        let meas_lits: Vec<String> = (0..measures.len()).map(|mi| format!("g_m{}", mi)).collect();
        if let Ok(ok) = session.check_assuming_batch(&p1_light, &meas_lits) {
            for (mi, &passed) in ok.iter().enumerate() {
                if passed {
                    best_measure = Some(SynthesizedMeasure {
                        lean_expr: measures[mi].lean_expr.clone(),
                        smt_expr: measures[mi].smt_cur.clone(),
                        z3_verified: true,
                    });
                    break;
                }
            }
        }
    }

    // Phase 2a: Non-struct wrap-sensitive candidates under `a_nowrap` + lightweight Phase-1 context.
    let mut p2_cands: Vec<usize> = (0..cands.len())
        .filter(|i| {
            !p1_set.contains(i)
                && matches!(
                    cands[*i].inv.kind,
                    CandidateKind::MonotonicNonDec { .. }
                        | CandidateKind::MonotonicNonInc { .. }
                        | CandidateKind::UpperBound { .. }
                )
        })
        .collect();
    let mut p2_aux: Vec<usize> = (0..aux.len())
        .filter(|i| !p1_aux.contains(i))
        .collect();

    if !p2_cands.is_empty() || best_measure.is_none() {
        let mut p2_fixed = p1_light.clone();
        p2_fixed.push("a_nowrap".to_string());
        if !p2_cands.is_empty() {
            let mut ignored = true;
            if run_houdini_rounds(
                &mut session,
                &p2_fixed,
                &mut p2_cands,
                &mut p2_aux,
                None,
                &mut ignored,
                &mut total_rounds,
            )
            .is_err()
            {
                p2_cands.clear();
            }
        }
        if best_measure.is_none() && !measures.is_empty() {
            let mut m_assumps = p2_fixed;
            for &ci in &p2_cands {
                m_assumps.push(format!("a_c{}", ci));
            }
            for &ai in &p2_aux {
                m_assumps.push(format!("a_x{}", ai));
            }
            let meas_lits: Vec<String> =
                (0..measures.len()).map(|mi| format!("g_m{}", mi)).collect();
            if let Ok(ok) = session.check_assuming_batch(&m_assumps, &meas_lits) {
                for (mi, &passed) in ok.iter().enumerate() {
                    if passed {
                        best_measure = Some(SynthesizedMeasure {
                            lean_expr: measures[mi].lean_expr.clone(),
                            smt_expr: measures[mi].smt_cur.clone(),
                            z3_verified: true,
                        });
                        break;
                    }
                }
            }
        }
    }

    // Phase 2b: Cross-pointer `UnchangedStructField` candidates under `a_disj` (strictly
    // isolated from `UpperBound` checks).
    let mut p2_fields: Vec<usize> = (0..cands.len())
        .filter(|i| {
            !p1_set.contains(i)
                && matches!(cands[*i].inv.kind, CandidateKind::UnchangedStructField { .. })
        })
        .collect();
    if !p2_fields.is_empty() {
        let mut disj_fixed: Vec<String> = Vec::new();
        for &ci in &p1_cands {
            if matches!(cands[ci].inv.kind, CandidateKind::UnchangedVar { .. }) {
                disj_fixed.push(format!("a_c{}", ci));
            }
        }
        disj_fixed.push("a_disj".to_string());
        let mut no_aux: Vec<usize> = Vec::new();
        let mut ignored = true;
        if run_houdini_rounds(
            &mut session,
            &disj_fixed,
            &mut p2_fields,
            &mut no_aux,
            None,
            &mut ignored,
            &mut total_rounds,
        )
        .is_err()
        {
            p2_fields.clear();
        }
        p2_cands.extend(p2_fields);
    }

    session.finish();
    let elapsed_ms = t0.elapsed().as_millis() as u64;

    let p2_set: BTreeSet<usize> = p2_cands.iter().copied().collect();
    let mut surviving = Vec::with_capacity(p1_set.len() + p2_set.len());
    for (idx, mut ce) in cands.into_iter().enumerate() {
        if p1_set.contains(&idx) {
            ce.inv.provenance = InvariantProvenance::Z3Inductive;
            ce.inv.requires_no_wrap = false;
            surviving.push(ce.inv);
        } else if p2_set.contains(&idx) {
            ce.inv.provenance = InvariantProvenance::Z3Inductive;
            ce.inv.requires_no_wrap = true;
            surviving.push(ce.inv);
        }
    }

    if best_measure.is_none() {
        best_measure = measures.into_iter().next().map(|m| SynthesizedMeasure {
            lean_expr: m.lean_expr,
            smt_expr: m.smt_cur,
            z3_verified: false,
        });
    }

    (surviving, best_measure, elapsed_ms, total_rounds)
}

// ---------------------------------------------------------------------------
// Main Entry Point & Formatters
// ---------------------------------------------------------------------------

/// Synthesize loop invariants and termination measures for every natural loop in `ir`.
pub fn synthesize_fn_invariants(ir: &IrFn, opts: &SynthOptions<'_>) -> FnSynthReport {
    let (_dom, forest) = detect_natural_loop_forest(ir);
    if forest.is_empty() {
        return FnSynthReport {
            fn_name: opts.fn_name.to_string(),
            loops: Vec::new(),
        };
    }

    let cls = classify_entry_params(ir, opts);
    let metas: Vec<LoopMeta> = forest
        .iter()
        .map(|node| build_loop_meta(ir, node, opts, &cls))
        .collect();

    let all_traces = mine_loop_traces(ir, &metas, &cls, opts);

    let mut loops = Vec::with_capacity(metas.len());
    for (li, meta) in metas.iter().enumerate() {
        let traces = &all_traces[li];
        let traces_collected = traces.len();
        let iterations_observed: usize = traces
            .iter()
            .map(|t| t.states.len().saturating_sub(1))
            .sum();

        let (cands, aux, measures) = mine_candidates(meta, traces);
        let candidates_mined = cands.len();
        let (invariants, measure, z3_elapsed_ms, houdini_rounds) =
            houdini_z3_filter(ir, meta, cands, aux, measures, opts.use_z3);

        loops.push(LoopSynthResult {
            header_block: meta.header,
            loop_blocks: meta.loop_blocks.clone(),
            state_var_names: meta.state_var_names.clone(),
            traces_collected,
            iterations_observed,
            candidates_mined,
            invariants,
            measure,
            z3_elapsed_ms,
            houdini_rounds,
        });
    }

    FnSynthReport {
        fn_name: opts.fn_name.to_string(),
        loops,
    }
}

/// Format a synthesis report as concise Markdown suitable for proof-skeleton comments or logs.
pub fn format_synth_markdown(report: &FnSynthReport) -> String {
    let mut out = String::new();
    writeln!(out, "# Loop Invariant Synthesis Report: `{}`\n", report.fn_name).unwrap();
    if report.loops.is_empty() {
        writeln!(out, "_No natural loops detected._").unwrap();
        return out;
    }
    for (idx, lp) in report.loops.iter().enumerate() {
        writeln!(
            out,
            "## Loop {} (header `b{}`, blocks `{:?}`)",
            idx, lp.header_block, lp.loop_blocks
        )
        .unwrap();
        writeln!(
            out,
            "- State vars: `{}`",
            lp.state_var_names.join(", ")
        )
        .unwrap();
        writeln!(
            out,
            "- Traces: {} ({} iterations observed) | Candidates mined: {} | Surviving: {} | Z3: {} ms ({} Houdini rounds)",
            lp.traces_collected,
            lp.iterations_observed,
            lp.candidates_mined,
            lp.invariants.len(),
            lp.z3_elapsed_ms,
            lp.houdini_rounds
        )
        .unwrap();
        if let Some(m) = &lp.measure {
            let tag = if m.z3_verified { "Z3-verified" } else { "trace-only" };
            writeln!(out, "- Termination measure (`{}`): `{}`", tag, m.lean_expr).unwrap();
        }
        if lp.invariants.is_empty() {
            writeln!(out, "- Invariants: _(none)_").unwrap();
        } else {
            writeln!(out, "- Invariants:").unwrap();
            for inv in &lp.invariants {
                let prov = match inv.provenance {
                    InvariantProvenance::Z3Inductive => "Z3-inductive",
                    InvariantProvenance::TraceOnly => "trace-only",
                };
                let wrap = if inv.requires_no_wrap { ", no-wrap" } else { "" };
                writeln!(out, "  - `{}` ({}{})", inv.lean_prop, prov, wrap).unwrap();
            }
        }
        writeln!(out).unwrap();
    }
    out
}

/// Format a synthesis report as pretty-printed JSON.
pub fn format_synth_json(report: &FnSynthReport) -> String {
    serde_json::to_string_pretty(report).unwrap_or_else(|_| "{}".to_string())
}

// ---------------------------------------------------------------------------
// Unit Tests (Real Compiled C Loops + Bogus Candidate Refutation)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::atoms::{AtomBytesSource, parse_atoms_str};
    use crate::dwarf_hints::load_dwarf_hints;
    use crate::fn_lift::{
        IndirectSigs, build_fn_mach_cfg, compute_fn_hints_with_masks, infer_frame_layout_with_dwarf, lift_fn,
    };
    use crate::lift::BasicBlock;
    use std::fs;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static SCRATCH_COUNTER: AtomicUsize = AtomicUsize::new(0);

    fn has_z3() -> bool {
        Command::new("z3")
            .arg("--version")
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status()
            .is_ok_and(|s| s.success())
    }

    fn assert_no_forbidden_lean_tokens(report: &FnSynthReport) {
        let md = format_synth_markdown(report);
        for tok in ["bv_decide", "bv_oracle", "sorry", "axiom "] {
            assert!(
                !md.contains(tok),
                "synthesized output must never contain `{}`:\n{}",
                tok,
                md
            );
        }
    }

    /// Compile C source with `clang --target=aarch64-linux-musl -O2 -g -c` and lift the requested
    /// functions via `rust-obj2lean` + `fn_lift`, returning `(IrFn, DwarfHints)` for each function.
    fn compile_and_lift_c(
        c_src: &str,
        fn_specs: &[(&str, &[u8], &[u8])],
    ) -> Option<Vec<(String, IrFn, DwarfHints)>> {
        let id = SCRATCH_COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "arm64_decompile_inv_synth_{}_{}",
            std::process::id(),
            id
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();

        let c_path = dir.join("loops.c");
        let o_path = dir.join("loops.o");
        fs::write(&c_path, c_src).unwrap();

        let compiled = crate::test_compile_aarch64_c(
            &c_path,
            &o_path,
            &[
                "-O2",
                "-g",
                "-fno-vectorize",
                "-fno-slp-vectorize",
                "-fno-unroll-loops",
                "-ffunction-sections",
                "-fdata-sections",
            ],
        );
        if !compiled {
            let _ = fs::remove_dir_all(&dir);
            return None;
        }

        let elf_bytes = fs::read(&o_path).unwrap();
        let obj = rust_obj2lean::trusted_extractor::parse_c_object("loops.o", elf_bytes)
            .expect("parse_c_object");
        let bundle = rust_obj2lean::untrusted_atoms::extract::extract_atoms_from_objects(
            &[obj],
            &rust_obj2lean::untrusted_atoms::extract::ExtractOptions::default(),
        )
        .expect("extract_atoms_from_objects");
        let emit_opts = rust_obj2lean::untrusted_atoms::emit::EmitAtomsOptions {
            namespace: Some("InvSynthTest".to_string()),
            ..Default::default()
        };
        let emitted = rust_obj2lean::untrusted_atoms::emit::emit_atoms_module(&emit_opts, &bundle);
        let atoms = parse_atoms_str(&emitted.lean_src).expect("parse_atoms_str");
        let no_indirect = IndirectSigs::default();
        let mut results = Vec::with_capacity(fn_specs.len());

        for &(name, entry_args, ret_regs) in fn_specs {
            let atom = atoms
                .iter()
                .find(|a| a.debug_name == name || a.ident == name)
                .unwrap_or_else(|| panic!("atom `{}` not found", name));
            let bytes = match &atom.bytes {
                AtomBytesSource::Inline(b) => b.clone(),
                AtomBytesSource::BinSlice { .. } => panic!("unexpected bin slice"),
            };
            let mut mach = build_fn_mach_cfg(&bytes, &atom.relocs, &[], &no_indirect)
                .unwrap_or_else(|e| panic!("build_fn_mach_cfg failed for {}: {}", name, e));
            let layout = infer_frame_layout_with_dwarf(&mach, 0, &[], &[])
                .unwrap_or_else(|e| panic!("infer_frame_layout failed for {}: {}", name, e));
            let hints = compute_fn_hints_with_masks(
                &mut mach, layout, entry_args, ret_regs,
            )
            .unwrap_or_else(|e| panic!("compute_fn_hints_with_masks failed for {}: {}", name, e));
            let ir = lift_fn(&mach, &hints)
                .unwrap_or_else(|e| panic!("lift_fn failed for {}: {}", name, e));
            let dwarf = load_dwarf_hints(&o_path, &[name], &[]).unwrap_or_default();
            results.push((name.to_string(), ir, dwarf));
        }

        let _ = fs::remove_dir_all(&dir);
        Some(results)
    }

    #[test]
    fn real_compiled_c_loops_mine_and_z3_houdini_verify() {
        let c_src = r#"
#include <stdint.h>

// 1. Read-only array sum loop
uint64_t sum_u64(const uint64_t *p, uint64_t n) {
    uint64_t acc = 0;
    for (uint64_t i = 0; i < n; ++i) {
        acc += p[i];
    }
    return acc;
}

// 2. In-place mutating array transform
void scale_inplace(uint64_t *dst, uint64_t n, uint64_t k) {
    for (uint64_t i = 0; i < n; ++i) {
        dst[i] = dst[i] * k;
    }
}

// 3. Two-pointer mutating copy loop
void copy_u64(uint64_t *dst, const uint64_t *src, uint64_t n) {
    for (uint64_t i = 0; i < n; ++i) {
        dst[i] = src[i];
    }
}

// 4a. Struct-preserving mutating loop (same struct: mutates sum, preserves tag)
struct Counter {
    uint64_t sum;
    uint64_t tag;
};

void accum_counter(struct Counter *ctr, const uint64_t *arr, uint64_t n) {
    for (uint64_t i = 0; i < n; ++i) {
        ctr->sum += arr[i];
    }
}

// 4b. Struct-preserving mutating loop (distinct header struct + mutated array)
struct Header {
    uint64_t scale;
    uint64_t tag;
};

void accum_with_hdr(const struct Header *hdr, uint64_t *arr, uint64_t n) {
    for (uint64_t i = 0; i < n; ++i) {
        arr[i] = arr[i] + hdr->scale;
    }
}
"#;

        let Some(lifted) = compile_and_lift_c(
            c_src,
            &[
                ("sum_u64", &[0, 1], &[0]),
                ("scale_inplace", &[0, 1, 2], &[]),
                ("copy_u64", &[0, 1, 2], &[]),
                ("accum_counter", &[0, 1, 2], &[]),
                ("accum_with_hdr", &[0, 1, 2], &[]),
            ],
        ) else {
            // Skip gracefully if `clang` is unavailable.
            return;
        };

        let z3_available = has_z3();

        // 1. Read-only array sum loop
        {
            let (name, ir, dwarf) = &lifted[0];
            let opts = SynthOptions {
                fn_name: name,
                dwarf_hints: Some(dwarf),
                param_names: &[],
                param_is_ptr: &[true, false],
                use_z3: z3_available,
                max_runs: 24,
                max_steps_per_run: 256,
            };
            let report = synthesize_fn_invariants(ir, &opts);
            assert_no_forbidden_lean_tokens(&report);
            eprintln!("{}", format_synth_markdown(&report));
            assert_eq!(report.loops.len(), 1, "sum_u64 should have 1 natural loop");
            let lp = &report.loops[0];
            assert!(lp.iterations_observed >= 20, "expected >= 20 iterations");
            assert!(lp.candidates_mined >= 2, "expected >= 2 mined candidates");
            if z3_available {
                assert!(
                    lp.z3_elapsed_ms < 250,
                    "expected fast Z3 Houdini for sum_u64, got {} ms",
                    lp.z3_elapsed_ms
                );
                assert!(
                    lp.invariants
                        .iter()
                        .all(|inv| inv.provenance == InvariantProvenance::Z3Inductive)
                );
                let has_structural = lp.invariants.iter().any(|inv| {
                    matches!(
                        inv.kind,
                        CandidateKind::AffineStep { stride: 8, .. }
                            | CandidateKind::StrideAligned { stride: 8, .. }
                            | CandidateKind::MonotonicNonInc { .. }
                            | CandidateKind::UpperBound { .. }
                    )
                });
                assert!(has_structural, "sum_u64 missing structural invariant: {:?}", lp.invariants);
                let meas = lp.measure.as_ref().expect("sum_u64 should synthesize a measure");
                assert!(meas.z3_verified, "sum_u64 measure should be Z3-verified: {:?}", meas);
            }
        }

        // 2. In-place mutating array transform
        {
            let (name, ir, dwarf) = &lifted[1];
            let opts = SynthOptions {
                fn_name: name,
                dwarf_hints: Some(dwarf),
                param_names: &[],
                param_is_ptr: &[true, false, false],
                use_z3: z3_available,
                max_runs: 24,
                max_steps_per_run: 256,
            };
            let report = synthesize_fn_invariants(ir, &opts);
            assert_no_forbidden_lean_tokens(&report);
            eprintln!("{}", format_synth_markdown(&report));
            assert_eq!(report.loops.len(), 1);
            let lp = &report.loops[0];
            assert!(lp.iterations_observed >= 20);
            if z3_available {
                assert!(lp.z3_elapsed_ms < 250);
                let has_unchanged_k = lp.invariants.iter().any(|inv| {
                    matches!(&inv.kind, CandidateKind::UnchangedVar { .. })
                        && inv.lean_prop.starts_with("k = ")
                });
                assert!(
                    has_unchanged_k,
                    "scale_inplace should synthesize unchanged multiplier `k = k_0`: {:?}",
                    lp.invariants
                );
                let has_stride_or_affine = lp.invariants.iter().any(|inv| {
                    matches!(
                        inv.kind,
                        CandidateKind::StrideAligned { stride: 8, .. }
                            | CandidateKind::AffineStep { stride: 8, .. }
                    )
                });
                assert!(has_stride_or_affine, "scale_inplace missing stride/affine invariant");
                let meas = lp.measure.as_ref().expect("scale_inplace needs measure");
                assert!(meas.z3_verified, "scale_inplace measure must be Z3-verified");
            }
        }

        // 3. Two-pointer mutating copy loop
        {
            let (name, ir, dwarf) = &lifted[2];
            let opts = SynthOptions {
                fn_name: name,
                dwarf_hints: Some(dwarf),
                param_names: &[],
                param_is_ptr: &[true, true, false],
                use_z3: z3_available,
                max_runs: 24,
                max_steps_per_run: 256,
            };
            let report = synthesize_fn_invariants(ir, &opts);
            assert_no_forbidden_lean_tokens(&report);
            eprintln!("{}", format_synth_markdown(&report));
            assert_eq!(report.loops.len(), 1);
            let lp = &report.loops[0];
            assert!(lp.iterations_observed >= 20);
            if z3_available {
                assert!(
                    lp.z3_elapsed_ms < 250,
                    "expected fast Z3 Houdini for copy_u64, got {} ms",
                    lp.z3_elapsed_ms
                );
                assert!(
                    !lp.invariants.iter().any(|inv| matches!(
                        inv.kind,
                        CandidateKind::UpperBound { .. }
                    )),
                    "copy_u64 must not synthesize spurious cross-pointer UpperBound: {:?}",
                    lp.invariants
                );
                let stride8_count = lp
                    .invariants
                    .iter()
                    .filter(|inv| matches!(inv.kind, CandidateKind::StrideAligned { stride: 8, .. }))
                    .count();
                let affine_count = lp
                    .invariants
                    .iter()
                    .filter(|inv| matches!(inv.kind, CandidateKind::AffineStep { .. }))
                    .count();
                assert!(
                    stride8_count >= 2 && affine_count >= 2,
                    "copy_u64 should synthesize both dst/src stride-8 and lockstep affine laws: {:?}",
                    lp.invariants
                );
                let meas = lp.measure.as_ref().expect("copy_u64 needs measure");
                assert!(meas.z3_verified, "copy_u64 measure must be Z3-verified");
            }
        }

        // 4a. Struct-preserving mutating loop (accum_counter: mutates ctr->sum, preserves ctr->tag)
        {
            let (name, ir, dwarf) = &lifted[3];
            let opts = SynthOptions {
                fn_name: name,
                dwarf_hints: Some(dwarf),
                param_names: &[],
                param_is_ptr: &[true, true, false],
                use_z3: z3_available,
                max_runs: 24,
                max_steps_per_run: 256,
            };
            let report = synthesize_fn_invariants(ir, &opts);
            assert_no_forbidden_lean_tokens(&report);
            eprintln!("{}", format_synth_markdown(&report));
            assert_eq!(report.loops.len(), 1);
            let lp = &report.loops[0];
            assert!(lp.iterations_observed >= 20);
            if z3_available {
                assert!(lp.z3_elapsed_ms < 250);
                let has_tag_preserved = lp.invariants.iter().any(|inv| {
                    matches!(
                        &inv.kind,
                        CandidateKind::UnchangedStructField {
                            struct_name,
                            field_name,
                            byte_offset: 8,
                            byte_width: 8,
                            ..
                        } if struct_name == "Counter" && field_name == "tag"
                    ) && inv.provenance == InvariantProvenance::Z3Inductive
                });
                assert!(
                    has_tag_preserved,
                    "accum_counter should Z3-verify unchanged struct field `Counter.tag`: {:?}",
                    lp.invariants
                );
                let has_mutated_sum = lp.invariants.iter().any(|inv| {
                    matches!(
                        &inv.kind,
                        CandidateKind::UnchangedStructField { field_name, .. } if field_name == "sum"
                    )
                });
                assert!(
                    !has_mutated_sum,
                    "mutated struct field `Counter.sum` must NOT be reported unchanged"
                );
                let meas = lp.measure.as_ref().expect("accum_counter needs measure");
                assert!(meas.z3_verified);
            }

            // JSON serialization round-trip check
            let json_str = format_synth_json(&report);
            let parsed: serde_json::Value = serde_json::from_str(&json_str).expect("valid JSON");
            assert_eq!(parsed["fn_name"], "accum_counter");
            assert_eq!(parsed["loops"].as_array().unwrap().len(), 1);
        }

        // 4b. Struct-preserving mutating loop (accum_with_hdr: disjoint Header struct + mutated array)
        {
            let (name, ir, dwarf) = &lifted[4];
            let opts = SynthOptions {
                fn_name: name,
                dwarf_hints: Some(dwarf),
                param_names: &[],
                param_is_ptr: &[true, true, false],
                use_z3: z3_available,
                max_runs: 24,
                max_steps_per_run: 256,
            };
            let report = synthesize_fn_invariants(ir, &opts);
            assert_no_forbidden_lean_tokens(&report);
            eprintln!("{}", format_synth_markdown(&report));
            assert_eq!(report.loops.len(), 1);
            let lp = &report.loops[0];
            assert!(lp.iterations_observed >= 20);
            if z3_available {
                assert!(lp.z3_elapsed_ms < 250);
                let meas = lp.measure.as_ref().expect("accum_with_hdr needs measure");
                assert!(meas.z3_verified);
            }
        }
    }

    #[test]
    fn houdini_explicitly_drops_bogus_non_inductive_candidates() {
        if !has_z3() {
            return;
        }
        // Synthetic guarded loop:
        //   b0 (preheader): if rem == 0 -> b2(acc) else -> b1(p, rem, acc, k)
        //   b1 (loop):
        //     val = load64(p)
        //     acc' = acc + val * k
        //     p' = p + 8
        //     rem' = rem - 1
        //     if rem' != 0 -> b1(p', rem', acc', k) else -> b2(acc')
        //   b2 (exit): ret(acc)
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64, ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64, ParamTy::I64],
                    ops: vec![],
                    term: Term::CondBr {
                        cond: Cond::EqZero64(2), // rem == 0
                        t_bid: 2,
                        t_args: vec![1], // acc
                        f_bid: 1,
                        f_args: vec![3, 2, 1, 0], // (p, rem, acc, k)
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64, ParamTy::I64],
                    ops: vec![
                        // env = [p(0), rem(1), acc(2), k(3)] -> len 4
                        Op::Load {
                            width: MemWidth::X64,
                            signed: false,
                            out64: true,
                            addr: 3, // p
                        }, // id 4 (val), len 5
                        Op::Pure(PureOp::Mul64, vec![0, 1]), // id 5 (val * k), len 6
                        Op::Pure(PureOp::Add64, vec![3, 0]), // id 6 (acc + val*k), len 7
                        Op::Pure(PureOp::Const64(8), vec![]), // id 7, len 8
                        Op::Pure(PureOp::Add64, vec![7, 0]), // id 8 (p + 8), len 9
                        Op::Pure(PureOp::Const64(1), vec![]), // id 9, len 10
                        Op::Pure(PureOp::Sub64, vec![8, 0]), // id 10 (rem - 1), len 11
                    ],
                    term: Term::CondBr {
                        cond: Cond::NeZero64(0), // rem' != 0
                        t_bid: 1,
                        t_args: vec![2, 0, 4, 7], // (p', rem', acc', k)
                        f_bid: 2,
                        f_args: vec![4], // acc'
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

        let (_dom, forest) = detect_natural_loop_forest(&ir);
        assert_eq!(forest.len(), 1);
        let pnames = vec![
            "p".to_string(),
            "rem".to_string(),
            "acc".to_string(),
            "k".to_string(),
        ];
        let opts = SynthOptions {
            fn_name: "bogus_filter_test",
            dwarf_hints: None,
            param_names: &pnames,
            param_is_ptr: &[true, false, false, false],
            use_z3: true,
            max_runs: 16,
            max_steps_per_run: 64,
        };
        let cls = classify_entry_params(&ir, &opts);
        let meta = build_loop_meta(&ir, &forest[0], &opts, &cls);
        let traces = mine_loop_traces(&ir, &[meta.clone()], &cls, &opts);
        let (mut cands, aux, measures) = mine_candidates(&meta, &traces[0]);

        // Inject THREE bogus non-inductive candidates that Houdini MUST refute and drop:
        // 1. Bogus UnchangedVar on `acc` (which changes every iteration)
        cands.push(CandidateEntry {
            inv: SynthesizedInvariant {
                kind: CandidateKind::UnchangedVar {
                    param_idx: 2,
                    init_expr_lean: "acc_0".to_string(),
                },
                lean_prop: "acc = acc_0".to_string(),
                smt_expr: "(= s_2 s0_2)".to_string(),
                provenance: InvariantProvenance::TraceOnly,
                requires_no_wrap: false,
            },
            smt_cur: "(= s_2 s0_2)".to_string(),
            smt_next: "(= s1_2 s0_2)".to_string(),
        });
        // 2. Bogus UpperBound `acc ≤ k` (acc is unbounded)
        cands.push(CandidateEntry {
            inv: SynthesizedInvariant {
                kind: CandidateKind::UpperBound {
                    param_idx: 2,
                    bound_param_idx: 3,
                    strict: false,
                },
                lean_prop: "acc ≤ k".to_string(),
                smt_expr: "(bvule s_2 s_3)".to_string(),
                provenance: InvariantProvenance::TraceOnly,
                requires_no_wrap: true,
            },
            smt_cur: "(bvule s_2 s_3)".to_string(),
            smt_next: "(bvule s1_2 s1_3)".to_string(),
        });
        // 3. Bogus StrideAligned `(p - p_0) % 16 = 0` (p steps by 8, not 16)
        cands.push(CandidateEntry {
            inv: SynthesizedInvariant {
                kind: CandidateKind::StrideAligned {
                    param_idx: 0,
                    stride: 16,
                },
                lean_prop: "(p - p_0) % 16#64 = 0#64".to_string(),
                smt_expr: "(= (bvand (bvsub s_0 s0_0) #x000000000000000f) #x0000000000000000)"
                    .to_string(),
                provenance: InvariantProvenance::TraceOnly,
                requires_no_wrap: false,
            },
            smt_cur: "(= (bvand (bvsub s_0 s0_0) #x000000000000000f) #x0000000000000000)"
                .to_string(),
            smt_next: "(= (bvand (bvsub s1_0 s0_0) #x000000000000000f) #x0000000000000000)"
                .to_string(),
        });

        let mined_plus_bogus = cands.len();
        let (surviving, meas, elapsed_ms, rounds) =
            houdini_z3_filter(&ir, &meta, cands, aux, measures, true);
        eprintln!(
            "bogus_filter_test: mined+bogus={}, surviving={}, rounds={}, z3={}ms",
            mined_plus_bogus,
            surviving.len(),
            rounds,
            elapsed_ms
        );
        for inv in &surviving {
            eprintln!("  kept: {} (no_wrap={})", inv.lean_prop, inv.requires_no_wrap);
        }

        // All 3 bogus candidates MUST have been dropped!
        assert!(
            !surviving.iter().any(|i| i.lean_prop == "acc = acc_0"),
            "Houdini failed to drop bogus `acc = acc_0`"
        );
        assert!(
            !surviving.iter().any(|i| i.lean_prop == "acc ≤ k"),
            "Houdini failed to drop bogus `acc ≤ k`"
        );
        assert!(
            !surviving
                .iter()
                .any(|i| matches!(i.kind, CandidateKind::StrideAligned { stride: 16, .. })),
            "Houdini failed to drop bogus stride-16 alignment"
        );

        // True inductive invariants MUST survive!
        assert!(
            surviving
                .iter()
                .any(|i| i.lean_prop == "k = k_0" && !i.requires_no_wrap),
            "Houdini must keep `k = k_0`"
        );
        assert!(
            surviving.iter().any(|i| {
                matches!(
                    i.kind,
                    CandidateKind::StrideAligned {
                        param_idx: 0,
                        stride: 8
                    }
                ) && !i.requires_no_wrap
            }),
            "Houdini must keep stride-8 alignment on `p`"
        );
        assert!(
            surviving.iter().any(|i| {
                matches!(
                    i.kind,
                    CandidateKind::AffineStep {
                        ptr_idx: 0,
                        counter_idx: 1,
                        stride: 8,
                        increasing: false
                    }
                ) && !i.requires_no_wrap
            }),
            "Houdini must keep `p + 8 * rem = p_0 + 8 * rem_0`"
        );
        let meas = meas.expect("should synthesize measure");
        assert_eq!(meas.lean_expr, "rem.toNat");
        assert!(meas.z3_verified);
        assert!(elapsed_ms < 500, "unexpectedly slow Z3: {} ms", elapsed_ms);
    }

    #[test]
    fn graceful_fallback_when_z3_disabled_or_loop_has_opaque_call() {
        // Loop containing an external call -> TraceOnly fallback without panic.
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
                            ret_count: 1,
                            vret_count: 0,
                        },
                        Op::Pure(PureOp::Const64(1), vec![]),
                        Op::Pure(PureOp::Sub64, vec![2, 0]),
                    ],
                    term: Term::CondBr {
                        cond: Cond::NeZero64(0),
                        t_bid: 0,
                        t_args: vec![0],
                        f_bid: 1,
                        f_args: vec![2],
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
        let opts = SynthOptions::new("opaque_loop");
        let report = synthesize_fn_invariants(&ir, &opts);
        assert_eq!(report.loops.len(), 1);
        assert_eq!(report.loops[0].z3_elapsed_ms, 0);
        assert_eq!(report.loops[0].houdini_rounds, 0);
    }
}
