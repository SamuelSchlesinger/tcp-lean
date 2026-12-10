// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Automated cross-optimization and source-to-binary equivalence analyzer, off-kernel Z3 SMT-LIB2
//! pre-checker, and zero-TCB Lean 4 transfer-certificate emitter (`--prove-equiv`).
//!
//! All emitted Lean 4 modules rest strictly on kernel-checked `ProofLib.VDec.Transfer.AutoEquiv`
//! tactics and combinators — never `sorry`, `bv_decide`, `bv_oracle`, or external solver axioms.

use crate::atoms::TargetRef;
use crate::decode::{CondCode, MemWidth};
use crate::dwarf_hints::sanitize_lean_ident;
use crate::fn_lift::{CallSig, FnHints, FnMachCfg};
use crate::high_emit::{DomTree, NaturalLoopNode, detect_natural_loop_forest};
use crate::lift::{BasicBlock, Cond, IrFn, Op, ParamTy, PureOp, Term};
use crate::monadic_emit::validate_monadic_ir;
use crate::pure_emit::{compute_sccs_rev_topo, emit_pure_section, switch_unique_targets};
use anyhow::{Result, bail};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write as _;
use std::io::Write as _;
use std::process::{Command, Stdio};

// ---------------------------------------------------------------------------
// Metadata & Structural Classification Types
// ---------------------------------------------------------------------------

/// Pure-extraction eligibility summary for an `IrFn`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PureEligibility {
    /// True if `pure_emit::emit_pure_section` accepts this IR (no allocas/calls/atomics/undef64).
    pub eligible: bool,
    /// True if the function has a read-only or register-only pure view (no stores/allocas/calls).
    pub is_pure_no_store: bool,
    /// True if any block performs a memory load (`Load`, `LoadPair64`, `LoadD`).
    pub uses_mem: bool,
    /// True if any block references `PureOp::SymAddr`.
    pub uses_sym: bool,
    /// True if any block performs a memory store (`Store`, `StorePair64`, etc.).
    pub has_store: bool,
    /// True if any block terminates with `Term::Unreachable` or `Term::Switch`.
    pub has_unreachable: bool,
    /// True if the emitted `<fn>Pure` takes `(symAddr : SymId → BitVec 64) (mem : List ReadRegion)`
    /// and returns `Option ...` (as opposed to total register-only `BitVec 64`).
    pub pure_is_monadic: bool,
}

/// Inspect an `IrFn` to determine pure-extraction eligibility and memory/symbol usage.
pub fn check_pure_eligibility(ir: &IrFn) -> PureEligibility {
    let mut uses_mem = false;
    let mut uses_sym = false;
    let mut has_store = false;
    let mut has_unreachable = false;
    let mut has_call_or_undef_or_atomic = false;

    for blk in &ir.blocks {
        for op in &blk.ops {
            match op {
                Op::Pure(PureOp::SymAddr(_, _), _) => uses_sym = true,
                Op::Pure(PureOp::AllocaAddr(_, _), _) => has_call_or_undef_or_atomic = true,
                Op::Pure(_, _) => {}
                Op::Load { .. } | Op::LoadPair64 { .. } | Op::LoadD { .. } => uses_mem = true,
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
                | Op::Stxr { .. }
                | Op::Undef64
                | Op::Call { .. }
                | Op::CallIndirect { .. } => {
                    has_call_or_undef_or_atomic = true;
                }
            }
        }
        match &blk.term {
            Term::Unreachable | Term::Switch { .. } => has_unreachable = true,
            Term::TailCall { .. }
            | Term::CallNoRet { .. }
            | Term::TailCallIndirect { .. } => {
                has_call_or_undef_or_atomic = true;
            }
            Term::Jump { .. } | Term::CondBr { .. } | Term::Ret(_) => {}
        }
    }

    let eligible = emit_pure_section("_check", ir).is_ok();
    let is_pure_no_store = eligible
        && ir.allocas.is_empty()
        && !has_store
        && !has_call_or_undef_or_atomic
        && ir.ret_tys == [ParamTy::I64];
    let pure_is_monadic =
        uses_mem || uses_sym || has_unreachable || ir.ret_tys != [ParamTy::I64];

    PureEligibility {
        eligible,
        is_pure_no_store,
        uses_mem,
        uses_sym,
        has_store,
        has_unreachable,
        pure_is_monadic,
    }
}

/// Lifted function metadata consumed by equivalence analysis and certificate emission.
#[derive(Debug, Clone)]
pub struct EquivFnMeta {
    pub fn_name: String,
    pub atom_expr: String,
    pub arg_count: usize,
    pub ret_count: usize,
    pub sym_sigs: Vec<CallSig>,
    pub pure_elig: PureEligibility,
    pub monadic_pass_sym: bool,
    pub monadic_pass_alloca: bool,
    pub monadic_needs_fuel: bool,
    pub monadic_is_cyclic: bool,
    pub has_allocas: bool,
}

impl EquivFnMeta {
    /// Construct metadata from a full `FnMachCfg` / `FnHints` / `IrFn` lifting result.
    pub fn from_lifted(
        fn_name: impl Into<String>,
        atom_expr: impl Into<String>,
        mach: &FnMachCfg,
        _hints: &FnHints,
        ir: &IrFn,
    ) -> Self {
        let pure_elig = check_pure_eligibility(ir);
        let mon_plan = validate_monadic_ir(ir).ok();
        let (monadic_pass_sym, monadic_pass_alloca, monadic_needs_fuel, monadic_is_cyclic) =
            match mon_plan {
                Some(p) => (p.pass_sym, p.pass_alloca, p.needs_fuel, p.is_cyclic),
                None => (false, !ir.allocas.is_empty(), true, false),
            };
        Self {
            fn_name: fn_name.into(),
            atom_expr: atom_expr.into(),
            arg_count: ir.params.len(),
            ret_count: ir.ret_tys.len(),
            sym_sigs: mach.sym_sigs.clone(),
            pure_elig,
            monadic_pass_sym,
            monadic_pass_alloca,
            monadic_needs_fuel,
            monadic_is_cyclic,
            has_allocas: !ir.allocas.is_empty(),
        }
    }

    /// Construct synthetic metadata directly from an `IrFn` (useful in tests and pure IR pipelines).
    #[cfg(test)]
    pub fn from_ir(
        fn_name: impl Into<String>,
        atom_expr: impl Into<String>,
        ir: &IrFn,
        sym_sigs: Vec<CallSig>,
    ) -> Self {
        let pure_elig = check_pure_eligibility(ir);
        let mon_plan = validate_monadic_ir(ir).ok();
        let (monadic_pass_sym, monadic_pass_alloca, monadic_needs_fuel, monadic_is_cyclic) =
            match mon_plan {
                Some(p) => (p.pass_sym, p.pass_alloca, p.needs_fuel, p.is_cyclic),
                None => (false, !ir.allocas.is_empty(), true, false),
            };
        Self {
            fn_name: fn_name.into(),
            atom_expr: atom_expr.into(),
            arg_count: ir.params.len(),
            ret_count: ir.ret_tys.len(),
            sym_sigs,
            pure_elig,
            monadic_pass_sym,
            monadic_pass_alloca,
            monadic_needs_fuel,
            monadic_is_cyclic,
            has_allocas: !ir.allocas.is_empty(),
        }
    }
}

/// Summary of one natural loop inside an `IrFn`.
#[derive(Debug, Clone)]
pub struct LoopSummary {
    pub body_loads: Vec<MemWidth>,
    pub body_stores: Vec<MemWidth>,
    pub preheader_loads: Vec<MemWidth>,
    pub induction_strides: Vec<u64>,
}

/// CFG and loop summary computed for an `IrFn`.
#[derive(Debug, Clone)]
pub struct CfgSummary {
    pub is_cyclic: bool,
    pub reachable_blocks: Vec<usize>,
    pub loops: Vec<LoopSummary>,
    pub direct_calls: BTreeSet<String>,
}

/// Details of a detected loop-invariant load hoisting optimization (`LicmHoist`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LicmHoistInfo {
    pub hoisted_widths: Vec<MemWidth>,
    pub src_body_loads: usize,
    pub bin_body_loads: usize,
    pub src_preheader_loads: usize,
    pub bin_preheader_loads: usize,
}

/// Detected equivalence / optimization-transfer strategy for a `(src, bin)` pair.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EquivStrategy {
    /// Both functions are acyclic and pure-eligible (`ret_count == 1`, no writes/calls/allocas).
    AcyclicPure { uses_mem: bool },
    /// Matching loop structure where `bin` hoists loop-invariant load(s) into a preheader/dominator.
    LicmHoist(LicmHoistInfo),
    /// Loop unrolling by factor `k ∈ {2, 4, 8}` (with optional remainder/epilogue loop).
    LoopUnroll {
        factor: usize,
        has_epilogue_loop: bool,
    },
    /// Direct callee(s) called in `src` were inlined away in `bin`.
    CalleeInline { inlined_syms: Vec<String> },
    /// Both functions contain matching loops without LICM/unrolling/inlining deltas.
    LockstepLoop { loop_count: usize },
    /// General monadic `MProg` structure (acyclic or cyclic with stores, allocas, atomics, calls).
    StructuralMProg { is_cyclic: bool },
}

/// Complete structural equivalence analysis result for `(src, bin)`.
#[derive(Debug, Clone)]
pub struct EquivAnalysis {
    pub strategy: EquivStrategy,
    pub src_cfg: CfgSummary,
    pub bin_cfg: CfgSummary,
    pub arg_count: usize,
    pub ret_count: usize,
}

// ---------------------------------------------------------------------------
// CFG / Loop / Induction-Stride / Call Analysis
// ---------------------------------------------------------------------------

fn sym_name_for_id(sym_id: usize, sym_sigs: &[CallSig]) -> String {
    if let Some(sig) = sym_sigs.iter().find(|s| s.sym_id == sym_id) {
        match &sig.target {
            TargetRef::Sym { name, .. } => name.clone(),
            TargetRef::Atom { id_expr, .. } => id_expr.clone(),
        }
    } else {
        format!("sym#{}", sym_id)
    }
}

fn collect_block_loads(blk: &BasicBlock, out: &mut Vec<MemWidth>) {
    for op in &blk.ops {
        match op {
            Op::Load { width, .. } | Op::LoadAtomic { width, .. } => out.push(*width),
            Op::LoadPair64 { .. } | Op::LoadQ { .. } => {
                out.push(MemWidth::X64);
                out.push(MemWidth::X64);
            }
            Op::LoadD { .. } => out.push(MemWidth::X64),
            Op::LoadPairQ { .. } => {
                for _ in 0..4 {
                    out.push(MemWidth::X64);
                }
            }
            Op::LoadVecN { q, n, .. } => {
                let words = n * if *q { 2 } else { 1 };
                for _ in 0..words {
                    out.push(MemWidth::X64);
                }
            }
            _ => {}
        }
    }
}

fn collect_block_stores(blk: &BasicBlock, out: &mut Vec<MemWidth>) {
    for op in &blk.ops {
        match op {
            Op::Store { width, .. }
            | Op::StoreAtomic { width, .. }
            | Op::Stxr { width, .. }
            | Op::AtomicRmw { width, .. }
            | Op::Cas { width, .. } => out.push(*width),
            Op::StorePair64 { .. } | Op::StoreQ { .. } => {
                out.push(MemWidth::X64);
                out.push(MemWidth::X64);
            }
            Op::StoreD { .. } => out.push(MemWidth::X64),
            Op::StorePairQ { .. } => {
                for _ in 0..4 {
                    out.push(MemWidth::X64);
                }
            }
            Op::StoreVecN { q, vals, .. } => {
                let words = vals.len() * if *q { 2 } else { 1 };
                for _ in 0..words {
                    out.push(MemWidth::X64);
                }
            }
            _ => {}
        }
    }
}

/// Trace per-block constant deltas (`Add64`/`Add32`/`Sub64`/`Sub32` with a positive constant)
/// derived from block parameters inside a loop body to recover induction-variable step strides.
fn collect_loop_induction_strides(ir: &IrFn, body: &BTreeSet<usize>) -> Vec<u64> {
    let mut strides = Vec::new();
    for &bi in body {
        let blk = &ir.blocks[bi];
        // Track for each SSA slot: Some(const_val) if exact constant, or delta from a block param.
        #[derive(Clone, Copy)]
        enum Track {
            Const(u64),
            ParamDelta(u64),
            Other,
        }
        let mut env: Vec<Track> = vec![Track::ParamDelta(0); blk.params.len()];
        for op in &blk.ops {
            match op {
                Op::Pure(PureOp::Const32(c), _) => env.push(Track::Const(*c as u64)),
                Op::Pure(PureOp::Const64(c), _) => env.push(Track::Const(*c)),
                Op::Pure(PureOp::Add64 | PureOp::Add32, args) if args.len() == 2 => {
                    let a = env
                        .len()
                        .checked_sub(1 + args[0])
                        .and_then(|i| env.get(i))
                        .copied()
                        .unwrap_or(Track::Other);
                    let b = env
                        .len()
                        .checked_sub(1 + args[1])
                        .and_then(|i| env.get(i))
                        .copied()
                        .unwrap_or(Track::Other);
                    let next = match (a, b) {
                        (Track::ParamDelta(d), Track::Const(c))
                        | (Track::Const(c), Track::ParamDelta(d))
                            if c > 0 && c <= 4096 =>
                        {
                            Track::ParamDelta(d.saturating_add(c))
                        }
                        (Track::Const(c1), Track::Const(c2)) => Track::Const(c1.wrapping_add(c2)),
                        _ => Track::Other,
                    };
                    env.push(next);
                }
                Op::Pure(PureOp::Sub64 | PureOp::Sub32, args) if args.len() == 2 => {
                    let a = env
                        .len()
                        .checked_sub(1 + args[0])
                        .and_then(|i| env.get(i))
                        .copied()
                        .unwrap_or(Track::Other);
                    let b = env
                        .len()
                        .checked_sub(1 + args[1])
                        .and_then(|i| env.get(i))
                        .copied()
                        .unwrap_or(Track::Other);
                    let next = match (a, b) {
                        (Track::ParamDelta(d), Track::Const(c)) if c > 0 && c <= 4096 => {
                            Track::ParamDelta(d.saturating_add(c))
                        }
                        _ => Track::Other,
                    };
                    env.push(next);
                }
                Op::Pure(PureOp::Zext32to64 | PureOp::Trunc64to32, args) if args.len() == 1 => {
                    let a = env
                        .len()
                        .checked_sub(1 + args[0])
                        .and_then(|i| env.get(i))
                        .copied()
                        .unwrap_or(Track::Other);
                    env.push(a);
                }
                Op::Pure(_, _)
                | Op::Undef64
                | Op::Load { .. }
                | Op::LoadD { .. }
                | Op::LoadQ { .. }
                | Op::LoadAtomic { .. }
                | Op::AtomicRmw { .. }
                | Op::Cas { .. }
                | Op::Stxr { .. } => env.push(Track::Other),
                Op::LoadPair64 { .. } | Op::LoadPairQ { .. } => {
                    env.push(Track::Other);
                    env.push(Track::Other);
                }
                Op::LoadVecN { n, .. } => {
                    for _ in 0..*n {
                        env.push(Track::Other);
                    }
                }
                Op::Call { ret_count, .. } | Op::CallIndirect { ret_count, .. } => {
                    for _ in 0..*ret_count {
                        env.push(Track::Other);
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
        // Check arguments passed along intra-loop edges (especially back-edges to loop header).
        let mut record_edge_args = |tgt: usize, edge_args: &[usize]| {
            if body.contains(&tgt) {
                for &db in edge_args {
                    if let Some(idx) = env.len().checked_sub(1 + db) {
                        if let Some(Track::ParamDelta(d)) = env.get(idx) {
                            if *d > 0 {
                                strides.push(*d);
                            }
                        }
                    }
                }
            }
        };
        match &blk.term {
            Term::Jump { target, args } => record_edge_args(*target, args),
            Term::CondBr {
                t_bid,
                t_args,
                f_bid,
                f_args,
                ..
            } => {
                record_edge_args(*t_bid, t_args);
                record_edge_args(*f_bid, f_args);
            }
            Term::Switch { cases, .. } => {
                for (_, tgt, cargs) in cases {
                    record_edge_args(*tgt, cargs);
                }
            }
            Term::Ret(_)
            | Term::TailCall { .. }
            | Term::CallNoRet { .. }
            | Term::TailCallIndirect { .. }
            | Term::Unreachable => {}
        }
    }
    strides.sort_unstable();
    strides.dedup();
    strides
}

fn collect_preheader_dominators(
    dom: &DomTree,
    l: &NaturalLoopNode,
    all_loop_bodies: &BTreeSet<usize>,
) -> BTreeSet<usize> {
    let mut pre = BTreeSet::new();
    // Immediate predecessors of the loop header that lie outside this loop body,
    // plus their dominator chain up to the entry block (excluding blocks inside any loop).
    let mut work: VecDeque<usize> = VecDeque::new();
    for &p in &dom.preds[l.header] {
        if !l.body.contains(&p) && dom.rpo_idx[p].is_some() {
            work.push_back(p);
        }
    }
    if let Some(idom) = dom.idom[l.header] {
        if idom != l.header && !l.body.contains(&idom) {
            work.push_back(idom);
        }
    }
    while let Some(b) = work.pop_front() {
        if !all_loop_bodies.contains(&b) && pre.insert(b) {
            if let Some(parent) = dom.idom[b] {
                if parent != b {
                    work.push_back(parent);
                }
            }
        }
    }
    pre
}

/// Analyze CFG reachability, natural loops, memory operations, strides, and direct calls of `ir`.
pub fn analyze_cfg_structure(ir: &IrFn, sym_sigs: &[CallSig]) -> CfgSummary {
    let (dom, nat_loops) = detect_natural_loop_forest(ir);
    let sccs = compute_sccs_rev_topo(ir);
    let is_cyclic = sccs.iter().any(|(_, cyc)| *cyc) || !nat_loops.is_empty();

    let mut all_loop_bodies: BTreeSet<usize> = BTreeSet::new();
    for l in &nat_loops {
        all_loop_bodies.extend(l.body.iter().copied());
    }

    let mut direct_calls: BTreeSet<String> = BTreeSet::new();
    for &bi in &dom.rpo {
        let blk = &ir.blocks[bi];
        for op in &blk.ops {
            if let Op::Call { sym, .. } = op {
                direct_calls.insert(sym_name_for_id(*sym, sym_sigs));
            }
        }
        if let Term::TailCall { sym_id, .. } = &blk.term {
            direct_calls.insert(sym_name_for_id(*sym_id, sym_sigs));
        }
    }

    let mut loops = Vec::with_capacity(nat_loops.len());
    for l in &nat_loops {
        let preheaders = collect_preheader_dominators(&dom, l, &all_loop_bodies);
        let mut body_loads = Vec::new();
        let mut body_stores = Vec::new();
        for &bi in &l.body {
            let blk = &ir.blocks[bi];
            collect_block_loads(blk, &mut body_loads);
            collect_block_stores(blk, &mut body_stores);
        }
        let mut preheader_loads = Vec::new();
        for &bi in &preheaders {
            collect_block_loads(&ir.blocks[bi], &mut preheader_loads);
        }
        let induction_strides = collect_loop_induction_strides(ir, &l.body);
        loops.push(LoopSummary {
            body_loads,
            body_stores,
            preheader_loads,
            induction_strides,
        });
    }

    CfgSummary {
        is_cyclic,
        reachable_blocks: dom.rpo,
        loops,
        direct_calls,
    }
}

fn width_histogram(ws: &[MemWidth]) -> BTreeMap<u8, usize> {
    let mut map = BTreeMap::new();
    for &w in ws {
        let key = match w {
            MemWidth::B8 => 1,
            MemWidth::H16 => 2,
            MemWidth::W32 => 4,
            MemWidth::X64 => 8,
        };
        *map.entry(key).or_insert(0) += 1;
    }
    map
}

fn width_from_bytes(b: u8) -> MemWidth {
    match b {
        1 => MemWidth::B8,
        2 => MemWidth::H16,
        4 => MemWidth::W32,
        _ => MemWidth::X64,
    }
}

fn detect_licm_hoist(src_cfg: &CfgSummary, bin_cfg: &CfgSummary) -> Option<LicmHoistInfo> {
    if src_cfg.loops.is_empty() || src_cfg.loops.len() != bin_cfg.loops.len() {
        return None;
    }
    let mut hoisted_widths = Vec::new();
    let mut total_src_body = 0usize;
    let mut total_bin_body = 0usize;
    let mut total_src_pre = 0usize;
    let mut total_bin_pre = 0usize;

    for (sl, bl) in src_cfg.loops.iter().zip(bin_cfg.loops.iter()) {
        total_src_body += sl.body_loads.len();
        total_bin_body += bl.body_loads.len();
        total_src_pre += sl.preheader_loads.len();
        total_bin_pre += bl.preheader_loads.len();

        let s_body_h = width_histogram(&sl.body_loads);
        let b_body_h = width_histogram(&bl.body_loads);
        let s_pre_h = width_histogram(&sl.preheader_loads);
        let b_pre_h = width_histogram(&bl.preheader_loads);

        for (&w_bytes, &b_pre_cnt) in &b_pre_h {
            let s_pre_cnt = s_pre_h.get(&w_bytes).copied().unwrap_or(0);
            let s_body_cnt = s_body_h.get(&w_bytes).copied().unwrap_or(0);
            let b_body_cnt = b_body_h.get(&w_bytes).copied().unwrap_or(0);
            if b_pre_cnt > s_pre_cnt && s_body_cnt > b_body_cnt {
                let hoisted_cnt = (b_pre_cnt - s_pre_cnt).min(s_body_cnt - b_body_cnt);
                for _ in 0..hoisted_cnt {
                    hoisted_widths.push(width_from_bytes(w_bytes));
                }
            }
        }
    }

    if hoisted_widths.is_empty() {
        None
    } else {
        Some(LicmHoistInfo {
            hoisted_widths,
            src_body_loads: total_src_body,
            bin_body_loads: total_bin_body,
            src_preheader_loads: total_src_pre,
            bin_preheader_loads: total_bin_pre,
        })
    }
}

fn detect_loop_unroll(src_cfg: &CfgSummary, bin_cfg: &CfgSummary) -> Option<(usize, bool)> {
    if src_cfg.loops.is_empty() || bin_cfg.loops.is_empty() {
        return None;
    }
    let has_epilogue_loop = bin_cfg.loops.len() > src_cfg.loops.len();

    // Check candidate unroll factors k ∈ {8, 4, 2} (largest matching factor wins).
    for &k in &[8usize, 4, 2] {
        for sl in &src_cfg.loops {
            let s_loads = sl.body_loads.len();
            let s_stores = sl.body_stores.len();
            let s_mem = s_loads + s_stores;

            for bl in &bin_cfg.loops {
                let b_loads = bl.body_loads.len();
                let b_stores = bl.body_stores.len();
                let b_mem = b_loads + b_stores;

                let mem_scaled = s_mem > 0
                    && b_mem == k * s_mem
                    && b_loads == k * s_loads
                    && b_stores == k * s_stores;

                let stride_scaled = !sl.induction_strides.is_empty()
                    && sl.induction_strides != bl.induction_strides
                    && sl.induction_strides.iter().all(|&ss| {
                        ss > 0
                            && bl
                                .induction_strides
                                .iter()
                                .any(|&bs| bs == (k as u64).saturating_mul(ss))
                    });

                // Require either exact k-way scaling of loop memory ops, or k-way induction stride
                // scaling without shrinking the loop body's memory operations.
                if mem_scaled || (stride_scaled && b_mem >= s_mem) {
                    return Some((k, has_epilogue_loop));
                }
            }
        }
    }
    None
}

/// Structurally analyze a `(src, bin)` lifted IR pair and classify the optimal `VDec-TV`
/// transfer strategy.
pub fn analyze_equiv_pair(
    src_ir: &IrFn,
    src_meta: &EquivFnMeta,
    bin_ir: &IrFn,
    bin_meta: &EquivFnMeta,
) -> Result<EquivAnalysis> {
    if src_meta.arg_count != bin_meta.arg_count {
        bail!(
            "ABI mismatch between `{}` ({} args) and `{}` ({} args)",
            src_meta.fn_name,
            src_meta.arg_count,
            bin_meta.fn_name,
            bin_meta.arg_count
        );
    }
    if src_meta.ret_count != bin_meta.ret_count {
        bail!(
            "ABI mismatch between `{}` ({} returns) and `{}` ({} returns)",
            src_meta.fn_name,
            src_meta.ret_count,
            bin_meta.fn_name,
            bin_meta.ret_count
        );
    }

    let src_cfg = analyze_cfg_structure(src_ir, &src_meta.sym_sigs);
    let bin_cfg = analyze_cfg_structure(bin_ir, &bin_meta.sym_sigs);

    let inlined_syms: Vec<String> = src_cfg
        .direct_calls
        .difference(&bin_cfg.direct_calls)
        .cloned()
        .collect();

    let strategy = if !src_cfg.is_cyclic
        && !bin_cfg.is_cyclic
        && src_meta.pure_elig.is_pure_no_store
        && bin_meta.pure_elig.is_pure_no_store
        && src_meta.ret_count == 1
        && src_cfg.direct_calls.is_empty()
        && bin_cfg.direct_calls.is_empty()
        && src_ir.allocas.is_empty()
        && bin_ir.allocas.is_empty()
    {
        EquivStrategy::AcyclicPure {
            uses_mem: src_meta.pure_elig.pure_is_monadic || bin_meta.pure_elig.pure_is_monadic,
        }
    } else if !inlined_syms.is_empty() && src_ir != bin_ir {
        EquivStrategy::CalleeInline { inlined_syms }
    } else if let Some(licm) = detect_licm_hoist(&src_cfg, &bin_cfg) {
        EquivStrategy::LicmHoist(licm)
    } else if let Some((factor, has_epilogue_loop)) = detect_loop_unroll(&src_cfg, &bin_cfg) {
        EquivStrategy::LoopUnroll {
            factor,
            has_epilogue_loop,
        }
    } else if !src_cfg.loops.is_empty() && !bin_cfg.loops.is_empty() {
        EquivStrategy::LockstepLoop {
            loop_count: src_cfg.loops.len().min(bin_cfg.loops.len()),
        }
    } else {
        EquivStrategy::StructuralMProg {
            is_cyclic: src_cfg.is_cyclic || bin_cfg.is_cyclic,
        }
    };

    Ok(EquivAnalysis {
        strategy,
        src_cfg,
        bin_cfg,
        arg_count: src_meta.arg_count,
        ret_count: src_meta.ret_count,
    })
}

// ---------------------------------------------------------------------------
// Off-Kernel Z3 SMT-LIB2 Equivalence Pre-Check
// ---------------------------------------------------------------------------

/// Result of off-kernel Z3 SMT-LIB2 equivalence pre-checking.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Z3CheckResult {
    /// Z3 proved `(distinct src_ret bin_ret)` unsatisfiable for all inputs.
    Equivalent,
    /// Z3 found a concrete input assignment where `src` and `bin` disagree.
    Counterexample(String),
    /// Pre-check skipped (cyclic CFG, unsupported op, timeout, or `z3` not on PATH).
    Skipped(String),
}

fn smt_sort(ty: ParamTy) -> &'static str {
    match ty {
        ParamTy::I32 => "(_ BitVec 32)",
        ParamTy::I64 => "(_ BitVec 64)",
        ParamTy::V128 => "(_ BitVec 128)",
        ParamTy::Flags => "(_ BitVec 4)",
    }
}

fn smt_bv_hex(val: u64, bits: u32) -> String {
    match bits {
        32 => format!("#x{:08x}", val as u32),
        64 => format!("#x{:016x}", val),
        _ => format!("(_ bv{} {})", val, bits),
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
    let sum_ext = format!(
        "(bvadd ((_ zero_extend 1) {}) ((_ zero_extend 1) {}))",
        x, y
    );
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
    // kind: 0 = UBFM, 1 = SBFM, 2 = BFM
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
                    Ok(format!(
                        "(concat ((_ extract {} {}) {}) {})",
                        w - 1,
                        len,
                        d,
                        field
                    ))
                }
            }
            _ => bail!("invalid bitfield kind"),
        }
    } else {
        // s < r: deposit low (s + 1) bits of src at bit position pos = w - r.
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

fn smt_mem_load(addr: &str, width: MemWidth) -> String {
    let nbytes: u64 = match width {
        MemWidth::B8 => 1,
        MemWidth::H16 => 2,
        MemWidth::W32 => 4,
        MemWidth::X64 => 8,
    };
    let byte_at = |off: u64| -> String {
        if off == 0 {
            format!("(mem_b8 {})", addr)
        } else {
            format!("(mem_b8 (bvadd {} {}))", addr, smt_bv_hex(off, 64))
        }
    };
    let mut expr = byte_at(0);
    for off in 1..nbytes {
        expr = format!("(concat {} {})", byte_at(off), expr);
    }
    expr
}

fn smt_pure_op(
    op: &PureOp,
    args: &[usize],
    env: &[(String, ParamTy)],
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
        PureOp::SymAddr(sym, off) => {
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
            Ok((
                ParamTy::I64,
                format!("(bvadd (bvadd {} {}) {})", g64(0)?, g64(1)?, cin),
            ))
        }
        PureOp::Adc32 => {
            let cin = format!(
                "(ite (= ((_ extract 1 1) {}) #b1) #x00000001 #x00000000)",
                gfl(2)?
            );
            Ok((
                ParamTy::I32,
                format!("(bvadd (bvadd {} {}) {})", g32(0)?, g32(1)?, cin),
            ))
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
            let cin = format!(
                "(ite (= ((_ extract 1 1) {}) #b1) #x00000001 #x00000000)",
                gfl(2)?
            );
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
                format!("(ite (= {} #x0000000000000000) #x0000000000000000 (bvudiv {} {}))", y, x, y),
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
                format!(
                    "((_ extract {} {}) (concat {} {}))",
                    sh + 63,
                    sh,
                    g64(0)?,
                    g64(1)?
                ),
            ))
        }
        PureOp::Extr32(lsb) => {
            let sh = (lsb % 32) as u32;
            Ok((
                ParamTy::I32,
                format!(
                    "((_ extract {} {}) (concat {} {}))",
                    sh + 31,
                    sh,
                    g32(0)?,
                    g32(1)?
                ),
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
            format!(
                "(ite {} {} (bvnot {}))",
                smt_cond_holds(c, &gfl(2)?),
                g64(0)?,
                g64(1)?
            ),
        )),
        PureOp::Csinv32(c) => Ok((
            ParamTy::I32,
            format!(
                "(ite {} {} (bvnot {}))",
                smt_cond_holds(c, &gfl(2)?),
                g32(0)?,
                g32(1)?
            ),
        )),
        PureOp::Csneg64(c) => Ok((
            ParamTy::I64,
            format!(
                "(ite {} {} (bvneg {}))",
                smt_cond_holds(c, &gfl(2)?),
                g64(0)?,
                g64(1)?
            ),
        )),
        PureOp::Csneg32(c) => Ok((
            ParamTy::I32,
            format!(
                "(ite {} {} (bvneg {}))",
                smt_cond_holds(c, &gfl(2)?),
                g32(0)?,
                g32(1)?
            ),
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
        ref other => bail!("unsupported PureOp for Z3 SMT-LIB2 encoding: {:?}", other),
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
            Ok(format!(
                "(distinct {} #x00000000)",
                smt_coerce_to(n, t, ParamTy::I32)
            ))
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

fn acyclic_rev_topo(ir: &IrFn) -> Result<Vec<usize>> {
    let n = ir.blocks.len();
    if n == 0 || ir.entry >= n {
        bail!("invalid empty IR or entry block");
    }
    let mut out_deg = vec![0usize; n];
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (bi, blk) in ir.blocks.iter().enumerate() {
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
                for tgt in switch_unique_targets(cases) {
                    out_deg[bi] += 1;
                    preds[tgt].push(bi);
                }
            }
            Term::Ret(_) | Term::Unreachable => {}
            Term::TailCall { .. }
            | Term::CallNoRet { .. }
            | Term::TailCallIndirect { .. } => {
                bail!("tail call unsupported in acyclic pure SMT-LIB2 encoding");
            }
        }
    }
    let mut q: VecDeque<usize> = (0..n).filter(|&i| out_deg[i] == 0).collect();
    let mut order = Vec::with_capacity(n);
    while let Some(u) = q.pop_front() {
        order.push(u);
        for &p in &preds[u] {
            out_deg[p] -= 1;
            if out_deg[p] == 0 {
                q.push_back(p);
            }
        }
    }
    if order.len() != n {
        bail!("CFG contains a cycle");
    }
    Ok(order)
}

fn emit_ir_smt_defs(
    smt: &mut String,
    prefix: &str,
    ir: &IrFn,
    rev_topo: &[usize],
    uses_mem: &mut bool,
    uses_sym: &mut bool,
    uses_unreach: &mut bool,
) -> Result<()> {
    let ret_sort = match ir.ret_tys.as_slice() {
        [ParamTy::I64] => "(_ BitVec 64)",
        [ParamTy::I64, ParamTy::I64] => "(_ BitVec 128)",
        _ => bail!("Z3 pre-check requires 1 or 2 i64 return values"),
    };

    for &bi in rev_topo {
        let blk = &ir.blocks[bi];
        let mut params_str = String::new();
        let mut env: Vec<(String, ParamTy)> = Vec::with_capacity(blk.params.len() + blk.ops.len());
        for (pi, &ty) in blk.params.iter().enumerate() {
            let pname = format!("p{}", pi);
            write!(params_str, "({} {}) ", pname, smt_sort(ty)).unwrap();
            env.push((pname, ty));
        }

        let mut bindings: Vec<(String, String)> = Vec::new();
        let mut next_v = 0usize;
        for op in &blk.ops {
            match op {
                Op::Pure(p, args) => {
                    if matches!(p, PureOp::SymAddr(_, _)) {
                        *uses_sym = true;
                    }
                    let (ty, expr) = smt_pure_op(p, args, &env)?;
                    let vname = format!("v{}", next_v);
                    next_v += 1;
                    bindings.push((vname.clone(), expr));
                    env.push((vname, ty));
                }
                Op::Load {
                    width,
                    signed,
                    out64,
                    addr,
                } => {
                    *uses_mem = true;
                    let idx = env
                        .len()
                        .checked_sub(1 + *addr)
                        .ok_or_else(|| anyhow::anyhow!("load addr out of bounds"))?;
                    let addr_e = smt_coerce_to(&env[idx].0, env[idx].1, ParamTy::I64);
                    let raw = smt_mem_load(&addr_e, *width);
                    let raw_bits: u32 = match width {
                        MemWidth::B8 => 8,
                        MemWidth::H16 => 16,
                        MemWidth::W32 => 32,
                        MemWidth::X64 => 64,
                    };
                    let out_bits = if *out64 { 64 } else { 32 };
                    let val_expr = if raw_bits == out_bits {
                        raw
                    } else if raw_bits < out_bits {
                        let pad = out_bits - raw_bits;
                        if *signed {
                            format!("((_ sign_extend {}) {})", pad, raw)
                        } else {
                            format!("((_ zero_extend {}) {})", pad, raw)
                        }
                    } else {
                        format!("((_ extract {} 0) {})", out_bits - 1, raw)
                    };
                    let vname = format!("v{}", next_v);
                    next_v += 1;
                    bindings.push((vname.clone(), val_expr));
                    env.push((vname, if *out64 { ParamTy::I64 } else { ParamTy::I32 }));
                }
                Op::LoadPair64 { addr } => {
                    *uses_mem = true;
                    let idx = env
                        .len()
                        .checked_sub(1 + *addr)
                        .ok_or_else(|| anyhow::anyhow!("loadPair64 addr out of bounds"))?;
                    let addr_e = smt_coerce_to(&env[idx].0, env[idx].1, ParamTy::I64);
                    let lo_expr = smt_mem_load(&addr_e, MemWidth::X64);
                    let hi_addr = format!("(bvadd {} #x0000000000000008)", addr_e);
                    let hi_expr = smt_mem_load(&hi_addr, MemWidth::X64);
                    let v1 = format!("v{}", next_v);
                    next_v += 1;
                    let v2 = format!("v{}", next_v);
                    next_v += 1;
                    bindings.push((v1.clone(), lo_expr));
                    bindings.push((v2.clone(), hi_expr));
                    env.push((v1, ParamTy::I64));
                    env.push((v2, ParamTy::I64));
                }
                Op::LoadD { addr } => {
                    *uses_mem = true;
                    let idx = env
                        .len()
                        .checked_sub(1 + *addr)
                        .ok_or_else(|| anyhow::anyhow!("loadD addr out of bounds"))?;
                    let addr_e = smt_coerce_to(&env[idx].0, env[idx].1, ParamTy::I64);
                    let raw = smt_mem_load(&addr_e, MemWidth::X64);
                    let vname = format!("v{}", next_v);
                    next_v += 1;
                    bindings.push((vname.clone(), format!("((_ zero_extend 64) {})", raw)));
                    env.push((vname, ParamTy::V128));
                }
                other => {
                    bail!("unsupported op {:?} in acyclic pure Z3 pre-check", other);
                }
            }
        }

        let fmt_call = |tgt: usize, cargs: &[usize]| -> Result<String> {
            let tgt_params = &ir.blocks[tgt].params;
            if cargs.is_empty() {
                return Ok(format!("{}_b{}", prefix, tgt));
            }
            let mut s = format!("({}_b{}", prefix, tgt);
            for (ci, &db) in cargs.iter().enumerate() {
                let idx = env
                    .len()
                    .checked_sub(1 + db)
                    .ok_or_else(|| anyhow::anyhow!("jump arg out of bounds"))?;
                let target_ty = tgt_params.get(ci).copied().unwrap_or(env[idx].1);
                let coerced = smt_coerce_to(&env[idx].0, env[idx].1, target_ty);
                write!(s, " {}", coerced).unwrap();
            }
            s.push(')');
            Ok(s)
        };

        let term_expr = match &blk.term {
            Term::Jump { target, args } => fmt_call(*target, args)?,
            Term::CondBr {
                cond,
                t_bid,
                t_args,
                f_bid,
                f_args,
            } => {
                let c_expr = smt_cond(cond, &env)?;
                let t_expr = fmt_call(*t_bid, t_args)?;
                let f_expr = fmt_call(*f_bid, f_args)?;
                format!("(ite {} {} {})", c_expr, t_expr, f_expr)
            }
            Term::Switch { scrut, cases } => {
                *uses_unreach = true;
                let idx = env
                    .len()
                    .checked_sub(1 + *scrut)
                    .ok_or_else(|| anyhow::anyhow!("switch scrut out of bounds"))?;
                let sc_e = smt_coerce_to(&env[idx].0, env[idx].1, ParamTy::I64);
                let mut acc = "__unreach_ret".to_string();
                for (val, tgt, cargs) in cases.iter().rev() {
                    let arm = fmt_call(*tgt, cargs)?;
                    acc = format!("(ite (= {} {}) {} {})", sc_e, smt_bv_hex(*val, 64), arm, acc);
                }
                acc
            }
            Term::Ret(vals) => match vals.as_slice() {
                [v0] => {
                    let idx = env
                        .len()
                        .checked_sub(1 + *v0)
                        .ok_or_else(|| anyhow::anyhow!("ret arg out of bounds"))?;
                    smt_coerce_to(&env[idx].0, env[idx].1, ParamTy::I64)
                }
                [v0, v1] => {
                    let i0 = env
                        .len()
                        .checked_sub(1 + *v0)
                        .ok_or_else(|| anyhow::anyhow!("ret arg0 out of bounds"))?;
                    let i1 = env
                        .len()
                        .checked_sub(1 + *v1)
                        .ok_or_else(|| anyhow::anyhow!("ret arg1 out of bounds"))?;
                    format!(
                        "(concat {} {})",
                        smt_coerce_to(&env[i1].0, env[i1].1, ParamTy::I64),
                        smt_coerce_to(&env[i0].0, env[i0].1, ParamTy::I64)
                    )
                }
                _ => bail!("unsupported return arity {}", vals.len()),
            },
            Term::Unreachable => {
                *uses_unreach = true;
                "__unreach_ret".to_string()
            }
            Term::TailCall { .. }
            | Term::CallNoRet { .. }
            | Term::TailCallIndirect { .. } => {
                bail!("tail call unsupported in acyclic pure Z3 pre-check")
            }
        };

        writeln!(
            smt,
            "(define-fun {}_b{} ({}) {}",
            prefix,
            bi,
            params_str.trim_end(),
            ret_sort
        )
        .unwrap();
        for (vn, ve) in &bindings {
            writeln!(smt, "  (let (({} {}))", vn, ve).unwrap();
        }
        writeln!(smt, "  {}", term_expr).unwrap();
        for _ in &bindings {
            smt.push(')');
        }
        writeln!(smt, ")").unwrap();
    }
    Ok(())
}

/// Encode two acyclic pure `IrFn`s into a self-contained SMT-LIB2 script asserting
/// `(distinct src_ret bin_ret)` over shared inputs `arg_0..arg_{k-1}`.
pub fn encode_acyclic_pure_smt2(src_ir: &IrFn, bin_ir: &IrFn) -> Result<(String, Vec<String>)> {
    if src_ir.params != bin_ir.params {
        bail!(
            "parameter mismatch: {:?} vs {:?}",
            src_ir.params,
            bin_ir.params
        );
    }
    if src_ir.ret_tys != bin_ir.ret_tys || src_ir.ret_tys.is_empty() || src_ir.ret_tys.len() > 2 {
        bail!(
            "return signature unsupported for Z3 pre-check: {:?} vs {:?}",
            src_ir.ret_tys,
            bin_ir.ret_tys
        );
    }
    if !src_ir.allocas.is_empty() || !bin_ir.allocas.is_empty() {
        bail!("allocas unsupported in acyclic pure Z3 pre-check");
    }

    let src_topo = acyclic_rev_topo(src_ir)?;
    let bin_topo = acyclic_rev_topo(bin_ir)?;

    let mut defs_buf = String::new();
    let mut uses_mem = false;
    let mut uses_sym = false;
    let mut uses_unreach = false;
    emit_ir_smt_defs(
        &mut defs_buf,
        "src",
        src_ir,
        &src_topo,
        &mut uses_mem,
        &mut uses_sym,
        &mut uses_unreach,
    )?;
    emit_ir_smt_defs(
        &mut defs_buf,
        "bin",
        bin_ir,
        &bin_topo,
        &mut uses_mem,
        &mut uses_sym,
        &mut uses_unreach,
    )?;

    let ret_sort = match src_ir.ret_tys.as_slice() {
        [ParamTy::I64] => "(_ BitVec 64)",
        [ParamTy::I64, ParamTy::I64] => "(_ BitVec 128)",
        _ => unreachable!(),
    };

    let mut smt = String::new();
    let logic = if uses_mem || uses_sym {
        "QF_UFBV"
    } else {
        "QF_BV"
    };
    writeln!(smt, "(set-logic {})", logic).unwrap();
    if uses_mem {
        writeln!(smt, "(declare-fun mem_b8 ((_ BitVec 64)) (_ BitVec 8))").unwrap();
    }
    if uses_sym {
        writeln!(smt, "(declare-fun sym_addr ((_ BitVec 64)) (_ BitVec 64))").unwrap();
    }
    if uses_unreach {
        writeln!(smt, "(declare-const __unreach_ret {})", ret_sort).unwrap();
    }
    let mut arg_names = Vec::with_capacity(src_ir.params.len());
    for (i, &ty) in src_ir.params.iter().enumerate() {
        let aname = format!("arg_{}", i);
        writeln!(smt, "(declare-const {} {})", aname, smt_sort(ty)).unwrap();
        arg_names.push(aname);
    }
    smt.push_str(&defs_buf);

    let entry_call = |prefix: &str, entry: usize| -> String {
        if arg_names.is_empty() {
            format!("{}_b{}", prefix, entry)
        } else {
            format!("({}_b{} {})", prefix, entry, arg_names.join(" "))
        }
    };
    writeln!(
        smt,
        "(define-fun src_ret () {} {})",
        ret_sort,
        entry_call("src", src_ir.entry)
    )
    .unwrap();
    writeln!(
        smt,
        "(define-fun bin_ret () {} {})",
        ret_sort,
        entry_call("bin", bin_ir.entry)
    )
    .unwrap();
    writeln!(smt, "(assert (distinct src_ret bin_ret))").unwrap();
    Ok((smt, arg_names))
}

fn invoke_z3(script: &str) -> std::result::Result<String, String> {
    let mut child = match Command::new("z3")
        .args(["-smt2", "-T:10", "-in"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
    {
        Ok(c) => c,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            return Err("z3 binary not found on PATH".to_string());
        }
        Err(e) => {
            return Err(format!("failed to launch z3: {}", e));
        }
    };
    if let Some(mut stdin) = child.stdin.take() {
        if let Err(e) = stdin.write_all(script.as_bytes()) {
            return Err(format!("failed to feed SMT-LIB2 script to z3: {}", e));
        }
    }
    let output = child
        .wait_with_output()
        .map_err(|e| format!("failed waiting for z3: {}", e))?;
    Ok(String::from_utf8_lossy(&output.stdout).into_owned())
}

/// Run an off-kernel Z3 SMT-LIB2 pre-check on an acyclic pure `(src_ir, bin_ir)` pair.
///
/// Gracefully returns `Z3CheckResult::Skipped` when the CFG is cyclic, contains unsupported ops,
/// or `z3` is unavailable on `PATH`.
pub fn z3_check_acyclic_pure(src_ir: &IrFn, bin_ir: &IrFn) -> Z3CheckResult {
    let (base_smt, arg_names) = match encode_acyclic_pure_smt2(src_ir, bin_ir) {
        Ok(res) => res,
        Err(e) => return Z3CheckResult::Skipped(e.to_string()),
    };

    let check_script = format!("{}(check-sat)\n", base_smt);
    let stdout = match invoke_z3(&check_script) {
        Ok(s) => s,
        Err(reason) => return Z3CheckResult::Skipped(reason),
    };
    let status = stdout
        .lines()
        .map(str::trim)
        .find(|l| !l.is_empty())
        .unwrap_or("");

    match status {
        "unsat" => Z3CheckResult::Equivalent,
        "sat" => {
            let mut vals = arg_names;
            vals.push("src_ret".to_string());
            vals.push("bin_ret".to_string());
            let model_script = format!(
                "(set-option :produce-models true)\n{}(check-sat)\n(get-value ({}))\n",
                base_smt,
                vals.join(" ")
            );
            let detail = match invoke_z3(&model_script) {
                Ok(out) => out
                    .lines()
                    .skip(1)
                    .map(str::trim)
                    .filter(|l| !l.is_empty())
                    .collect::<Vec<_>>()
                    .join(" "),
                Err(_) => "sat (model extraction failed)".to_string(),
            };
            Z3CheckResult::Counterexample(detail)
        }
        other => Z3CheckResult::Skipped(format!("z3 returned `{}`", other)),
    }
}

// ---------------------------------------------------------------------------
// Zero-TCB Lean 4 Certificate Emitter (`emit_equiv_module`)
// ---------------------------------------------------------------------------

/// Configuration for emitting a standalone Lean 4 equivalence certificate module (`*Equiv.lean`).
#[derive(Debug, Clone)]
pub struct EquivEmitConfig<'a> {
    pub namespace: &'a str,
    pub cert_name: &'a str,
    pub src_decomp_import: &'a str,
    pub bin_decomp_import: &'a str,
    /// Optional Lean namespace declared in `src_decomp_import` (defaults to `src_decomp_import`).
    pub src_decomp_ns: Option<&'a str>,
    /// Optional Lean namespace declared in `bin_decomp_import` (defaults to `bin_decomp_import`).
    pub bin_decomp_ns: Option<&'a str>,
    pub extra_imports: &'a [String],
    pub extra_opens: &'a [String],
}

fn fmt_reg_args_rb(arg_count: usize) -> Vec<String> {
    (0..arg_count).map(|i| format!("rb.x{}", i)).collect()
}

fn collect_pure_unfold_names(fn_name: &str, ir: &IrFn, reachable: &[usize]) -> Vec<String> {
    let mut names = vec![format!("{}Pure", fn_name)];
    for &bi in reachable {
        if bi < ir.blocks.len() {
            names.push(format!("{}PureBlk{}", fn_name, bi));
        }
    }
    names
}

fn collect_monadic_unfold_names(
    fn_name: &str,
    ir: &IrFn,
    reachable: &[usize],
    needs_fuel: bool,
) -> Vec<String> {
    let mut names = vec![format!("{}Monadic", fn_name)];
    if needs_fuel {
        names.push(format!("{}MonadicMaxFuel", fn_name));
        names.push(format!("{}MonadicFuel", fn_name));
        for &bi in reachable {
            if bi < ir.blocks.len() {
                names.push(format!("{}MonadicFuelBlk{}", fn_name, bi));
            }
        }
    } else {
        for &bi in reachable {
            if bi < ir.blocks.len() {
                names.push(format!("{}MonadicBlk{}", fn_name, bi));
            }
        }
    }
    names
}

fn fmt_monadic_app(
    meta: &EquivFnMeta,
    sym_expr: &str,
    ab_expr: &str,
    fuel_expr: Option<&str>,
    arg_exprs: &[String],
) -> String {
    let stem = if meta.monadic_is_cyclic {
        format!("{}MonadicFuel", meta.fn_name)
    } else {
        format!("{}Monadic", meta.fn_name)
    };
    let mut parts = vec![stem];
    if meta.monadic_pass_sym {
        parts.push(sym_expr.to_string());
    }
    if meta.monadic_pass_alloca {
        parts.push(ab_expr.to_string());
    }
    if meta.monadic_is_cyclic {
        if let Some(f) = fuel_expr {
            parts.push(f.to_string());
        }
    }
    parts.extend(arg_exprs.iter().cloned());
    parts.join(" ")
}

fn strategy_summary_comment(strategy: &EquivStrategy) -> String {
    match strategy {
        EquivStrategy::AcyclicPure { uses_mem: false } => {
            "Strategy: `AcyclicPure` (register-only; closed via `vdec_tv_pure` + `liftFnAtom_autoEquiv_pure_reg`)"
                .to_string()
        }
        EquivStrategy::AcyclicPure { uses_mem: true } => {
            "Strategy: `AcyclicPure` (read-only memory; closed via `vdec_tv_pure` + `liftFnAtom_autoEquiv_pure`)"
                .to_string()
        }
        EquivStrategy::LicmHoist(info) => {
            let widths: Vec<&str> = info
                .hoisted_widths
                .iter()
                .map(|w| match w {
                    MemWidth::B8 => "B8",
                    MemWidth::H16 => "H16",
                    MemWidth::W32 => "W32",
                    MemWidth::X64 => "X64",
                })
                .collect();
            format!(
                "Strategy: `LicmHoist` (hoisted widths: [{}]; loop-body loads {} -> {}, preheader loads {} -> {}; wired via `sim_licm_hoist_whileStepM_ro`)",
                widths.join(", "),
                info.src_body_loads,
                info.bin_body_loads,
                info.src_preheader_loads,
                info.bin_preheader_loads
            )
        }
        EquivStrategy::LoopUnroll {
            factor,
            has_epilogue_loop,
        } => {
            format!(
                "Strategy: `LoopUnroll` (factor `k = {}`, epilogue loop: `{}`; wired via `sim_forRangeM_unroll_k_auto`)",
                factor, has_epilogue_loop
            )
        }
        EquivStrategy::CalleeInline { inlined_syms } => {
            format!(
                "Strategy: `CalleeInline` (inlined callees: [{}]; wired via `sim_inline_callee_auto`)",
                inlined_syms.join(", ")
            )
        }
        EquivStrategy::LockstepLoop { loop_count } => {
            format!(
                "Strategy: `LockstepLoop` ({} loop(s); wired via `sim_whileStepM_lockstep`)",
                loop_count
            )
        }
        EquivStrategy::StructuralMProg { is_cyclic: false } => {
            "Strategy: `StructuralMProg` (acyclic monadic; closed via `vdec_tv_mprog` + `liftFnAtom_autoEquiv_monadic`)"
                .to_string()
        }
        EquivStrategy::StructuralMProg { is_cyclic: true } => {
            "Strategy: `StructuralMProg` (cyclic monadic; wired via `sim_whileStepM_lockstep` + `liftFnAtom_autoEquiv_monadic`)"
                .to_string()
        }
    }
}

/// Emit a deterministic, zero-TCB Lean 4 equivalence certificate module (`*Equiv.lean`)
/// using strictly kernel-checked `ProofLib.VDec.Transfer.AutoEquiv` tactics and combinators.
pub fn emit_equiv_module(
    cfg: &EquivEmitConfig<'_>,
    src_ir: &IrFn,
    src_meta: &EquivFnMeta,
    bin_ir: &IrFn,
    bin_meta: &EquivFnMeta,
    analysis: &EquivAnalysis,
) -> String {
    let cert = sanitize_lean_ident(cfg.cert_name, "equivCert");
    let mut s = String::new();

    // Imports (deduplicated, deterministic).
    let mut seen_imps: Vec<&str> = vec!["ProofLib.VDec.Transfer.AutoEquiv"];
    let mut imp_lines = String::new();
    writeln!(imp_lines, "public import ProofLib.VDec.Transfer.AutoEquiv").unwrap();
    for raw in [cfg.src_decomp_import, cfg.bin_decomp_import] {
        let trimmed = raw.trim();
        if !trimmed.is_empty() && !seen_imps.contains(&trimmed) {
            seen_imps.push(trimmed);
            writeln!(imp_lines, "public import {}", trimmed).unwrap();
        }
    }
    for extra in cfg.extra_imports {
        let trimmed = extra.trim();
        if !trimmed.is_empty() && !seen_imps.contains(&trimmed) {
            seen_imps.push(trimmed);
            writeln!(imp_lines, "public import {}", trimmed).unwrap();
        }
    }

    let src_ns = cfg
        .src_decomp_ns
        .map(str::trim)
        .filter(|ns| !ns.is_empty())
        .unwrap_or_else(|| cfg.src_decomp_import.trim());
    let bin_ns = cfg
        .bin_decomp_ns
        .map(str::trim)
        .filter(|ns| !ns.is_empty())
        .unwrap_or_else(|| cfg.bin_decomp_import.trim());
    let qualify_same_name = src_meta.fn_name == bin_meta.fn_name
        && !src_ns.is_empty()
        && !bin_ns.is_empty()
        && src_ns != bin_ns;

    let mut src_meta_eff = src_meta.clone();
    let mut bin_meta_eff = bin_meta.clone();
    if qualify_same_name {
        if !src_meta_eff.fn_name.contains('.') {
            src_meta_eff.fn_name = format!("{}.{}", src_ns, src_meta_eff.fn_name);
        }
        if !bin_meta_eff.fn_name.contains('.') {
            bin_meta_eff.fn_name = format!("{}.{}", bin_ns, bin_meta_eff.fn_name);
        }
    }
    let src_meta = &src_meta_eff;
    let bin_meta = &bin_meta_eff;

    let mut opens: Vec<&str> = vec![
        "Arm64",
        "Arm64.Process",
        "AtomSep",
        "AtomSep.ObjLink",
        "VDec.IR",
        "VDec.Lift",
        "VDec.Extract",
        "VDec.Transfer",
    ];
    for ns in cfg.extra_opens {
        let trimmed = ns.trim();
        if qualify_same_name
            && (trimmed == src_ns
                || trimmed == bin_ns
                || trimmed == cfg.src_decomp_import.trim()
                || trimmed == cfg.bin_decomp_import.trim())
        {
            continue;
        }
        if !trimmed.is_empty() && !opens.contains(&trimmed) {
            opens.push(trimmed);
        }
    }
    let open_line = opens.join(" ");
    let strat_comment = strategy_summary_comment(&analysis.strategy);

    writeln!(
        s,
        r#"/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

{imp_lines}
/-!
# Automated Equivalence & Transfer Certificate for `{cert}`

Source reference: `{src_fn}` (`{src_atom}`)
Target binary:    `{bin_fn}` (`{bin_atom}`)
{strat_comment}

Auto-generated deterministically by `tools/arm64-decompile --prove-equiv`.
All theorems are kernel-checked via `ProofLib.VDec.Transfer.AutoEquiv` with standard Lean axioms.
-/

set_option autoImplicit false

namespace {ns}

open {open_line}
"#,
        imp_lines = imp_lines,
        cert = cert,
        src_fn = src_meta.fn_name,
        src_atom = src_meta.atom_expr,
        bin_fn = bin_meta.fn_name,
        bin_atom = bin_meta.atom_expr,
        strat_comment = strat_comment,
        ns = cfg.namespace,
        open_line = open_line,
    )
    .unwrap();

    let arg_names: Vec<String> = (0..analysis.arg_count).map(|i| format!("x{}", i)).collect();
    let arg_binders = if arg_names.is_empty() {
        String::new()
    } else {
        format!("({} : BitVec 64)", arg_names.join(" "))
    };
    let rb_args = fmt_reg_args_rb(analysis.arg_count);

    match &analysis.strategy {
        EquivStrategy::AcyclicPure { uses_mem: false } => {
            emit_acyclic_pure_reg(
                &mut s,
                &cert,
                src_ir,
                src_meta,
                bin_ir,
                bin_meta,
                analysis,
                &arg_names,
                &arg_binders,
                &rb_args,
            );
        }
        EquivStrategy::AcyclicPure { uses_mem: true } => {
            emit_acyclic_pure_ro(
                &mut s,
                &cert,
                src_ir,
                src_meta,
                bin_ir,
                bin_meta,
                analysis,
                &arg_names,
                &arg_binders,
                &rb_args,
            );
        }
        EquivStrategy::StructuralMProg { is_cyclic: false } => {
            emit_acyclic_mprog(
                &mut s,
                &cert,
                src_ir,
                src_meta,
                bin_ir,
                bin_meta,
                analysis,
                &arg_names,
                &arg_binders,
                &rb_args,
            );
        }
        EquivStrategy::LockstepLoop { .. } | EquivStrategy::StructuralMProg { is_cyclic: true } => {
            emit_lockstep_loop_cert(&mut s, &cert, bin_meta, analysis);
        }
        EquivStrategy::LicmHoist(info) => {
            emit_licm_hoist_cert(&mut s, &cert, bin_meta, analysis, info);
        }
        EquivStrategy::LoopUnroll {
            factor,
            has_epilogue_loop,
        } => {
            emit_loop_unroll_cert(&mut s, &cert, bin_meta, analysis, *factor, *has_epilogue_loop);
        }
        EquivStrategy::CalleeInline { inlined_syms } => {
            emit_callee_inline_cert(&mut s, &cert, bin_meta, analysis, inlined_syms);
        }
    }

    writeln!(s, "end {}", cfg.namespace).unwrap();
    s
}

#[allow(clippy::too_many_arguments)]
fn emit_acyclic_pure_reg(
    s: &mut String,
    cert: &str,
    src_ir: &IrFn,
    src_meta: &EquivFnMeta,
    bin_ir: &IrFn,
    bin_meta: &EquivFnMeta,
    analysis: &EquivAnalysis,
    arg_names: &[String],
    arg_binders: &str,
    rb_args: &[String],
) {
    let mut unfold_list =
        collect_pure_unfold_names(&src_meta.fn_name, src_ir, &analysis.src_cfg.reachable_blocks);
    unfold_list.extend(collect_pure_unfold_names(
        &bin_meta.fn_name,
        bin_ir,
        &analysis.bin_cfg.reachable_blocks,
    ));

    let src_call = if arg_names.is_empty() {
        format!("{}Pure", src_meta.fn_name)
    } else {
        format!("{}Pure {}", src_meta.fn_name, arg_names.join(" "))
    };
    let bin_call = if arg_names.is_empty() {
        format!("{}Pure", bin_meta.fn_name)
    } else {
        format!("{}Pure {}", bin_meta.fn_name, arg_names.join(" "))
    };

    let binder_sep = if arg_binders.is_empty() { "" } else { " " };
    writeln!(
        s,
        "public theorem {cert}_pure_equiv{sep}{binders} :\n    {src_call} = {bin_call} := by\n  dsimp only [{unfolds}]\n  vdec_tv_pure\n",
        cert = cert,
        sep = binder_sep,
        binders = arg_binders,
        src_call = src_call,
        bin_call = bin_call,
        unfolds = unfold_list.join(", "),
    )
    .unwrap();

    let src_rb_call = if rb_args.is_empty() {
        format!("{}Pure", src_meta.fn_name)
    } else {
        format!("{}Pure {}", src_meta.fn_name, rb_args.join(" "))
    };
    let bin_rb_call = if rb_args.is_empty() {
        format!("{}Pure", bin_meta.fn_name)
    } else {
        format!("{}Pure {}", bin_meta.fn_name, rb_args.join(" "))
    };
    let rb_sp = if rb_args.is_empty() {
        String::new()
    } else {
        format!(" {}", rb_args.join(" "))
    };
    let bin_fn = &bin_meta.fn_name;
    let bin_atom = &bin_meta.atom_expr;
    let arg_count = analysis.arg_count;
    let bin_max_fuel = bin_ir.blocks.len();

    writeln!(
        s,
        r#"public theorem {cert}_abiCallOk
    {{onExit : ProcessOutcome → Prop}} {{pl : LinkPlacement}} {{ctx : SepProp}} [SepPersistent ctx]
    (preP : MachineRegs → Prop)
    (retFn : MachineRegs → BitVec 64)
    (hctx : ctx ⊢ CodeAtomLoaded {bin_atom} pl)
    (honly : OnlyArgsRets {arg_count} 1
      (pureRegAbiSpec ({bin_fn}Hints.layout.frameSize + {bin_fn}Hints.layout.maxCalleeStack) preP retFn))
    (hsrc : ∀ rb : MachineRegs, preP rb → {src_rb_call} = retFn rb) :
    AbiCallOk onExit (pl.atomAddr {bin_atom}.id) ctx
      (pureRegAbiSpec ({bin_fn}Hints.layout.frameSize + {bin_fn}Hints.layout.maxCalleeStack) preP retFn) :=
  VDec.Transfer.liftFnAtom_autoEquiv_pure_reg
    {bin_atom} {bin_fn}MachCFG {bin_fn}Hints {bin_fn}IR {arg_count}
    preP retFn (fun rb => {bin_rb_call}) (fun _ => {bin_max_fuel})
    hctx {bin_fn}_decompiled {bin_fn}_all64 rfl rfl rfl honly
    (fun rb _ => {bin_fn}Pure_eq (symAddrOfSigs pl {bin_fn}MachCFG.symSigs) []{rb_sp})
    (fun rb hpre => (hsrc rb hpre).symm.trans ({cert}_pure_equiv{rb_sp}))
"#,
        cert = cert,
        bin_atom = bin_atom,
        bin_fn = bin_fn,
        arg_count = arg_count,
        bin_max_fuel = bin_max_fuel,
        src_rb_call = src_rb_call,
        bin_rb_call = bin_rb_call,
        rb_sp = rb_sp,
    )
    .unwrap();
}

#[allow(clippy::too_many_arguments)]
fn emit_acyclic_pure_ro(
    s: &mut String,
    cert: &str,
    src_ir: &IrFn,
    src_meta: &EquivFnMeta,
    bin_ir: &IrFn,
    bin_meta: &EquivFnMeta,
    analysis: &EquivAnalysis,
    arg_names: &[String],
    arg_binders: &str,
    rb_args: &[String],
) {
    let mut unfold_list =
        collect_pure_unfold_names(&src_meta.fn_name, src_ir, &analysis.src_cfg.reachable_blocks);
    unfold_list.extend(collect_pure_unfold_names(
        &bin_meta.fn_name,
        bin_ir,
        &analysis.bin_cfg.reachable_blocks,
    ));

    let fmt_ro_call = |meta: &EquivFnMeta, sym_e: &str, ro_e: &str, args: &[String]| -> String {
        if meta.pure_elig.pure_is_monadic {
            if args.is_empty() {
                format!("{}Pure {} {}", meta.fn_name, sym_e, ro_e)
            } else {
                format!("{}Pure {} {} {}", meta.fn_name, sym_e, ro_e, args.join(" "))
            }
        } else if args.is_empty() {
            format!("some ({}Pure)", meta.fn_name)
        } else {
            format!("some ({}Pure {})", meta.fn_name, args.join(" "))
        }
    };

    let src_call = fmt_ro_call(src_meta, "symAddr", "ro", arg_names);
    let bin_call = fmt_ro_call(bin_meta, "symAddr", "ro", arg_names);
    let extra_binders = if arg_binders.is_empty() {
        String::new()
    } else {
        format!(" {}", arg_binders)
    };

    writeln!(
        s,
        "public theorem {cert}_pure_equiv (symAddr : SymId → BitVec 64) (ro : List ReadRegion){extra_binders} :\n    {src_call} = {bin_call} := by\n  dsimp only [{unfolds}]\n  vdec_tv_pure\n",
        cert = cert,
        extra_binders = extra_binders,
        src_call = src_call,
        bin_call = bin_call,
        unfolds = unfold_list.join(", "),
    )
    .unwrap();

    let bin_fn = &bin_meta.fn_name;
    let bin_atom = &bin_meta.atom_expr;
    let arg_count = analysis.arg_count;
    let bin_max_fuel = bin_ir.blocks.len();
    let sym_rb = format!("(symAddrOfSigs pl {}MachCFG.symSigs)", bin_fn);
    let ro_rb = "(sepRegionsToMem (regsOf rb))";
    let src_rb_call = fmt_ro_call(src_meta, &sym_rb, ro_rb, rb_args);
    let rb_sp = if rb_args.is_empty() {
        String::new()
    } else {
        format!(" {}", rb_args.join(" "))
    };

    if bin_meta.pure_elig.pure_is_monadic {
        let bin_rb_call = format!("{}Pure {} {}{}", bin_fn, sym_rb, ro_rb, rb_sp);
        writeln!(
            s,
            r#"public theorem {cert}_abiCallOk
    {{onExit : ProcessOutcome → Prop}} {{pl : LinkPlacement}} {{ctx : SepProp}} [SepPersistent ctx]
    (preP : MachineRegs → Prop)
    (regsOf : MachineRegs → List SepRegion)
    (retFn : MachineRegs → BitVec 64)
    (hctx : ctx ⊢ CodeAtomLoaded {bin_atom} pl)
    (honly : OnlyArgsRets {arg_count} 1
      (pureAbiSpec ({bin_fn}Hints.layout.frameSize + {bin_fn}Hints.layout.maxCalleeStack) preP regsOf retFn))
    (hsrc : ∀ rb : MachineRegs, preP rb → {src_rb_call} = some (retFn rb)) :
    AbiCallOk onExit (pl.atomAddr {bin_atom}.id) ctx
      (pureAbiSpec ({bin_fn}Hints.layout.frameSize + {bin_fn}Hints.layout.maxCalleeStack) preP regsOf retFn) :=
  VDec.Transfer.liftFnAtom_autoEquiv_pure_opt
    {bin_atom} {bin_fn}MachCFG {bin_fn}Hints {bin_fn}IR {arg_count}
    preP regsOf retFn (fun rb => {bin_rb_call}) (fun _ => {bin_max_fuel})
    hctx {bin_fn}_decompiled {bin_fn}_all64 rfl rfl rfl honly
    (fun rb _ => {bin_fn}Pure_eq {sym_rb} {ro_rb}{rb_sp})
    (fun rb hpre => ({cert}_pure_equiv {sym_rb} {ro_rb}{rb_sp}).symm.trans (hsrc rb hpre))
"#,
            cert = cert,
            bin_atom = bin_atom,
            bin_fn = bin_fn,
            arg_count = arg_count,
            bin_max_fuel = bin_max_fuel,
            src_rb_call = src_rb_call,
            bin_rb_call = bin_rb_call,
            sym_rb = sym_rb,
            ro_rb = ro_rb,
            rb_sp = rb_sp,
        )
        .unwrap();
    } else {
        let bin_rb_call = if rb_args.is_empty() {
            format!("{}Pure", bin_fn)
        } else {
            format!("{}Pure{}", bin_fn, rb_sp)
        };
        writeln!(
            s,
            r#"public theorem {cert}_abiCallOk
    {{onExit : ProcessOutcome → Prop}} {{pl : LinkPlacement}} {{ctx : SepProp}} [SepPersistent ctx]
    (preP : MachineRegs → Prop)
    (regsOf : MachineRegs → List SepRegion)
    (retFn : MachineRegs → BitVec 64)
    (hctx : ctx ⊢ CodeAtomLoaded {bin_atom} pl)
    (honly : OnlyArgsRets {arg_count} 1
      (pureAbiSpec ({bin_fn}Hints.layout.frameSize + {bin_fn}Hints.layout.maxCalleeStack) preP regsOf retFn))
    (hsrc : ∀ rb : MachineRegs, preP rb → {src_rb_call} = some (retFn rb)) :
    AbiCallOk onExit (pl.atomAddr {bin_atom}.id) ctx
      (pureAbiSpec ({bin_fn}Hints.layout.frameSize + {bin_fn}Hints.layout.maxCalleeStack) preP regsOf retFn) :=
  VDec.Transfer.liftFnAtom_autoEquiv_pure
    {bin_atom} {bin_fn}MachCFG {bin_fn}Hints {bin_fn}IR {arg_count}
    preP regsOf retFn (fun rb => {bin_rb_call}) (fun _ => {bin_max_fuel})
    hctx {bin_fn}_decompiled {bin_fn}_all64 rfl rfl rfl honly
    (fun rb _ => {bin_fn}Pure_eq {sym_rb} {ro_rb}{rb_sp})
    (fun rb hpre => Option.some.inj ((hsrc rb hpre).symm.trans ({cert}_pure_equiv {sym_rb} {ro_rb}{rb_sp})))
"#,
            cert = cert,
            bin_atom = bin_atom,
            bin_fn = bin_fn,
            arg_count = arg_count,
            bin_max_fuel = bin_max_fuel,
            src_rb_call = src_rb_call,
            bin_rb_call = bin_rb_call,
            sym_rb = sym_rb,
            ro_rb = ro_rb,
            rb_sp = rb_sp,
        )
        .unwrap();
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_acyclic_mprog(
    s: &mut String,
    cert: &str,
    src_ir: &IrFn,
    src_meta: &EquivFnMeta,
    bin_ir: &IrFn,
    bin_meta: &EquivFnMeta,
    analysis: &EquivAnalysis,
    arg_names: &[String],
    arg_binders: &str,
    rb_args: &[String],
) {
    let mut unfold_list = collect_monadic_unfold_names(
        &src_meta.fn_name,
        src_ir,
        &analysis.src_cfg.reachable_blocks,
        src_meta.monadic_needs_fuel,
    );
    unfold_list.extend(collect_monadic_unfold_names(
        &bin_meta.fn_name,
        bin_ir,
        &analysis.bin_cfg.reachable_blocks,
        bin_meta.monadic_needs_fuel,
    ));

    let src_mon = fmt_monadic_app(src_meta, "callees.symAddr", "ab", None, arg_names);
    let bin_mon = fmt_monadic_app(bin_meta, "callees.symAddr", "ab", None, arg_names);
    let extra_binders = if arg_binders.is_empty() {
        String::new()
    } else {
        format!(" {}", arg_binders)
    };

    writeln!(
        s,
        "public theorem {cert}_mprog_refines (callees : CalleeEnv) (ro : List SepRegion)\n    (ab : AllocaId → BitVec 64){extra_binders} :\n    MProgRefines callees ro ({src_mon}) ({bin_mon}) := by\n  dsimp only [{unfolds}]\n  vdec_tv_mprog\n",
        cert = cert,
        extra_binders = extra_binders,
        src_mon = src_mon,
        bin_mon = bin_mon,
        unfolds = unfold_list.join(", "),
    )
    .unwrap();

    let bin_fn = &bin_meta.fn_name;
    let bin_atom = &bin_meta.atom_expr;
    let arg_count = analysis.arg_count;
    let ret_count = analysis.ret_count;
    let src_rb_mon = fmt_monadic_app(src_meta, "callees.symAddr", "ab", None, rb_args);
    let bin_rb_mon = fmt_monadic_app(bin_meta, "callees.symAddr", "ab", None, rb_args);
    let mon_eq_args = if bin_meta.monadic_needs_fuel {
        if rb_args.is_empty() {
            "callees.symAddr ab".to_string()
        } else {
            format!("callees.symAddr ab {}", rb_args.join(" "))
        }
    } else if rb_args.is_empty() {
        "callees.symAddr ab 0".to_string()
    } else {
        format!("callees.symAddr ab 0 {}", rb_args.join(" "))
    };
    let ref_call_args = if rb_args.is_empty() {
        "callees (roOf rb) ab".to_string()
    } else {
        format!("callees (roOf rb) ab {}", rb_args.join(" "))
    };

    if !bin_meta.has_allocas && !src_meta.monadic_pass_alloca {
        let src_rb_no_ab = fmt_monadic_app(src_meta, "callees.symAddr", "(fun _ => 0#64)", None, rb_args);
        writeln!(
            s,
            r#"public theorem {cert}_abiCallOk
    {{onExit : ProcessOutcome → Prop}} {{pl : LinkPlacement}} {{ctx : SepProp}} [SepPersistent ctx]
    (callees : CalleeEnv) (abiSpec : AbiSpec)
    (roOf : MachineRegs → List SepRegion)
    (rwIn : MachineRegs → List RWRegion)
    (frameIn : MachineRegs → SepProp)
    (fuelOf : MachineRegs → Nat)
    (hctx : ctx ⊢ CodeAtomLoaded {bin_atom} pl)
    (hstack : abiSpec.stackNeed = {bin_fn}Hints.layout.frameSize + {bin_fn}Hints.layout.maxCalleeStack)
    (honly : OnlyArgsRets {arg_count} {ret_count} abiSpec)
    (hcallees : CalleeAbiEnv onExit {bin_atom} pl ctx {bin_fn}Hints.layout.maxCalleeStack {bin_fn}MachCFG.symSigs callees)
    (hpre : ∀ rb : MachineRegs,
      abiSpec.pre rb ⊢ |==> (rwRegionsOwn (rwIn rb) ∗ regionsOwn (roOf rb) ∗ frameIn rb))
    (hsrc : ∀ rb : MachineRegs,
      MProgOk callees (roOf rb)
        (fun rv => abiCallPost abiSpec (readCallArgVals rb {arg_count}) {ret_count} rv)
        ({src_rb_no_ab}) (rwIn rb) (frameIn rb)
        (fun rv _ => abiCallPost abiSpec (readCallArgVals rb {arg_count}) {ret_count} rv))
    (hfuel : ∀ rb : MachineRegs, fuelOf rb = {bin_fn}MonadicMaxFuel) :
    AbiCallOk onExit (pl.atomAddr {bin_atom}.id) ctx abiSpec :=
  VDec.Transfer.liftFnAtom_autoEquiv_monadic
    {bin_atom} {bin_fn}MachCFG {bin_fn}Hints {bin_fn}IR
    callees abiSpec {arg_count} {ret_count}
    roOf rwIn frameIn fuelOf
    (fun rb => {src_rb_no_ab})
    (fun rb ab => {bin_rb_mon})
    hctx {bin_fn}_decompiled {bin_fn}_all64 rfl rfl rfl
    hstack honly hcallees hpre hsrc
    (fun rb ab => {cert}_mprog_refines {ref_call_args})
    (fun rb ab => by rw [hfuel rb]; exact ({bin_fn}Monadic_eq {mon_eq_args}).symm)
"#,
            cert = cert,
            bin_atom = bin_atom,
            bin_fn = bin_fn,
            arg_count = arg_count,
            ret_count = ret_count,
            src_rb_no_ab = src_rb_no_ab,
            bin_rb_mon = bin_rb_mon,
            mon_eq_args = mon_eq_args,
            ref_call_args = ref_call_args,
        )
        .unwrap();
    } else {
        writeln!(
            s,
            r#"public theorem {cert}_abiCallOk
    {{onExit : ProcessOutcome → Prop}} {{pl : LinkPlacement}} {{ctx : SepProp}} [SepPersistent ctx]
    (callees : CalleeEnv) (abiSpec : AbiSpec)
    (roOf : MachineRegs → List SepRegion)
    (rwIn : MachineRegs → List RWRegion)
    (frameIn : MachineRegs → SepProp)
    (fuelOf : MachineRegs → Nat)
    (hctx : ctx ⊢ CodeAtomLoaded {bin_atom} pl)
    (hstack : abiSpec.stackNeed = {bin_fn}Hints.layout.frameSize + {bin_fn}Hints.layout.maxCalleeStack)
    (honly : OnlyArgsRets {arg_count} {ret_count} abiSpec)
    (hcallees : CalleeAbiEnv onExit {bin_atom} pl ctx {bin_fn}Hints.layout.maxCalleeStack {bin_fn}MachCFG.symSigs callees)
    (hpre : ∀ rb : MachineRegs,
      abiSpec.pre rb ⊢ |==> (rwRegionsOwn (rwIn rb) ∗ regionsOwn (roOf rb) ∗ frameIn rb))
    (hsrc : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      MProgOk callees (roOf rb)
        (fun rv => abiCallPost abiSpec (readCallArgVals rb {arg_count}) {ret_count} rv ∗
          allocasUninit ab {bin_fn}IR.allocas 0)
        ({src_rb_mon})
        (allocasToRWRegions ab {bin_fn}IR.allocas 0 ++ rwIn rb)
        (frameIn rb)
        (fun rv _ => abiCallPost abiSpec (readCallArgVals rb {arg_count}) {ret_count} rv ∗
          allocasUninit ab {bin_fn}IR.allocas 0))
    (hfuel : ∀ rb : MachineRegs, fuelOf rb = {bin_fn}MonadicMaxFuel) :
    AbiCallOk onExit (pl.atomAddr {bin_atom}.id) ctx abiSpec := by
  refine VDec.Transfer.liftFnAtom_transfer_monadic_sound
    {bin_atom} {bin_fn}MachCFG {bin_fn}Hints {bin_fn}IR
    callees abiSpec {arg_count} {ret_count}
    roOf rwIn frameIn fuelOf
    (fun rb ab => {src_rb_mon})
    hctx {bin_fn}_decompiled {bin_fn}_all64 rfl rfl rfl
    hstack honly hcallees hpre hsrc ?_
  intro rb ab
  rw [hfuel rb]
  exact VDec.Transfer.MProgRefines.of_eq_right
    ({bin_fn}Monadic_eq {mon_eq_args}).symm
    ({cert}_mprog_refines {ref_call_args})
"#,
            cert = cert,
            bin_atom = bin_atom,
            bin_fn = bin_fn,
            arg_count = arg_count,
            ret_count = ret_count,
            src_rb_mon = src_rb_mon,
            mon_eq_args = mon_eq_args,
            ref_call_args = ref_call_args,
        )
        .unwrap();
    }
}

fn emit_monadic_abi_transfer_template(
    s: &mut String,
    cert: &str,
    bin_meta: &EquivFnMeta,
    analysis: &EquivAnalysis,
) {
    let bin_fn = &bin_meta.fn_name;
    let bin_atom = &bin_meta.atom_expr;
    let arg_count = analysis.arg_count;
    let ret_count = analysis.ret_count;

    if !bin_meta.has_allocas {
        writeln!(
            s,
            r#"public theorem {cert}_abiCallOk
    {{onExit : ProcessOutcome → Prop}} {{pl : LinkPlacement}} {{ctx : SepProp}} [SepPersistent ctx]
    (callees : CalleeEnv) (abiSpec : AbiSpec)
    (roOf : MachineRegs → List SepRegion)
    (rwIn : MachineRegs → List RWRegion)
    (frameIn : MachineRegs → SepProp)
    (fuelOf : MachineRegs → Nat)
    (srcProg : MachineRegs → MProg (List Val))
    (binHigh : MachineRegs → (AllocaId → BitVec 64) → MProg (List Val))
    (hctx : ctx ⊢ CodeAtomLoaded {bin_atom} pl)
    (hstack : abiSpec.stackNeed = {bin_fn}Hints.layout.frameSize + {bin_fn}Hints.layout.maxCalleeStack)
    (honly : OnlyArgsRets {arg_count} {ret_count} abiSpec)
    (hcallees : CalleeAbiEnv onExit {bin_atom} pl ctx {bin_fn}Hints.layout.maxCalleeStack {bin_fn}MachCFG.symSigs callees)
    (hpre : ∀ rb : MachineRegs,
      abiSpec.pre rb ⊢ |==> (rwRegionsOwn (rwIn rb) ∗ regionsOwn (roOf rb) ∗ frameIn rb))
    (hsrc : ∀ rb : MachineRegs,
      MProgOk callees (roOf rb)
        (fun rv => abiCallPost abiSpec (readCallArgVals rb {arg_count}) {ret_count} rv)
        (srcProg rb) (rwIn rb) (frameIn rb)
        (fun rv _ => abiCallPost abiSpec (readCallArgVals rb {arg_count}) {ret_count} rv))
    (href : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      MProgRefines callees (roOf rb) (srcProg rb) (binHigh rb ab))
    (hBinHigh : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      binHigh rb ab =
        evalMonadicFuel {bin_fn}IR callees.symAddr ab (fuelOf rb) {bin_fn}IR.entry
          (readCallArgVals rb {arg_count}) := by intro _ _; rfl) :
    AbiCallOk onExit (pl.atomAddr {bin_atom}.id) ctx abiSpec :=
  VDec.Transfer.liftFnAtom_autoEquiv_monadic
    {bin_atom} {bin_fn}MachCFG {bin_fn}Hints {bin_fn}IR
    callees abiSpec {arg_count} {ret_count}
    roOf rwIn frameIn fuelOf srcProg binHigh
    hctx {bin_fn}_decompiled {bin_fn}_all64 rfl rfl rfl
    hstack honly hcallees hpre hsrc href hBinHigh
"#,
            cert = cert,
            bin_atom = bin_atom,
            bin_fn = bin_fn,
            arg_count = arg_count,
            ret_count = ret_count,
        )
        .unwrap();
    } else {
        writeln!(
            s,
            r#"public theorem {cert}_abiCallOk
    {{onExit : ProcessOutcome → Prop}} {{pl : LinkPlacement}} {{ctx : SepProp}} [SepPersistent ctx]
    (callees : CalleeEnv) (abiSpec : AbiSpec)
    (roOf : MachineRegs → List SepRegion)
    (rwIn : MachineRegs → List RWRegion)
    (frameIn : MachineRegs → SepProp)
    (postFrame : MachineRegs → List Val → List RWRegion → SepProp)
    (fuelOf : MachineRegs → Nat)
    (srcProg : MachineRegs → MProg (List Val))
    (binHigh : MachineRegs → (AllocaId → BitVec 64) → MProg (List Val))
    (hctx : ctx ⊢ CodeAtomLoaded {bin_atom} pl)
    (hstack : abiSpec.stackNeed = {bin_fn}Hints.layout.frameSize + {bin_fn}Hints.layout.maxCalleeStack)
    (honly : OnlyArgsRets {arg_count} {ret_count} abiSpec)
    (hcallees : CalleeAbiEnv onExit {bin_atom} pl ctx {bin_fn}Hints.layout.maxCalleeStack {bin_fn}MachCFG.symSigs callees)
    (hpre : ∀ rb : MachineRegs,
      abiSpec.pre rb ⊢ |==> (rwRegionsOwn (rwIn rb) ∗ regionsOwn (roOf rb) ∗ frameIn rb))
    (hsrc : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      MProgOk callees (roOf rb)
        (fun rv => abiCallPost abiSpec (readCallArgVals rb {arg_count}) {ret_count} rv ∗
          allocasUninit ab {bin_fn}IR.allocas 0)
        (srcProg rb) (rwIn rb) (frameIn rb)
        (fun rv rwSrc' => rwRegionsOwn rwSrc' ∗ regionsOwn (roOf rb) ∗ postFrame rb rv rwSrc'))
    (hpost : ∀ (rb : MachineRegs) (rv : List Val) (rwSrc' : List RWRegion),
      rwRegionsOwn rwSrc' ∗ regionsOwn (roOf rb) ∗ postFrame rb rv rwSrc' ⊢
        |==> abiCallPost abiSpec (readCallArgVals rb {arg_count}) {ret_count} rv)
    (hsim : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      MProgSim callees (roOf rb)
        (fun rwSrc rwBin =>
          AllocaRegionsMatch ab {bin_fn}IR.allocas rwBin ∧ rwBin.drop {bin_fn}IR.allocas.length = rwSrc)
        (srcProg rb) (binHigh rb ab))
    (hBinHigh : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      binHigh rb ab =
        evalMonadicFuel {bin_fn}IR callees.symAddr ab (fuelOf rb) {bin_fn}IR.entry
          (readCallArgVals rb {arg_count}) := by intro _ _; rfl) :
    AbiCallOk onExit (pl.atomAddr {bin_atom}.id) ctx abiSpec :=
  VDec.Transfer.liftFnAtom_autoEquiv_monadic_sim
    {bin_atom} {bin_fn}MachCFG {bin_fn}Hints {bin_fn}IR
    callees abiSpec {arg_count} {ret_count}
    roOf rwIn frameIn postFrame fuelOf srcProg binHigh
    hctx {bin_fn}_decompiled {bin_fn}_all64 rfl rfl rfl
    hstack honly hcallees hpre hsrc hpost hsim hBinHigh
"#,
            cert = cert,
            bin_atom = bin_atom,
            bin_fn = bin_fn,
            arg_count = arg_count,
            ret_count = ret_count,
        )
        .unwrap();
    }
}

fn emit_lockstep_loop_cert(
    s: &mut String,
    cert: &str,
    bin_meta: &EquivFnMeta,
    analysis: &EquivAnalysis,
) {
    writeln!(
        s,
        r#"public theorem {cert}_loop_refines
    {{σ ρ : Type}} (callees : CalleeEnv) (ro : List SepRegion)
    (stepSrc stepBin : σ → MProg (VDec.High.LoopStep σ ρ))
    (hstep : ∀ st, MProgRefines callees ro (stepSrc st) (stepBin st))
    (fuel : Nat) (st : σ) :
    MProgRefines callees ro
      (VDec.High.whileStepM stepSrc fuel st)
      (VDec.High.whileStepM stepBin fuel st) :=
  VDec.Transfer.sim_whileStepM_lockstep callees ro stepSrc stepBin hstep fuel st
"#,
        cert = cert,
    )
    .unwrap();
    emit_monadic_abi_transfer_template(s, cert, bin_meta, analysis);
}

fn emit_licm_hoist_cert(
    s: &mut String,
    cert: &str,
    bin_meta: &EquivFnMeta,
    analysis: &EquivAnalysis,
    info: &LicmHoistInfo,
) {
    let primary_width = info
        .hoisted_widths
        .first()
        .copied()
        .unwrap_or(MemWidth::X64);
    let width_ctor = match primary_width {
        MemWidth::B8 => ".B8",
        MemWidth::H16 => ".H16",
        MemWidth::W32 => ".W32",
        MemWidth::X64 => ".X64",
    };

    writeln!(
        s,
        r#"public theorem {cert}_licm_refines
    {{σ ρ : Type}} (callees : CalleeEnv) (ro : List SepRegion)
    (addr : BitVec 64) (bs : List (BitVec 8))
    (stepSrc : σ → MProg (VDec.High.LoopStep σ ρ))
    (stepBin : List (BitVec 8) → σ → MProg (VDec.High.LoopStep σ ρ))
    (hro : readMemRegions (sepRegionsToMem ro) addr {width_ctor} = some bs)
    (hstep : ∀ s, MProgRefines callees ro (stepSrc s) (stepBin bs s))
    (fuel : Nat) (st : σ) :
    MProgRefines callees ro
      (VDec.High.whileStepM stepSrc fuel st)
      ((MProg.load addr {width_ctor}).bind fun bs' => VDec.High.whileStepM (stepBin bs') fuel st) :=
  VDec.Transfer.sim_licm_hoist_whileStepM_ro callees ro addr {width_ctor} bs stepSrc stepBin hro hstep fuel st
"#,
        cert = cert,
        width_ctor = width_ctor,
    )
    .unwrap();
    emit_monadic_abi_transfer_template(s, cert, bin_meta, analysis);
}

fn emit_loop_unroll_cert(
    s: &mut String,
    cert: &str,
    bin_meta: &EquivFnMeta,
    analysis: &EquivAnalysis,
    factor: usize,
    has_epilogue_loop: bool,
) {
    writeln!(
        s,
        r#"-- Detected {factor}x loop unrolling (epilogue loop present: {has_epilogue_loop}).
public theorem {cert}_unroll_refines
    {{σ : Type}} (callees : CalleeEnv) (ro : List SepRegion)
    (n : Nat)
    (stepSrc : Nat → σ → MProg σ)
    (stepChunk : Nat → σ → MProg σ)
    (stepRem : Nat → σ → MProg σ)
    (hchunk : ∀ q st, q < n / {factor} →
      MProgRefines callees ro (forRangeFromM (q * {factor}) {factor} stepSrc st) (stepChunk q st))
    (hrem : ∀ i st, (n / {factor}) * {factor} ≤ i → i < n →
      MProgRefines callees ro (stepSrc i st) (stepRem i st))
    (st : σ) :
    MProgRefines callees ro
      (forRangeM n stepSrc st)
      ((forRangeM (n / {factor}) stepChunk st).bind
        (forRangeFromM ((n / {factor}) * {factor}) (n % {factor}) stepRem)) :=
  VDec.Transfer.sim_forRangeM_unroll_k_auto callees ro n {factor} (by decide) stepSrc stepChunk stepRem hchunk hrem st
"#,
        cert = cert,
        factor = factor,
        has_epilogue_loop = has_epilogue_loop,
    )
    .unwrap();
    emit_monadic_abi_transfer_template(s, cert, bin_meta, analysis);
}

fn emit_callee_inline_cert(
    s: &mut String,
    cert: &str,
    bin_meta: &EquivFnMeta,
    analysis: &EquivAnalysis,
    inlined_syms: &[String],
) {
    writeln!(
        s,
        r#"-- Detected inlined callee symbol(s): {syms}.
public theorem {cert}_inline_refines
    (callees : CalleeEnv) (ro : List SepRegion)
    (sym : SymId) (args : List Val) (rc : Nat)
    (bodyInlined : MProg (List Val))
    (hbody : ∀ (spec : IRCallSpec) (rw : List RWRegion) (P R : SepProp),
      callees.hasCall sym spec →
      (rwRegionsOwn rw ∗ regionsOwn ro ∗ P ⊢ |==> (spec.pre args ∗ R)) →
      MProgOk callees ro (fun _ => ⌜False⌝) bodyInlined rw P
        (fun rv _ => ⌜rv.length = rc ∧ ∀ v ∈ rv, ∃ x : BitVec 64, v = .i64 x⌝ ∗
          spec.post args rv ∗ R)) :
    MProgRefines callees ro (MProg.doCall sym args rc) bodyInlined :=
  VDec.Transfer.sim_inline_callee_auto callees ro sym args rc bodyInlined hbody
"#,
        syms = inlined_syms.join(", "),
        cert = cert,
    )
    .unwrap();
    emit_monadic_abi_transfer_template(s, cert, bin_meta, analysis);
}

// ---------------------------------------------------------------------------
// Unit Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    fn mk_pure_add_mul_pair() -> (IrFn, IrFn) {
        // src (-O0): (x0 + x1) * 2
        let src = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![BasicBlock {
                id: 0,
                params: vec![ParamTy::I64, ParamTy::I64],
                ops: vec![
                    Op::Pure(PureOp::Add64, vec![1, 0]),     // v0 = p0 + p1
                    Op::Pure(PureOp::Const64(2), vec![]),    // v1 = 2
                    Op::Pure(PureOp::Mul64, vec![1, 0]),     // v2 = v0 * 2
                ],
                term: Term::Ret(vec![0]),
            }],
        };
        // bin (-O2): (x0 << 1) + (x1 << 1)
        let bin = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![BasicBlock {
                id: 0,
                params: vec![ParamTy::I64, ParamTy::I64],
                ops: vec![
                    Op::Pure(PureOp::Shl64Imm(1), vec![1]),  // v0 = p0 << 1
                    Op::Pure(PureOp::Shl64Imm(1), vec![1]),  // v1 = p1 << 1
                    Op::Pure(PureOp::Add64, vec![1, 0]),     // v2 = v0 + v1
                ],
                term: Term::Ret(vec![0]),
            }],
        };
        (src, bin)
    }

    fn mk_pure_ro_load_pair() -> (IrFn, IrFn) {
        // src: load64(p0) + load64(p0)
        let src = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![BasicBlock {
                id: 0,
                params: vec![ParamTy::I64],
                ops: vec![
                    Op::Load {
                        width: MemWidth::X64,
                        signed: false,
                        out64: true,
                        addr: 0,
                    },
                    Op::Load {
                        width: MemWidth::X64,
                        signed: false,
                        out64: true,
                        addr: 1,
                    },
                    Op::Pure(PureOp::Add64, vec![1, 0]),
                ],
                term: Term::Ret(vec![0]),
            }],
        };
        // bin (-O2 CSE): let v = load64(p0); v << 1
        let bin = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![BasicBlock {
                id: 0,
                params: vec![ParamTy::I64],
                ops: vec![
                    Op::Load {
                        width: MemWidth::X64,
                        signed: false,
                        out64: true,
                        addr: 0,
                    },
                    Op::Pure(PureOp::Shl64Imm(1), vec![0]),
                ],
                term: Term::Ret(vec![0]),
            }],
        };
        (src, bin)
    }

    fn mk_simple_loop_ir(loads_in_pre: usize, loads_in_body: usize, stride: u64) -> IrFn {
        // Block 0 (preheader): optional loads, jump to block 1 (p0=ptr, p1=n, acc=0)
        let mut pre_ops = Vec::new();
        for _ in 0..loads_in_pre {
            pre_ops.push(Op::Load {
                width: MemWidth::X64,
                signed: false,
                out64: true,
                addr: pre_ops.len() + 1, // p0
            });
        }
        pre_ops.push(Op::Pure(PureOp::Const64(0), vec![])); // acc = 0
        let pre_env_len = 2 + pre_ops.len();
        let b0 = BasicBlock {
            id: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ops: pre_ops,
            term: Term::Jump {
                target: 1,
                args: vec![pre_env_len - 1, pre_env_len - 2, 0], // p0, p1, acc=0
            },
        };
        // Block 1 (loop header): (ptr, rem, acc)
        // loads_in_body loads, acc += load, rem -= stride, ptr += stride * 8, condbr rem != 0 -> b1 else b2
        let mut body_ops = Vec::new();
        let mut env_len = 3usize; // p0=ptr (idx 0), p1=rem (idx 1), p2=acc (idx 2)
        let mut acc_idx = 2usize;
        for _ in 0..loads_in_body {
            let ptr_db = env_len - 1; // idx 0
            body_ops.push(Op::Load {
                width: MemWidth::X64,
                signed: false,
                out64: true,
                addr: ptr_db,
            });
            env_len += 1;
            let acc_db = env_len - 1 - acc_idx;
            body_ops.push(Op::Pure(PureOp::Add64, vec![acc_db, 0]));
            acc_idx = env_len;
            env_len += 1;
        }
        // rem' = rem - stride
        body_ops.push(Op::Pure(PureOp::Const64(stride), vec![]));
        env_len += 1;
        let rem_db = env_len - 1 - 1;
        body_ops.push(Op::Pure(PureOp::Sub64, vec![rem_db, 0]));
        let new_rem_idx = env_len;
        env_len += 1;
        // ptr' = ptr + stride * 8
        body_ops.push(Op::Pure(PureOp::Const64(stride * 8), vec![]));
        env_len += 1;
        let ptr_db = env_len - 1;
        body_ops.push(Op::Pure(PureOp::Add64, vec![ptr_db, 0]));
        let new_ptr_idx = env_len;
        env_len += 1;

        let b1 = BasicBlock {
            id: 1,
            params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64],
            ops: body_ops,
            term: Term::CondBr {
                cond: Cond::NeZero64(env_len - 1 - new_rem_idx),
                t_bid: 1,
                t_args: vec![
                    env_len - 1 - new_ptr_idx,
                    env_len - 1 - new_rem_idx,
                    env_len - 1 - acc_idx,
                ],
                f_bid: 2,
                f_args: vec![env_len - 1 - acc_idx],
            },
        };
        let b2 = BasicBlock {
            id: 2,
            params: vec![ParamTy::I64],
            ops: vec![],
            term: Term::Ret(vec![0]),
        };
        IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![b0, b1, b2],
        }
    }

    fn assert_no_forbidden_tokens(lean: &str) {
        assert!(!lean.contains("sorry"), "emitted Lean must not contain sorry");
        assert!(
            !lean.contains("bv_decide"),
            "emitted Lean must not contain bv_decide"
        );
        assert!(
            !lean.contains("bv_oracle"),
            "emitted Lean must not contain bv_oracle"
        );
        assert!(
            !lean.contains("z3"),
            "emitted Lean must not reference z3"
        );
        assert!(lean.contains("module\n"), "emitted Lean must be a module");
        assert!(
            lean.contains("Apache License, Version 2.0"),
            "emitted Lean must include Apache 2.0 header"
        );
    }

    #[test]
    fn classifies_and_emits_acyclic_pure_reg_and_z3_checks() {
        let (src, bin) = mk_pure_add_mul_pair();
        let src_meta = EquivFnMeta::from_ir("addMulO0", "addMulO0Atom", &src, vec![]);
        let bin_meta = EquivFnMeta::from_ir("addMulO2", "addMulO2Atom", &bin, vec![]);

        let analysis = analyze_equiv_pair(&src, &src_meta, &bin, &bin_meta).unwrap();
        assert_eq!(
            analysis.strategy,
            EquivStrategy::AcyclicPure { uses_mem: false }
        );

        let lean = emit_equiv_module(
            &EquivEmitConfig {
                namespace: "Test.Equiv",
                cert_name: "addMulEquiv",
                src_decomp_import: "Test.AddMulO0Decomp",
                bin_decomp_import: "Test.AddMulO2Decomp",
                extra_imports: &[],
                extra_opens: &[],
                src_decomp_ns: None,
                bin_decomp_ns: None,
            },
            &src,
            &src_meta,
            &bin,
            &bin_meta,
            &analysis,
        );
        assert_no_forbidden_tokens(&lean);
        assert!(lean.contains("public import ProofLib.VDec.Transfer.AutoEquiv"));
        assert!(lean.contains("public theorem addMulEquiv_pure_equiv"));
        assert!(lean.contains("addMulO0Pure x0 x1 = addMulO2Pure x0 x1"));
        assert!(lean.contains("vdec_tv_pure"));
        assert!(lean.contains("public theorem addMulEquiv_abiCallOk"));
        assert!(lean.contains("VDec.Transfer.liftFnAtom_autoEquiv_pure_reg"));

        // Off-kernel Z3 pre-check: equivalent pair must return Equivalent (or Skipped if z3 absent).
        match z3_check_acyclic_pure(&src, &bin) {
            Z3CheckResult::Equivalent => {}
            Z3CheckResult::Skipped(r) if r.contains("not found") => {}
            other => panic!("expected Z3 Equivalent for algebraic identity, got {:?}", other),
        }

        // Buggy binary returning (x0 + x1) * 3 must be caught as a Counterexample by Z3!
        let mut buggy_bin = src.clone();
        buggy_bin.blocks[0].ops[1] = Op::Pure(PureOp::Const64(3), vec![]);
        match z3_check_acyclic_pure(&src, &buggy_bin) {
            Z3CheckResult::Counterexample(cex) => {
                assert!(
                    cex.contains("src_ret") && cex.contains("bin_ret"),
                    "counterexample should report src_ret and bin_ret, got: {}",
                    cex
                );
            }
            Z3CheckResult::Skipped(r) if r.contains("not found") => {}
            other => panic!("expected Z3 Counterexample for buggy pair, got {:?}", other),
        }
    }

    #[test]
    fn classifies_and_emits_acyclic_pure_ro_and_z3_checks() {
        let (src, bin) = mk_pure_ro_load_pair();
        let src_meta = EquivFnMeta::from_ir("roSumO0", "roSumO0Atom", &src, vec![]);
        let bin_meta = EquivFnMeta::from_ir("roSumO2", "roSumO2Atom", &bin, vec![]);

        let analysis = analyze_equiv_pair(&src, &src_meta, &bin, &bin_meta).unwrap();
        assert_eq!(
            analysis.strategy,
            EquivStrategy::AcyclicPure { uses_mem: true }
        );

        let lean = emit_equiv_module(
            &EquivEmitConfig {
                namespace: "Test.Equiv",
                cert_name: "roSumEquiv",
                src_decomp_import: "Test.RoSumO0Decomp",
                bin_decomp_import: "Test.RoSumO2Decomp",
                extra_imports: &[],
                extra_opens: &[],
                src_decomp_ns: None,
                bin_decomp_ns: None,
            },
            &src,
            &src_meta,
            &bin,
            &bin_meta,
            &analysis,
        );
        assert_no_forbidden_tokens(&lean);
        assert!(lean.contains("public theorem roSumEquiv_pure_equiv"));
        assert!(lean.contains("(ro : List ReadRegion)"));
        assert!(lean.contains("vdec_tv_pure"));
        assert!(lean.contains("VDec.Transfer.liftFnAtom_autoEquiv_pure"));

        match z3_check_acyclic_pure(&src, &bin) {
            Z3CheckResult::Equivalent => {}
            Z3CheckResult::Skipped(r) if r.contains("not found") => {}
            other => panic!("expected Z3 Equivalent for RO load CSE, got {:?}", other),
        }
    }

    #[test]
    fn classifies_licm_hoist_and_emits_cert() {
        // src: 0 loads in preheader, 2 loads in loop body.
        // bin: 1 hoisted load in preheader, 1 load in loop body.
        let src = mk_simple_loop_ir(0, 2, 1);
        let bin = mk_simple_loop_ir(1, 1, 1);
        let src_meta = EquivFnMeta::from_ir("licmO0", "licmO0Atom", &src, vec![]);
        let bin_meta = EquivFnMeta::from_ir("licmO2", "licmO2Atom", &bin, vec![]);

        let analysis = analyze_equiv_pair(&src, &src_meta, &bin, &bin_meta).unwrap();
        match &analysis.strategy {
            EquivStrategy::LicmHoist(info) => {
                assert_eq!(info.hoisted_widths, vec![MemWidth::X64]);
                assert_eq!(info.src_body_loads, 2);
                assert_eq!(info.bin_body_loads, 1);
                assert_eq!(info.src_preheader_loads, 0);
                assert_eq!(info.bin_preheader_loads, 1);
            }
            other => panic!("expected LicmHoist, got {:?}", other),
        }

        let lean = emit_equiv_module(
            &EquivEmitConfig {
                namespace: "Test.Equiv",
                cert_name: "licmEquiv",
                src_decomp_import: "Test.LicmO0Decomp",
                bin_decomp_import: "Test.LicmO2Decomp",
                extra_imports: &[],
                extra_opens: &[],
                src_decomp_ns: None,
                bin_decomp_ns: None,
            },
            &src,
            &src_meta,
            &bin,
            &bin_meta,
            &analysis,
        );
        assert_no_forbidden_tokens(&lean);
        assert!(lean.contains("sim_licm_hoist_whileStepM_ro"));
        assert!(lean.contains("liftFnAtom_autoEquiv_monadic"));
        // Cyclic CFG must be Skipped by Z3 pre-check.
        assert!(matches!(
            z3_check_acyclic_pure(&src, &bin),
            Z3CheckResult::Skipped(_)
        ));
    }

    #[test]
    fn classifies_unroll_2x_and_4x_and_lockstep_and_emits_certs() {
        let src = mk_simple_loop_ir(0, 1, 1);
        let bin_2x = mk_simple_loop_ir(0, 2, 2);
        let bin_4x = mk_simple_loop_ir(0, 4, 4);
        let bin_1x = mk_simple_loop_ir(0, 1, 1);

        let src_meta = EquivFnMeta::from_ir("loopO0", "loopO0Atom", &src, vec![]);

        for (k, bin) in [(2usize, bin_2x), (4usize, bin_4x)] {
            let bin_meta = EquivFnMeta::from_ir("loopO2", "loopO2Atom", &bin, vec![]);
            let analysis = analyze_equiv_pair(&src, &src_meta, &bin, &bin_meta).unwrap();
            assert_eq!(
                analysis.strategy,
                EquivStrategy::LoopUnroll {
                    factor: k,
                    has_epilogue_loop: false
                }
            );
            let lean = emit_equiv_module(
                &EquivEmitConfig {
                    namespace: "Test.Equiv",
                    cert_name: "loopEquiv",
                    src_decomp_import: "Test.LoopO0Decomp",
                    bin_decomp_import: "Test.LoopO2Decomp",
                    extra_imports: &[],
                    extra_opens: &[],
                    src_decomp_ns: None,
                    bin_decomp_ns: None,
                },
                &src,
                &src_meta,
                &bin,
                &bin_meta,
                &analysis,
            );
            assert_no_forbidden_tokens(&lean);
            assert!(lean.contains("sim_forRangeM_unroll_k_auto"));
            assert!(lean.contains(&format!("n / {}", k)));
            assert!(lean.contains("liftFnAtom_autoEquiv_monadic"));
        }

        let lock_meta = EquivFnMeta::from_ir("loopLock", "loopLockAtom", &bin_1x, vec![]);
        let lock_analysis = analyze_equiv_pair(&src, &src_meta, &bin_1x, &lock_meta).unwrap();
        assert_eq!(
            lock_analysis.strategy,
            EquivStrategy::LockstepLoop { loop_count: 1 }
        );
        let lock_lean = emit_equiv_module(
            &EquivEmitConfig {
                namespace: "Test.Equiv",
                cert_name: "lockEquiv",
                src_decomp_import: "Test.LoopO0Decomp",
                bin_decomp_import: "Test.LoopLockDecomp",
                extra_imports: &[],
                extra_opens: &[],
                src_decomp_ns: None,
                bin_decomp_ns: None,
            },
            &src,
            &src_meta,
            &bin_1x,
            &lock_meta,
            &lock_analysis,
        );
        assert_no_forbidden_tokens(&lock_lean);
        assert!(lock_lean.contains("sim_whileStepM_lockstep"));
        assert!(lock_lean.contains("liftFnAtom_autoEquiv_monadic"));
    }

    #[test]
    fn classifies_callee_inline_and_structural_mprog_and_emits_certs() {
        // src calls helper(x0), bin inlines helper as x0 + 1.
        let src = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![BasicBlock {
                id: 0,
                params: vec![ParamTy::I64],
                ops: vec![Op::Call {
                    sym: 0,
                    args: vec![0],
                    ret_count: 1,
                vret_count: 0,
                }],
                term: Term::Ret(vec![0]),
            }],
        };
        let bin = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![BasicBlock {
                id: 0,
                params: vec![ParamTy::I64],
                ops: vec![
                    Op::Pure(PureOp::Const64(1), vec![]),
                    Op::Pure(PureOp::Add64, vec![1, 0]),
                ],
                term: Term::Ret(vec![0]),
            }],
        };
        let sigs = vec![CallSig {
            sym_id: 0,
            target: TargetRef::Sym {
                name: "helper_inc".to_string(),
                weak: false,
            },
            arg_count: 1,
            ret_count: 1,
            varg_count: 0,
            vret_count: 0,
            uses_sret: false,
            sret_override: None,
        }];
        let src_meta = EquivFnMeta::from_ir("callerO0", "callerO0Atom", &src, sigs);
        let bin_meta = EquivFnMeta::from_ir("callerO2", "callerO2Atom", &bin, vec![]);

        let analysis = analyze_equiv_pair(&src, &src_meta, &bin, &bin_meta).unwrap();
        assert_eq!(
            analysis.strategy,
            EquivStrategy::CalleeInline {
                inlined_syms: vec!["helper_inc".to_string()]
            }
        );
        let lean = emit_equiv_module(
            &EquivEmitConfig {
                namespace: "Test.Equiv",
                cert_name: "callerEquiv",
                src_decomp_import: "Test.CallerO0Decomp",
                bin_decomp_import: "Test.CallerO2Decomp",
                extra_imports: &[],
                extra_opens: &[],
                src_decomp_ns: None,
                bin_decomp_ns: None,
            },
            &src,
            &src_meta,
            &bin,
            &bin_meta,
            &analysis,
        );
        assert_no_forbidden_tokens(&lean);
        assert!(lean.contains("sim_inline_callee_auto"));
        assert!(lean.contains("helper_inc"));
        assert!(lean.contains("liftFnAtom_autoEquiv_monadic"));

        // Acyclic monadic store pair -> StructuralMProg { is_cyclic: false }.
        let st_ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![],
            allocas: vec![],
            blocks: vec![BasicBlock {
                id: 0,
                params: vec![ParamTy::I64, ParamTy::I64],
                ops: vec![Op::Store {
                    width: MemWidth::X64,
                    addr: 1,
                    val: 0,
                }],
                term: Term::Ret(vec![]),
            }],
        };
        let s_meta = EquivFnMeta::from_ir("storeO0", "storeO0Atom", &st_ir, vec![]);
        let b_meta = EquivFnMeta::from_ir("storeO2", "storeO2Atom", &st_ir, vec![]);
        let st_analysis = analyze_equiv_pair(&st_ir, &s_meta, &st_ir, &b_meta).unwrap();
        assert_eq!(
            st_analysis.strategy,
            EquivStrategy::StructuralMProg { is_cyclic: false }
        );
        let st_lean = emit_equiv_module(
            &EquivEmitConfig {
                namespace: "Test.Equiv",
                cert_name: "storeEquiv",
                src_decomp_import: "Test.StoreO0Decomp",
                bin_decomp_import: "Test.StoreO2Decomp",
                extra_imports: &[],
                extra_opens: &[],
                src_decomp_ns: None,
                bin_decomp_ns: None,
            },
            &st_ir,
            &s_meta,
            &st_ir,
            &b_meta,
            &st_analysis,
        );
        assert_no_forbidden_tokens(&st_lean);
        assert!(st_lean.contains("public theorem storeEquiv_mprog_refines"));
        assert!(st_lean.contains("vdec_tv_mprog"));
        assert!(st_lean.contains("liftFnAtom_autoEquiv_monadic"));
    }

    #[test]
    fn load_free_monadic_pure_uses_opt_transfer() {
        // Load-free acyclic function using `PureOp::SymAddr` (pure_is_monadic=true, uses_mem=false).
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![BasicBlock {
                id: 0,
                params: vec![ParamTy::I64],
                ops: vec![
                    Op::Pure(PureOp::SymAddr(0, 0), vec![]),
                    Op::Pure(PureOp::Add64, vec![1, 0]),
                ],
                term: Term::Ret(vec![0]),
            }],
        };
        let src_meta = EquivFnMeta::from_ir("symOffO0", "symOffO0Atom", &ir, vec![]);
        let bin_meta = EquivFnMeta::from_ir("symOffO2", "symOffO2Atom", &ir, vec![]);
        assert!(!src_meta.pure_elig.uses_mem);
        assert!(src_meta.pure_elig.pure_is_monadic);

        let analysis = analyze_equiv_pair(&ir, &src_meta, &ir, &bin_meta).unwrap();
        assert_eq!(
            analysis.strategy,
            EquivStrategy::AcyclicPure { uses_mem: true }
        );
        let lean = emit_equiv_module(
            &EquivEmitConfig {
                namespace: "Test.Equiv",
                cert_name: "symOffEquiv",
                src_decomp_import: "Test.SymOffO0Decomp",
                bin_decomp_import: "Test.SymOffO2Decomp",
                extra_imports: &[],
                extra_opens: &[],
                src_decomp_ns: None,
                bin_decomp_ns: None,
            },
            &ir,
            &src_meta,
            &ir,
            &bin_meta,
            &analysis,
        );
        assert_no_forbidden_tokens(&lean);
        assert!(lean.contains("(symAddr : SymId → BitVec 64) (ro : List ReadRegion)"));
        assert!(lean.contains("VDec.Transfer.liftFnAtom_autoEquiv_pure_opt"));
        assert!(!lean.contains("liftFnAtom_autoEquiv_pure_reg"));
    }

    #[test]
    fn acyclic_mprog_fuel_unfolds_and_max_fuel_and_alloca_of_eq_right() {
        // Acyclic function with a Call before Jump forces `monadic_needs_fuel == true`
        // and has a diamond CFG where `MonadicMaxFuel != blocks.len()`.
        let sigs = vec![CallSig {
            sym_id: 0,
            target: TargetRef::Sym {
                name: "helper_fn".to_string(),
                weak: false,
            },
            arg_count: 1,
            ret_count: 1,
            varg_count: 0,
            vret_count: 0,
            uses_sret: false,
            sret_override: None,
        }];
        let fuel_ir = IrFn {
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
                    term: Term::CondBr {
                        cond: Cond::NeZero64(0),
                        t_bid: 1,
                        t_args: vec![0],
                        f_bid: 2,
                        f_args: vec![0],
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
        let src_meta = EquivFnMeta::from_ir("callBrO0", "callBrO0Atom", &fuel_ir, sigs.clone());
        let bin_meta = EquivFnMeta::from_ir("callBrO2", "callBrO2Atom", &fuel_ir, sigs);
        assert!(src_meta.monadic_needs_fuel);
        assert!(bin_meta.monadic_needs_fuel);

        let analysis = analyze_equiv_pair(&fuel_ir, &src_meta, &fuel_ir, &bin_meta).unwrap();
        assert_eq!(
            analysis.strategy,
            EquivStrategy::StructuralMProg { is_cyclic: false }
        );
        let lean = emit_equiv_module(
            &EquivEmitConfig {
                namespace: "Test.Equiv",
                cert_name: "callBrEquiv",
                src_decomp_import: "Test.CallBrO0Decomp",
                bin_decomp_import: "Test.CallBrO2Decomp",
                extra_imports: &[],
                extra_opens: &[],
                src_decomp_ns: None,
                bin_decomp_ns: None,
            },
            &fuel_ir,
            &src_meta,
            &fuel_ir,
            &bin_meta,
            &analysis,
        );
        assert_no_forbidden_tokens(&lean);
        assert!(lean.contains("callBrO0MonadicMaxFuel"));
        assert!(lean.contains("callBrO0MonadicFuelBlk0"));
        assert!(lean.contains("callBrO2MonadicFuelBlk0"));
        assert!(!lean.contains("callBrO0MonadicBlk0"));
        assert!(!lean.contains("callBrO2MonadicBlk0"));
        assert!(lean.contains("fuelOf rb = callBrO2MonadicMaxFuel"));

        // Acyclic function with alloca uses `MonadicMaxFuel` + `MProgRefines.of_eq_right`.
        let mut alloca_ir = fuel_ir.clone();
        alloca_ir.allocas = vec![8];
        let a_src_meta = EquivFnMeta::from_ir("alO0", "alO0Atom", &alloca_ir, vec![]);
        let a_bin_meta = EquivFnMeta::from_ir("alO2", "alO2Atom", &alloca_ir, vec![]);
        let a_analysis = analyze_equiv_pair(&alloca_ir, &a_src_meta, &alloca_ir, &a_bin_meta).unwrap();
        let a_lean = emit_equiv_module(
            &EquivEmitConfig {
                namespace: "Test.Equiv",
                cert_name: "alEquiv",
                src_decomp_import: "Test.AlO0Decomp",
                bin_decomp_import: "Test.AlO2Decomp",
                extra_imports: &[],
                extra_opens: &[],
                src_decomp_ns: None,
                bin_decomp_ns: None,
            },
            &alloca_ir,
            &a_src_meta,
            &alloca_ir,
            &a_bin_meta,
            &a_analysis,
        );
        assert_no_forbidden_tokens(&a_lean);
        assert!(a_lean.contains("fuelOf rb = alO2MonadicMaxFuel"));
        assert!(a_lean.contains("VDec.Transfer.MProgRefines.of_eq_right"));
        assert!(!a_lean.contains("rw [hfuel rb, alO2Monadic_eq"));
    }

    #[test]
    fn monadic_abi_transfer_template_uses_valid_tactic_default_param() {
        // Test both zero-alloca and alloca branches of `emit_monadic_abi_transfer_template`.
        let src_no_alloca = mk_simple_loop_ir(0, 1, 1);
        let s0 = EquivFnMeta::from_ir("lpO0", "lpO0Atom", &src_no_alloca, vec![]);
        let b0 = EquivFnMeta::from_ir("lpO2", "lpO2Atom", &src_no_alloca, vec![]);
        let a0 = analyze_equiv_pair(&src_no_alloca, &s0, &src_no_alloca, &b0).unwrap();
        let lean0 = emit_equiv_module(
            &EquivEmitConfig {
                namespace: "Test.Equiv",
                cert_name: "lpEquiv",
                src_decomp_import: "Test.LpO0Decomp",
                bin_decomp_import: "Test.LpO2Decomp",
                extra_imports: &[],
                extra_opens: &[],
                src_decomp_ns: None,
                bin_decomp_ns: None,
            },
            &src_no_alloca,
            &s0,
            &src_no_alloca,
            &b0,
            &a0,
        );
        assert!(lean0.contains(":= by intro _ _; rfl"));
        assert!(!lean0.contains(":= fun _ _ => rfl"));

        let mut src_alloca = src_no_alloca.clone();
        src_alloca.allocas = vec![8];
        let s1 = EquivFnMeta::from_ir("lpAlO0", "lpAlO0Atom", &src_alloca, vec![]);
        let b1 = EquivFnMeta::from_ir("lpAlO2", "lpAlO2Atom", &src_alloca, vec![]);
        let a1 = analyze_equiv_pair(&src_alloca, &s1, &src_alloca, &b1).unwrap();
        let lean1 = emit_equiv_module(
            &EquivEmitConfig {
                namespace: "Test.Equiv",
                cert_name: "lpAlEquiv",
                src_decomp_import: "Test.LpAlO0Decomp",
                bin_decomp_import: "Test.LpAlO2Decomp",
                extra_imports: &[],
                extra_opens: &[],
                src_decomp_ns: None,
                bin_decomp_ns: None,
            },
            &src_alloca,
            &s1,
            &src_alloca,
            &b1,
            &a1,
        );
        assert!(lean1.contains(":= by intro _ _; rfl"));
        assert!(!lean1.contains(":= fun _ _ => rfl"));
    }

    #[test]
    fn qualifies_same_name_across_distinct_decomp_modules() {
        // Same `fn_name` ("qoi_c_decode") across two distinct decomp modules must qualify both
        // sides and MUST NOT dump both conflicting namespaces into `open`.
        let st_ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![],
            allocas: vec![],
            blocks: vec![BasicBlock {
                id: 0,
                params: vec![ParamTy::I64, ParamTy::I64],
                ops: vec![Op::Store {
                    width: MemWidth::X64,
                    addr: 1,
                    val: 0,
                }],
                term: Term::Ret(vec![]),
            }],
        };
        let src_meta = EquivFnMeta::from_ir("qoi_c_decode", "qoi_c_decodeAtom", &st_ir, vec![]);
        let bin_meta = EquivFnMeta::from_ir("qoi_c_decode", "qoi_c_decodeAtom", &st_ir, vec![]);
        let analysis = analyze_equiv_pair(&st_ir, &src_meta, &st_ir, &bin_meta).unwrap();
        let extra_opens = vec![
            "FormalRfcs.Qoi.PhoboslabQoi.Generated.QoiCDecodeDecomp".to_string(),
            "FormalRfcs.Qoi.PhoboslabQoiOs.Generated.QoiCDecodeDecomp".to_string(),
        ];
        let lean = emit_equiv_module(
            &EquivEmitConfig {
                namespace: "FormalRfcs.Qoi.PhoboslabQoiOs.Proofs.QoiCDecodeEquiv",
                cert_name: "qoi_c_decode",
                src_decomp_import: "FormalRfcs.Qoi.PhoboslabQoi.Generated.QoiCDecodeDecomp",
                bin_decomp_import: "FormalRfcs.Qoi.PhoboslabQoiOs.Generated.QoiCDecodeDecomp",
                src_decomp_ns: None,
                bin_decomp_ns: None,
                extra_imports: &[],
                extra_opens: &extra_opens,
            },
            &st_ir,
            &src_meta,
            &st_ir,
            &bin_meta,
            &analysis,
        );
        assert_no_forbidden_tokens(&lean);
        assert!(
            lean.contains("FormalRfcs.Qoi.PhoboslabQoi.Generated.QoiCDecodeDecomp.qoi_c_decodeMonadic"),
            "source reference must be qualified:\n{}",
            lean
        );
        assert!(
            lean.contains("FormalRfcs.Qoi.PhoboslabQoiOs.Generated.QoiCDecodeDecomp.qoi_c_decodeMonadic"),
            "target reference must be qualified:\n{}",
            lean
        );
        assert!(
            lean.contains("FormalRfcs.Qoi.PhoboslabQoiOs.Generated.QoiCDecodeDecomp.qoi_c_decodeHints"),
            "target Hints must be qualified:\n{}",
            lean
        );
        let open_line = lean
            .lines()
            .find(|l| l.starts_with("open "))
            .expect("expected open line");
        assert!(
            !open_line.contains("PhoboslabQoi.Generated.QoiCDecodeDecomp"),
            "conflicting source decomp namespace must not be opened: {}",
            open_line
        );
        assert!(
            !open_line.contains("PhoboslabQoiOs.Generated.QoiCDecodeDecomp"),
            "conflicting target decomp namespace must not be opened: {}",
            open_line
        );
    }
}
