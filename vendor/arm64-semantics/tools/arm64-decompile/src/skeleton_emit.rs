// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Ready-to-compile Lean 4 proof skeleton generator (`--emit-skeleton` / `--skeleton-out`).
//!
//! Emits a standalone `module` proof skeleton importing the decompiled module privately and
//! wiring either:
//! - the exact `VDec.Extract` `liftFnAtom_*_sound` + `abiCallOk_of_*_spec_conseq` bridge
//!   (pure/RO vs RW state, acyclic vs cyclic, void vs 1-ret vs 2-ret vs `x8` sret) with DWARF
//!   parameter names and a single crisp `sorry` hole for `<fn>_spec_lemma`, or
//! - the `VDec.Lift` `CalleeEnv` (`calleeEnvOfList` pre-populated with all `sym_sigs`),
//!   `IRFnOk`, and `liftFnAtom_abi_sound_withMaxCalleeStack` LowIR fallback for functions with
//!   callees or escaped stack allocas.

use crate::atoms::TargetRef;
use crate::dwarf_hints::{DwarfHints, StructHint, sanitize_lean_ident};
use crate::equiv_emit::PureEligibility;
use crate::fn_lift::{CallSig, FnHints, FnMachCfg, Loc};
use crate::lift::{IrFn, Op, ParamTy, PureOp, Term};
use crate::monadic_emit::{self, MonadicPlan};
use std::collections::{BTreeSet, VecDeque};
use std::fmt::Write;

/// Configuration for generating a proof skeleton module.
#[derive(Debug, Clone)]
pub struct SkeletonConfig<'a> {
    pub namespace: &'a str,
    pub decomp_import: &'a str,
    pub atom_import: &'a str,
    pub atom_expr: &'a str,
    pub fn_name: &'a str,
    pub debug_name: &'a str,
    pub hints: &'a DwarfHints,
    /// True if `--emit-pure` succeeded for this function.
    pub pure_emitted: bool,
    /// True if `--emit-monadic` was emitted for this function.
    pub monadic_emitted: bool,
    /// True if `--emit-high` was also emitted alongside `--emit-pure`.
    pub high_emitted: bool,
    /// Extra `public import` modules (e.g. for atom IDs).
    pub extra_imports: &'a [String],
    /// Extra namespaces to `open`.
    pub extra_opens: &'a [String],
    /// When true, import `ProofLib.BV.SmtOracle`, emit the 2-step `lean-ide check` /
    /// `bv-smt bv-discharge --vdec --workers 4 --apply` workflow header, and place
    /// `bv_oracle` on bitvector/arithmetic leaf obligations instead of bare `sorry`.
    pub use_bv_oracle: bool,
}

/// Interprocedural parameter memory-access classification used to pre-populate `roOf` / `rwIn`
/// region frames and `structOwn` helpers in proof skeletons.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SkeletonParamAccess {
    Scalar,
    ReadOnlyPtr,
    ReadWritePtr,
    StructReadOnly(String),
    StructReadWrite(String),
}

/// Interprocedural callee signature summary used to emit typed `CalleeEnv` adapter stubs.
///
/// Entries are ordered positionally by `SymId` (`0..mach.sym_sigs.len()`). Non-call `SymAddr`
/// entries have `is_call = false` so `calleeEnvOfList` keeps exact `SymId` alignment via
/// `(fun _ => False)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SkeletonCalleeInfo {
    pub sym: String,
    pub arg_count: usize,
    pub ret_count: usize,
    pub stack_need: usize,
    pub is_call: bool,
    pub uses_sret: bool,
}

/// Interprocedural summary hints consumed by [`emit_proof_skeleton_interproc`] to pre-populate
/// shared crate-level lens imports, `roOf` / `rwIn` / `structOwn` region frames, and typed
/// `CalleeEnv` adapter stubs.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct InterprocSkeletonHints {
    pub param_access: Vec<(usize, SkeletonParamAccess)>,
    pub disjoint_rw_pairs: Vec<(usize, usize)>,
    pub callees: Vec<SkeletonCalleeInfo>,
    pub shared_lenses_import: Option<String>,
    pub shared_lenses_namespace: Option<String>,
}

/// A single synthesized loop-invariant clause for a natural loop header.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SkeletonInvClause {
    pub lean_prop: String,
    pub z3_inductive: bool,
    pub requires_no_wrap: bool,
}

/// Synthesized loop invariant and termination measure hint for a natural loop header,
/// consumed by [`emit_proof_skeleton_full`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SkeletonLoopInvHint {
    pub header_block: usize,
    pub state_var_names: Vec<String>,
    pub clauses: Vec<SkeletonInvClause>,
    pub measure_lean: Option<String>,
    pub measure_z3_verified: bool,
}

#[derive(Debug, Clone, Copy)]
struct SkeletonPureShape {
    is_cyclic: bool,
    is_state: bool,
    is_pure_reg: bool,
    uses_mem: bool,
    uses_sym: bool,
    ret_count: usize,
    is_sret: bool,
    arg_count: usize,
}

fn detect_sret(mach: &FnMachCfg, hints: &FnHints) -> bool {
    hints
        .block_ins
        .get(mach.entry)
        .and_then(|bi| bi.ssa_locs.first())
        .is_some_and(|(loc, _)| matches!(loc, Loc::Gpr(8)))
}

fn classify_pure_shape(mach: &FnMachCfg, hints: &FnHints, ir: &IrFn) -> Option<SkeletonPureShape> {
    if !ir.allocas.is_empty() {
        return None;
    }
    let ret_count = ir.ret_tys.len();
    if ret_count > 2 || ir.ret_tys.iter().any(|&t| t != ParamTy::I64) {
        return None;
    }
    let n = ir.blocks.len();
    let mut uses_mem = false;
    let mut uses_sym = false;
    let mut has_store = false;
    let mut has_unreachable = false;
    let mut out_deg = vec![0usize; n];
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); n];

    for (bi, blk) in ir.blocks.iter().enumerate() {
        for op in &blk.ops {
            match op {
                Op::Pure(PureOp::AllocaAddr(_, _), _) => return None,
                Op::Pure(PureOp::SymAddr(_, _), _) => uses_sym = true,
                Op::Pure(_, _) => {}
                Op::Undef64
                | Op::LoadQ { .. }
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
                | Op::Call { .. }
                | Op::CallIndirect { .. } => return None,
                Op::Load { .. } | Op::LoadD { .. } | Op::LoadPair64 { .. } => uses_mem = true,
                Op::Store { .. } | Op::StorePair64 { .. } => has_store = true,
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
                let mut seen = std::collections::BTreeSet::new();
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
            | Term::TailCallIndirect { .. } => return None,
        }
    }

    let mut q: VecDeque<usize> = (0..n).filter(|&i| out_deg[i] == 0).collect();
    let mut visited = 0usize;
    while let Some(u) = q.pop_front() {
        visited += 1;
        for &p in &preds[u] {
            out_deg[p] -= 1;
            if out_deg[p] == 0 {
                q.push_back(p);
            }
        }
    }
    let is_cyclic = visited != n;
    let is_state = has_store || ret_count == 0;
    let is_pure_reg = !is_state && !uses_mem && !uses_sym && ret_count == 1 && !has_unreachable;
    let is_sret = detect_sret(mach, hints);
    let arg_count = if is_sret {
        ir.params.len().saturating_sub(1)
    } else {
        ir.params.len()
    };

    Some(SkeletonPureShape {
        is_cyclic,
        is_state,
        is_pure_reg,
        uses_mem,
        uses_sym,
        ret_count,
        is_sret,
        arg_count,
    })
}

fn reg_access_for_param(idx: usize, is_sret: bool) -> String {
    if is_sret {
        if idx == 0 {
            "rb.x8".to_string()
        } else {
            format!("rb.x{}", idx - 1)
        }
    } else {
        format!("rb.x{}", idx)
    }
}

/// True iff `lens_emit` emits a verified `<Struct>.codec : VDec.High.StructCodec <Struct>` for `sh`.
fn struct_has_codec(sh: &StructHint) -> bool {
    if sh.fields.is_empty() || sh.size == 0 {
        return false;
    }
    let mut fields: Vec<(usize, usize)> = Vec::with_capacity(sh.fields.len());
    for f in &sh.fields {
        if !matches!(f.size, 1 | 2 | 4 | 8) {
            return false;
        }
        let Some(end) = f.offset.checked_add(f.size) else {
            return false;
        };
        if end > sh.size {
            return false;
        }
        fields.push((f.offset, f.size));
    }
    fields.sort_unstable();
    let mut min_off = 0usize;
    for (off, sz) in fields {
        if off < min_off {
            return false;
        }
        min_off = off + sz;
    }
    true
}

#[derive(Debug, Clone)]
struct StructParamWiring {
    param_idx: usize,
    param_name: String,
    reg_expr: String,
    struct_name: String,
    has_codec: bool,
}

fn collect_struct_param_wirings(
    hints: &DwarfHints,
    param_names: &[String],
    is_sret: bool,
    lenses_emitted: bool,
) -> Vec<StructParamWiring> {
    if !lenses_emitted {
        return Vec::new();
    }
    let mut out = Vec::new();
    for (&idx, sname) in &hints.param_structs {
        if idx >= param_names.len() {
            continue;
        }
        let Some(sh) = hints.find_struct(sname) else {
            continue;
        };
        if !sh.has_scalar_lens_field() {
            continue;
        }
        out.push(StructParamWiring {
            param_idx: idx,
            param_name: param_names[idx].clone(),
            reg_expr: reg_access_for_param(idx, is_sret),
            struct_name: sh.name.clone(),
            has_codec: struct_has_codec(sh),
        });
    }
    out
}

fn emit_struct_codec_scaffolding(s: &mut String, fn_name: &str, wirings: &[StructParamWiring]) {
    let codec_wirings: Vec<&StructParamWiring> = wirings.iter().filter(|w| w.has_codec).collect();
    if codec_wirings.is_empty() {
        return;
    }

    let in_binders: Vec<String> = codec_wirings
        .iter()
        .map(|w| format!("(s_{} : {})", w.param_name, w.struct_name))
        .collect();
    let in_names: Vec<String> = codec_wirings
        .iter()
        .map(|w| format!("s_{}", w.param_name))
        .collect();
    let out_binders: Vec<String> = codec_wirings
        .iter()
        .map(|w| format!("(s_{}_out : {})", w.param_name, w.struct_name))
        .collect();
    let out_names: Vec<String> = codec_wirings
        .iter()
        .map(|w| format!("s_{}_out", w.param_name))
        .collect();

    let pre_terms: Vec<String> = codec_wirings
        .iter()
        .map(|w| {
            format!(
                "VDec.High.structOwn {}.codec {} s_{}",
                w.struct_name, w.reg_expr, w.param_name
            )
        })
        .collect();
    let post_terms: Vec<String> = codec_wirings
        .iter()
        .map(|w| {
            format!(
                "VDec.High.structOwn {}.codec {} s_{}_out",
                w.struct_name, w.reg_expr, w.param_name
            )
        })
        .collect();
    let rw_entries: Vec<String> = codec_wirings
        .iter()
        .map(|w| {
            format!(
                "({}, {}.codec.encode s_{})",
                w.reg_expr, w.struct_name, w.param_name
            )
        })
        .collect();

    writeln!(
        s,
        "/-! ## DWARF/Lens `StructCodec` Ownership Scaffolding (`VDec.High.structOwn`) -/\n"
    )
    .unwrap();
    writeln!(
        s,
        "/-- Typed `VDec.High.structOwn` precondition ownership for struct pointer parameters. -/"
    )
    .unwrap();
    writeln!(
        s,
        "@[expose] def {}StructPre (rb : MachineRegs) {} : SepProp :=\n  {}\n",
        fn_name,
        in_binders.join(" "),
        pre_terms.join(" ∗ ")
    )
    .unwrap();
    writeln!(
        s,
        "/-- Typed `VDec.High.structOwn` postcondition ownership for struct pointer parameters. -/"
    )
    .unwrap();
    writeln!(
        s,
        "@[expose] def {}StructPost (rb : MachineRegs) {} : SepProp :=\n  {}\n",
        fn_name,
        out_binders.join(" "),
        post_terms.join(" ∗ ")
    )
    .unwrap();
    writeln!(
        s,
        "/-- `List RWRegion` encoding backed by `StructCodec.encode` for `rwIn` / `rwOut`. -/"
    )
    .unwrap();
    writeln!(
        s,
        "@[expose] def {}StructRW (rb : MachineRegs) {} : List RWRegion :=\n  [{}]\n",
        fn_name,
        in_binders.join(" "),
        rw_entries.join(", ")
    )
    .unwrap();

    writeln!(
        s,
        "/-- Convert `{}StructPre` (`VDec.High.structOwn`) into `rwRegionsOwn ({}StructRW ...)`. -/",
        fn_name, fn_name
    )
    .unwrap();
    writeln!(
        s,
        "theorem {}StructPre_to_rwRegionsOwn (rb : MachineRegs) {} :",
        fn_name,
        in_binders.join(" ")
    )
    .unwrap();
    writeln!(
        s,
        "    {}StructPre rb {} ⊢ rwRegionsOwn ({}StructRW rb {}) := by",
        fn_name,
        in_names.join(" "),
        fn_name,
        in_names.join(" ")
    )
    .unwrap();
    if codec_wirings.len() == 1 {
        let w = codec_wirings[0];
        writeln!(
            s,
            "  exact VDec.High.structOwn_to_rwRegionsOwn_singleton {}.codec {} s_{}\n",
            w.struct_name, w.reg_expr, w.param_name
        )
        .unwrap();
    } else {
        writeln!(
            s,
            "  simp only [{}StructPre, {}StructRW, VDec.High.structOwn_eq_rwBytesOwn, rwRegionsOwn]",
            fn_name, fn_name
        )
        .unwrap();
        writeln!(s, "  sep_perm\n").unwrap();
    }

    writeln!(
        s,
        "/-- Recover `{}StructPost` (`VDec.High.structOwn`) from `rwRegionsOwn ({}StructRW ...)`. -/",
        fn_name, fn_name
    )
    .unwrap();
    writeln!(
        s,
        "theorem {}StructPost_of_rwRegionsOwn (rb : MachineRegs) {} :",
        fn_name,
        out_binders.join(" ")
    )
    .unwrap();
    writeln!(
        s,
        "    rwRegionsOwn ({}StructRW rb {}) ⊢ {}StructPost rb {} := by",
        fn_name,
        out_names.join(" "),
        fn_name,
        out_names.join(" ")
    )
    .unwrap();
    if codec_wirings.len() == 1 {
        let w = codec_wirings[0];
        writeln!(
            s,
            "  exact VDec.High.rwRegionsOwn_singleton_to_structOwn {}.codec {} s_{}_out\n",
            w.struct_name, w.reg_expr, w.param_name
        )
        .unwrap();
    } else {
        writeln!(
            s,
            "  simp only [{}StructPost, {}StructRW, VDec.High.structOwn_eq_rwBytesOwn, rwRegionsOwn]",
            fn_name, fn_name
        )
        .unwrap();
        writeln!(s, "  sep_perm\n").unwrap();
    }
}

#[derive(Debug, Clone)]
struct CalleeStubEntry {
    raw_sym: String,
    ident: String,
    arg_count: usize,
    ret_count: usize,
    stack_need: usize,
    is_call: bool,
    uses_sret: bool,
}

#[derive(Debug, Clone, Default)]
struct InterprocFlags<'a> {
    shared_lenses_import: Option<&'a str>,
    shared_lenses_ns: Option<&'a str>,
    has_struct_access: bool,
    has_ptr_access: bool,
    needs_rw_sep_perm: bool,
    has_callees: bool,
}

fn struct_param_has_codec(hints: &DwarfHints, name: &str) -> bool {
    hints.find_struct(name).is_some_and(struct_has_codec)
}

fn analyze_interproc<'a>(
    interproc: Option<&'a InterprocSkeletonHints>,
    hints: &DwarfHints,
) -> InterprocFlags<'a> {
    let Some(ip) = interproc else {
        return InterprocFlags::default();
    };
    let shared_lenses_import = ip
        .shared_lenses_import
        .as_deref()
        .map(str::trim)
        .filter(|s| !s.is_empty());
    let shared_lenses_ns = ip
        .shared_lenses_namespace
        .as_deref()
        .map(str::trim)
        .filter(|s| !s.is_empty());
    let mut has_struct_access = false;
    let mut has_ptr_access = false;
    let mut rw_count = 0usize;
    let mut has_raw_rw = false;
    for (_, acc) in &ip.param_access {
        match acc {
            SkeletonParamAccess::Scalar => {}
            SkeletonParamAccess::ReadOnlyPtr => has_ptr_access = true,
            SkeletonParamAccess::ReadWritePtr => {
                has_ptr_access = true;
                rw_count += 1;
                has_raw_rw = true;
            }
            SkeletonParamAccess::StructReadOnly(st) => {
                has_ptr_access = true;
                if struct_param_has_codec(hints, st) {
                    has_struct_access = true;
                }
            }
            SkeletonParamAccess::StructReadWrite(st) => {
                has_ptr_access = true;
                rw_count += 1;
                if struct_param_has_codec(hints, st) {
                    has_struct_access = true;
                } else {
                    has_raw_rw = true;
                }
            }
        }
    }
    InterprocFlags {
        shared_lenses_import,
        shared_lenses_ns,
        has_struct_access,
        has_ptr_access,
        needs_rw_sep_perm: rw_count > 1 || (rw_count == 1 && has_raw_rw),
        has_callees: ip.callees.iter().any(|c| c.is_call),
    }
}

fn build_callee_stubs(
    mach: Option<&FnMachCfg>,
    interproc: Option<&InterprocSkeletonHints>,
) -> Vec<CalleeStubEntry> {
    let Some(ip) = interproc else {
        return Vec::new();
    };
    let mut used: BTreeSet<String> = BTreeSet::new();
    let mut out = Vec::with_capacity(ip.callees.len());
    for (idx, c) in ip.callees.iter().enumerate() {
        let base = sanitize_lean_ident(&c.sym, &format!("callee{}", idx));
        let mut ident = base.clone();
        if c.is_call && !used.insert(ident.clone()) {
            let mut k = idx;
            loop {
                ident = format!("{}_{}", base, k);
                if used.insert(ident.clone()) {
                    break;
                }
                k += 1;
            }
        }
        let uses_sret = c.uses_sret
            || mach.is_some_and(|m| {
                m.sret_syms.contains(&idx) || m.sym_sigs.get(idx).is_some_and(|s| s.uses_sret)
            });
        out.push(CalleeStubEntry {
            raw_sym: c.sym.clone(),
            ident,
            arg_count: c.arg_count,
            ret_count: c.ret_count,
            stack_need: c.stack_need,
            is_call: c.is_call,
            uses_sret,
        });
    }
    out
}

fn param_name_for_idx(param_names: &[String], idx: usize) -> String {
    param_names
        .get(idx)
        .cloned()
        .unwrap_or_else(|| format!("arg{}", idx))
}

fn emit_interproc_region_scaffolding(
    s: &mut String,
    fn_name: &str,
    param_names: &[String],
    is_sret: bool,
    hints: &DwarfHints,
    interproc: Option<&InterprocSkeletonHints>,
) {
    let Some(ip) = interproc else {
        return;
    };
    if ip.param_access.is_empty() && ip.disjoint_rw_pairs.is_empty() && ip.callees.is_empty() {
        return;
    }

    let mut sorted_access: Vec<(usize, &SkeletonParamAccess)> = ip
        .param_access
        .iter()
        .map(|(idx, acc)| (*idx, acc))
        .collect();
    sorted_access.sort_by_key(|(idx, _)| *idx);

    writeln!(s, "/-! ## Interprocedural Region Summary -/\n").unwrap();
    if !sorted_access.is_empty() {
        writeln!(s, "-- Inferred parameter access summary:").unwrap();
        for &(idx, acc) in &sorted_access {
            let nm = param_name_for_idx(param_names, idx);
            let reg = reg_access_for_param(idx, is_sret);
            let desc = match acc {
                SkeletonParamAccess::Scalar => "scalar".to_string(),
                SkeletonParamAccess::ReadOnlyPtr => "RO ptr".to_string(),
                SkeletonParamAccess::ReadWritePtr => "RW ptr".to_string(),
                SkeletonParamAccess::StructReadOnly(st) => format!("RO struct `{}`", st),
                SkeletonParamAccess::StructReadWrite(st) => format!("RW struct `{}`", st),
            };
            writeln!(s, "--   param {} (`{}`, `{}`): {}", idx, nm, reg, desc).unwrap();
        }
    }
    if !ip.disjoint_rw_pairs.is_empty() {
        let pairs: Vec<String> = ip
            .disjoint_rw_pairs
            .iter()
            .map(|&(a, b)| {
                format!(
                    "(param {} `{}` / `{}`, param {} `{}` / `{}`)",
                    a,
                    param_name_for_idx(param_names, a),
                    reg_access_for_param(a, is_sret),
                    b,
                    param_name_for_idx(param_names, b),
                    reg_access_for_param(b, is_sret),
                )
            })
            .collect();
        writeln!(
            s,
            "-- Pairwise disjoint RW parameter pairs (enforced by `∗`): {}",
            pairs.join(", ")
        )
        .unwrap();
    }
    let direct_callees: Vec<&SkeletonCalleeInfo> = ip.callees.iter().filter(|c| c.is_call).collect();
    if !direct_callees.is_empty() {
        writeln!(s, "-- Direct callees ({}):", direct_callees.len()).unwrap();
        for c in direct_callees {
            writeln!(
                s,
                "--   `{}` ({} args -> {} rets, stackNeed := {})",
                c.sym, c.arg_count, c.ret_count, c.stack_need
            )
            .unwrap();
        }
    }
    writeln!(s).unwrap();

    // 1. Pre-populated `roOf : MachineRegs → List SepRegion` for RO pointer / struct parameters.
    let mut ro_binders: Vec<String> = Vec::new();
    let mut ro_entries: Vec<String> = Vec::new();
    for &(idx, acc) in &sorted_access {
        let nm = param_name_for_idx(param_names, idx);
        let reg = reg_access_for_param(idx, is_sret);
        match acc {
            SkeletonParamAccess::ReadOnlyPtr => {
                ro_binders.push(format!("(dq_{} : Dfrac)", nm));
                ro_binders.push(format!("(bytes_{} : List (BitVec 8))", nm));
                ro_entries.push(format!("({}, dq_{}, bytes_{})", reg, nm, nm));
            }
            SkeletonParamAccess::StructReadOnly(st) => {
                if struct_param_has_codec(hints, st) {
                    ro_binders.push(format!("(dq_{} : Dfrac)", nm));
                    ro_binders.push(format!("(s_{} : {})", nm, st));
                    ro_entries.push(format!(
                        "({}, dq_{}, ({}.codec.encode s_{}).map (fun b => b.getD 0#8))",
                        reg, nm, st, nm
                    ));
                } else {
                    ro_binders.push(format!("(dq_{} : Dfrac)", nm));
                    ro_binders.push(format!("(bytes_{} : List (BitVec 8))", nm));
                    ro_entries.push(format!("({}, dq_{}, bytes_{})", reg, nm, nm));
                }
            }
            _ => {}
        }
    }
    if !ro_entries.is_empty() {
        writeln!(
            s,
            "/-- Pre-populated read-only `SepRegion` list (`roOf`) from interprocedural summary. -/"
        )
        .unwrap();
        writeln!(
            s,
            "@[expose] def {}RoOf (rb : MachineRegs) {} : List SepRegion :=\n  [{}]\n",
            fn_name,
            ro_binders.join(" "),
            ro_entries.join(", ")
        )
        .unwrap();
    }

    // 2. Pre-populated `rwIn : MachineRegs → List RWRegion` and `SepProp` ownership frame.
    let mut rw_binders: Vec<String> = Vec::new();
    let mut rw_names: Vec<String> = Vec::new();
    let mut rw_entries: Vec<String> = Vec::new();
    let mut rw_sep_terms: Vec<String> = Vec::new();
    let mut single_struct_rw: Option<(String, String, String)> = None;
    let mut has_struct_rw = false;
    let mut rw_count = 0usize;

    for &(idx, acc) in &sorted_access {
        let nm = param_name_for_idx(param_names, idx);
        let reg = reg_access_for_param(idx, is_sret);
        match acc {
            SkeletonParamAccess::ReadWritePtr => {
                rw_count += 1;
                rw_binders.push(format!("(bytes_{} : List (Option (BitVec 8)))", nm));
                rw_names.push(format!("bytes_{}", nm));
                rw_entries.push(format!("({}, bytes_{})", reg, nm));
                rw_sep_terms.push(format!("rwBytesOwn {} bytes_{}", reg, nm));
            }
            SkeletonParamAccess::StructReadWrite(st) => {
                rw_count += 1;
                if struct_param_has_codec(hints, st) {
                    has_struct_rw = true;
                    rw_binders.push(format!("(s_{} : {})", nm, st));
                    rw_names.push(format!("s_{}", nm));
                    rw_entries.push(format!("({}, {}.codec.encode s_{})", reg, st, nm));
                    rw_sep_terms.push(format!("VDec.High.structOwn {}.codec {} s_{}", st, reg, nm));
                    if rw_count == 1 {
                        single_struct_rw = Some((st.clone(), reg, nm));
                    }
                } else {
                    rw_binders.push(format!("(bytes_{} : List (Option (BitVec 8)))", nm));
                    rw_names.push(format!("bytes_{}", nm));
                    rw_entries.push(format!("({}, bytes_{})", reg, nm));
                    rw_sep_terms.push(format!("rwBytesOwn {} bytes_{}", reg, nm));
                }
            }
            _ => {}
        }
    }
    if rw_count != 1 {
        single_struct_rw = None;
    }

    if !rw_entries.is_empty() {
        writeln!(
            s,
            "/-- Pre-populated read-write `RWRegion` list (`rwIn`) from interprocedural summary. -/"
        )
        .unwrap();
        writeln!(
            s,
            "@[expose] def {}RwIn (rb : MachineRegs) {} : List RWRegion :=\n  [{}]\n",
            fn_name,
            rw_binders.join(" "),
            rw_entries.join(", ")
        )
        .unwrap();
        writeln!(
            s,
            "/-- Pre-populated `SepProp` ownership frame for read-write parameters (`structOwn` / `rwBytesOwn`). -/"
        )
        .unwrap();
        writeln!(
            s,
            "@[expose] def {}RwPre (rb : MachineRegs) {} : SepProp :=\n  {}\n",
            fn_name,
            rw_binders.join(" "),
            rw_sep_terms.join(" ∗ ")
        )
        .unwrap();

        writeln!(
            s,
            "/-- Convert `{}RwPre` into `rwRegionsOwn ({}RwIn ...)`. -/",
            fn_name, fn_name
        )
        .unwrap();
        writeln!(
            s,
            "theorem {}RwPre_to_rwRegionsOwn (rb : MachineRegs) {} :",
            fn_name,
            rw_binders.join(" ")
        )
        .unwrap();
        writeln!(
            s,
            "    {}RwPre rb {} ⊢ rwRegionsOwn ({}RwIn rb {}) := by",
            fn_name,
            rw_names.join(" "),
            fn_name,
            rw_names.join(" ")
        )
        .unwrap();
        if let Some((st, reg, nm)) = &single_struct_rw {
            writeln!(
                s,
                "  exact VDec.High.structOwn_to_rwRegionsOwn_singleton {}.codec {} s_{}\n",
                st, reg, nm
            )
            .unwrap();
        } else if has_struct_rw {
            writeln!(
                s,
                "  simp only [{}RwPre, {}RwIn, VDec.High.structOwn_eq_rwBytesOwn, rwRegionsOwn]",
                fn_name, fn_name
            )
            .unwrap();
            writeln!(s, "  sep_perm\n").unwrap();
        } else {
            writeln!(
                s,
                "  simp only [{}RwPre, {}RwIn, rwRegionsOwn]",
                fn_name, fn_name
            )
            .unwrap();
            writeln!(s, "  sep_perm\n").unwrap();
        }

        writeln!(
            s,
            "/-- Recover `{}RwPre` from `rwRegionsOwn ({}RwIn ...)`. -/",
            fn_name, fn_name
        )
        .unwrap();
        writeln!(
            s,
            "theorem {}RwPre_of_rwRegionsOwn (rb : MachineRegs) {} :",
            fn_name,
            rw_binders.join(" ")
        )
        .unwrap();
        writeln!(
            s,
            "    rwRegionsOwn ({}RwIn rb {}) ⊢ {}RwPre rb {} := by",
            fn_name,
            rw_names.join(" "),
            fn_name,
            rw_names.join(" ")
        )
        .unwrap();
        if let Some((st, reg, nm)) = &single_struct_rw {
            writeln!(
                s,
                "  exact VDec.High.rwRegionsOwn_singleton_to_structOwn {}.codec {} s_{}\n",
                st, reg, nm
            )
            .unwrap();
        } else if has_struct_rw {
            writeln!(
                s,
                "  simp only [{}RwPre, {}RwIn, VDec.High.structOwn_eq_rwBytesOwn, rwRegionsOwn]",
                fn_name, fn_name
            )
            .unwrap();
            writeln!(s, "  sep_perm\n").unwrap();
        } else {
            writeln!(
                s,
                "  simp only [{}RwPre, {}RwIn, rwRegionsOwn]",
                fn_name, fn_name
            )
            .unwrap();
            writeln!(s, "  sep_perm\n").unwrap();
        }
    }
}

fn emit_interproc_callee_stubs(
    s: &mut String,
    cfg: &SkeletonConfig<'_>,
    stubs: &[CalleeStubEntry],
) {
    let call_stubs: Vec<&CalleeStubEntry> = stubs.iter().filter(|c| c.is_call).collect();
    if call_stubs.is_empty() {
        return;
    }
    let fn_name = cfg.fn_name;
    let max_callee_stack = call_stubs.iter().map(|c| c.stack_need).max().unwrap_or(0);

    writeln!(s, "/-! ## Typed Interprocedural `CalleeEnv` Adapter Stubs -/\n").unwrap();
    for c in &call_stubs {
        if c.uses_sret {
            writeln!(
                s,
                "/-- Typed `CalleeEnv` adapter for `{}` (sret + {} args -> {} rets, `stackNeed` ≤ {}). -/",
                c.raw_sym, c.arg_count, c.ret_count, c.stack_need
            )
            .unwrap();
        } else {
            writeln!(
                s,
                "/-- Typed `CalleeEnv` adapter for `{}` ({} args -> {} rets, `stackNeed` ≤ {}). -/",
                c.raw_sym, c.arg_count, c.ret_count, c.stack_need
            )
            .unwrap();
        }
        writeln!(
            s,
            "@[expose] def calleeSpec_{} (spec : AbiSpec) (irSpec : IRCallSpec) : Prop :=",
            c.ident
        )
        .unwrap();
        if c.uses_sret {
            writeln!(
                s,
                "  irSpec = abiCallSpecSret {} {} spec ∧ OnlyArgsRetsSret {} {} spec ∧ spec.stackNeed ≤ {}\n",
                c.arg_count, c.ret_count, c.arg_count, c.ret_count, c.stack_need
            )
            .unwrap();
        } else {
            writeln!(
                s,
                "  irSpec = abiCallSpec {} {} spec ∧ OnlyArgsRets {} {} spec ∧ spec.stackNeed ≤ {}\n",
                c.arg_count, c.ret_count, c.arg_count, c.ret_count, c.stack_need
            )
            .unwrap();
        }
    }

    let spec_binders: Vec<String> = call_stubs
        .iter()
        .map(|c| format!("(spec_{} : AbiSpec)", c.ident))
        .collect();
    let spec_names: Vec<String> = call_stubs
        .iter()
        .map(|c| format!("spec_{}", c.ident))
        .collect();
    writeln!(
        s,
        "/-- Pre-populated `CalleeEnv` matching `{}MachCFG.symSigs` ({} `SymId` slots, {} direct callees). -/",
        fn_name,
        stubs.len(),
        call_stubs.len()
    )
    .unwrap();
    writeln!(
        s,
        "@[expose] def {}_callees (pl : LinkPlacement) {} : CalleeEnv :=",
        fn_name,
        spec_binders.join(" ")
    )
    .unwrap();
    writeln!(s, "  calleeEnvOfList pl {}MachCFG.symSigs [", fn_name).unwrap();
    for (idx, c) in stubs.iter().enumerate() {
        let comma = if idx + 1 < stubs.len() { "," } else { "" };
        if c.is_call {
            writeln!(
                s,
                "    -- SymId {}: `{}` ({} args -> {} rets, stackNeed := {})",
                idx, c.raw_sym, c.arg_count, c.ret_count, c.stack_need
            )
            .unwrap();
            writeln!(s, "    calleeSpec_{} spec_{}{}", c.ident, c.ident, comma).unwrap();
        } else {
            writeln!(
                s,
                "    -- SymId {}: non-call `SymAddr` `{}` (no `hasCall` entry)",
                idx, c.raw_sym
            )
            .unwrap();
            writeln!(s, "    (fun _ => False){}", comma).unwrap();
        }
    }
    writeln!(s, "  ]\n").unwrap();

    writeln!(
        s,
        "/-- Pre-populated `CalleeAbiEnv` proof for `{}_callees` via `callee_abi_env [...]` (max callee `stackNeed` := {}).\n    Obtain `hnoVen` via `{}_noVen pl hven` from the decompiled module. -/",
        fn_name, max_callee_stack, fn_name
    )
    .unwrap();
    writeln!(
        s,
        "theorem {}_hcallees (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)",
        fn_name
    )
    .unwrap();
    writeln!(
        s,
        "    (ctx : SepProp) [SepPersistent ctx] {}",
        spec_binders.join(" ")
    )
    .unwrap();
    writeln!(
        s,
        "    (hnoVen : ∀ {{sym : TargetRef}}, ∀ r ∈ {}.relocs, (r.kind = .call26 ∨ r.kind = .jump26) → r.target = sym → pl.veneerAt {}.id r.offset = none)",
        cfg.atom_expr, cfg.atom_expr
    )
    .unwrap();
    for c in &call_stubs {
        writeln!(
            s,
            "    (hok_{} : AbiCallOk onExit (pl.symAddr \"{}\") ctx spec_{})",
            c.ident, c.raw_sym, c.ident
        )
        .unwrap();
    }
    writeln!(
        s,
        "    : CalleeAbiEnv onExit {} pl ctx {} {}MachCFG.symSigs ({}_callees pl {}) :=",
        cfg.atom_expr,
        max_callee_stack,
        fn_name,
        fn_name,
        spec_names.join(" ")
    )
    .unwrap();
    writeln!(s, "  callee_abi_env [").unwrap();
    for (idx, c) in stubs.iter().enumerate() {
        let comma = if idx + 1 < stubs.len() { "," } else { "" };
        if c.is_call {
            let entry_thm = if c.uses_sret {
                "calleeEntryOk_abi_sret"
            } else {
                "calleeEntryOk_abi"
            };
            writeln!(
                s,
                "    -- SymId {}: `{}` ({} args -> {} rets, stackNeed := {})",
                idx, c.raw_sym, c.arg_count, c.ret_count, c.stack_need
            )
            .unwrap();
            writeln!(
                s,
                "    {} (symId := {}) (symName := \"{}\") (argCount := {}) (retCount := {})\n      rfl hnoVen (fun _ ⟨h1, h2, h3⟩ => ⟨spec_{}, h1, h2, h3, hok_{}⟩){}",
                entry_thm, idx, c.raw_sym, c.arg_count, c.ret_count, c.ident, c.ident, comma
            )
            .unwrap();
        } else {
            writeln!(
                s,
                "    -- SymId {}: non-call `SymAddr` `{}`",
                idx, c.raw_sym
            )
            .unwrap();
            writeln!(s, "    calleeEntryOk_data (symId := {}){}", idx, comma).unwrap();
        }
    }
    writeln!(s, "  ]\n").unwrap();
}

fn push_unique_import(
    s: &mut String,
    seen: &mut BTreeSet<String>,
    is_public: bool,
    module_name: &str,
) {
    let trimmed = module_name.trim();
    if trimmed.is_empty() || !seen.insert(trimmed.to_string()) {
        return;
    }
    if is_public {
        writeln!(s, "public import {}", trimmed).unwrap();
    } else {
        writeln!(s, "import {}", trimmed).unwrap();
    }
}

/// Lean 4 type string corresponding to an IR `ParamTy` (matches `high_emit::lean_ty`).
fn lean_param_ty(ty: ParamTy) -> &'static str {
    match ty {
        ParamTy::I32 => "BitVec 32",
        ParamTy::I64 => "BitVec 64",
        ParamTy::V128 => "BitVec 128",
        ParamTy::Flags => "PState",
    }
}

/// Sanitized, deduplicated representation of a [`SkeletonLoopInvHint`] ready for Lean 4 emission.
#[derive(Debug, Clone)]
struct PreparedLoopInvHint<'a> {
    hint: &'a SkeletonLoopInvHint,
    state_vars: Vec<String>,
    state_var_tys: Vec<ParamTy>,
    selected_clauses: Vec<&'a SkeletonInvClause>,
    inv_init_vars: Vec<(String, ParamTy)>,
    meas_init_vars: Vec<(String, ParamTy)>,
    measure_body: String,
    uses_ro: bool,
    uses_rw_0: bool,
    uses_init_rw: bool,
    uses_rw: bool,
    uses_lens: bool,
}

fn is_lean_reserved_token(tok: &str) -> bool {
    matches!(
        tok,
        "True"
            | "False"
            | "Nat"
            | "Int"
            | "BitVec"
            | "Bool"
            | "Prop"
            | "Type"
            | "Sort"
            | "Option"
            | "List"
            | "Prod"
            | "Unit"
            | "let"
            | "in"
            | "if"
            | "then"
            | "else"
            | "match"
            | "with"
            | "fun"
            | "forall"
            | "exists"
            | "and"
            | "or"
            | "not"
            | "by"
            | "some"
            | "none"
            | "true"
            | "false"
    )
}

/// Extract bare Lean identifier tokens from an expression, skipping field projections (`.toNat`)
/// and string literals.
fn extract_ident_tokens(expr: &str) -> Vec<String> {
    let bytes = expr.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' {
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' && i + 1 < bytes.len() {
                    i += 2;
                } else if bytes[i] == b'"' {
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
            continue;
        }
        if b.is_ascii_alphabetic() || b == b'_' {
            let preceded_by_dot = i > 0 && bytes[i - 1] == b'.';
            let start = i;
            i += 1;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            if !preceded_by_dot {
                out.push(expr[start..i].to_string());
            }
        } else {
            i += 1;
        }
    }
    out
}

fn is_region_ident(tok: &str) -> bool {
    matches!(tok, "ro" | "rw" | "rw_0" | "init_rw")
}

fn is_init_style_ident(tok: &str, state_vars: &[String], param_names: &[String]) -> bool {
    if state_vars.iter().any(|v| v == tok) || is_lean_reserved_token(tok) || is_region_ident(tok) {
        return false;
    }
    if tok.starts_with("init_") || tok.ends_with("_init") {
        return true;
    }
    if let Some(stem) = tok.strip_suffix("_0") {
        if !stem.is_empty() {
            return true;
        }
    }
    if let Some(rest) = tok.strip_prefix("init") {
        if rest
            .chars()
            .next()
            .is_some_and(|c| c.is_ascii_digit() || c.is_ascii_uppercase())
        {
            return true;
        }
    }
    param_names.iter().any(|p| p == tok)
}

fn infer_init_var_ty(
    tok: &str,
    state_vars: &[String],
    state_var_tys: &[ParamTy],
    param_names: &[String],
    entry_param_tys: &[ParamTy],
) -> ParamTy {
    let stem = tok
        .strip_prefix("init_")
        .or_else(|| tok.strip_suffix("_init"))
        .or_else(|| tok.strip_suffix("_0"))
        .unwrap_or(tok);
    if let Some((idx, _)) = state_vars.iter().enumerate().find(|(_, v)| v.as_str() == stem) {
        if let Some(&ty) = state_var_tys.get(idx) {
            return ty;
        }
    }
    if let Some((idx, _)) = param_names.iter().enumerate().find(|(_, p)| p.as_str() == stem) {
        if let Some(&ty) = entry_param_tys.get(idx) {
            return ty;
        }
    }
    ParamTy::I64
}

fn collect_referenced_init_vars(
    exprs: &[&str],
    state_vars: &[String],
    state_var_tys: &[ParamTy],
    param_names: &[String],
    entry_param_tys: &[ParamTy],
) -> Vec<(String, ParamTy)> {
    let mut all_tokens: Vec<String> = Vec::new();
    for expr in exprs {
        all_tokens.extend(extract_ident_tokens(expr));
    }
    let token_set: BTreeSet<&str> = all_tokens.iter().map(String::as_str).collect();
    let mut init_vars: Vec<(String, ParamTy)> = Vec::new();
    let mut seen: BTreeSet<String> = BTreeSet::new();

    // First keep `init_<state_var>` and `<state_var>_0` in canonical state-variable order when referenced.
    for (idx, v) in state_vars.iter().enumerate() {
        let ty = state_var_tys.get(idx).copied().unwrap_or(ParamTy::I64);
        for cand in [format!("init_{}", v), format!("{}_0", v)] {
            if token_set.contains(cand.as_str())
                && !state_vars.iter().any(|s| s == &cand)
                && !is_region_ident(&cand)
                && seen.insert(cand.clone())
            {
                init_vars.push((cand, ty));
            }
        }
    }
    // Then include any other referenced `init*` / `*_init` / `*_0` / entry-param identifier in appearance order.
    for tok in &all_tokens {
        if is_init_style_ident(tok, state_vars, param_names) && seen.insert(tok.clone()) {
            let ty = infer_init_var_ty(tok, state_vars, state_var_tys, param_names, entry_param_tys);
            init_vars.push((tok.clone(), ty));
        }
    }
    init_vars
}

fn clause_uses_lens(expr: &str) -> bool {
    expr.contains("readFieldRW") || expr.contains("readFieldRO") || expr.contains("Lens")
}

fn prepare_loop_inv_hints<'a>(
    loop_invs: &'a [SkeletonLoopInvHint],
    ir: &IrFn,
    param_names: &[String],
    lenses_emitted: bool,
) -> Vec<PreparedLoopInvHint<'a>> {
    let mut seen_headers: BTreeSet<usize> = BTreeSet::new();
    let mut out = Vec::new();
    for hint in loop_invs {
        if !seen_headers.insert(hint.header_block) {
            continue;
        }
        let mut state_vars: Vec<String> = Vec::with_capacity(hint.state_var_names.len());
        let mut used_vars: BTreeSet<String> = BTreeSet::new();
        for (idx, raw) in hint.state_var_names.iter().enumerate() {
            let base = sanitize_lean_ident(raw, &format!("s{}", idx));
            let mut nm = base.clone();
            let mut suffix = idx;
            while !used_vars.insert(nm.clone()) {
                nm = format!("{}_{}", base, suffix);
                suffix += 1;
            }
            state_vars.push(nm);
        }
        let header_params = ir
            .blocks
            .get(hint.header_block)
            .map(|b| b.params.as_slice())
            .unwrap_or(&[]);
        let state_var_tys: Vec<ParamTy> = (0..state_vars.len())
            .map(|idx| header_params.get(idx).copied().unwrap_or(ParamTy::I64))
            .collect();

        let clause_allowed = |c: &&SkeletonInvClause| -> bool {
            let t = c.lean_prop.trim();
            !t.is_empty() && (lenses_emitted || !clause_uses_lens(t))
        };
        let inductive: Vec<&SkeletonInvClause> = hint
            .clauses
            .iter()
            .filter(|c| c.z3_inductive && clause_allowed(c))
            .collect();
        let selected_clauses: Vec<&SkeletonInvClause> = if !inductive.is_empty() {
            inductive
        } else {
            hint.clauses.iter().filter(clause_allowed).collect()
        };

        let clause_exprs: Vec<&str> = selected_clauses
            .iter()
            .map(|c| c.lean_prop.trim())
            .collect();
        let mut clause_tokens: BTreeSet<String> = BTreeSet::new();
        for expr in &clause_exprs {
            clause_tokens.extend(extract_ident_tokens(expr));
        }
        let uses_ro = clause_tokens.contains("ro") && !state_vars.iter().any(|v| v == "ro");
        let uses_rw_0 = clause_tokens.contains("rw_0") && !state_vars.iter().any(|v| v == "rw_0");
        let uses_init_rw =
            clause_tokens.contains("init_rw") && !state_vars.iter().any(|v| v == "init_rw");
        let uses_rw = clause_tokens.contains("rw") && !state_vars.iter().any(|v| v == "rw");
        let uses_lens = clause_exprs.iter().any(|e| clause_uses_lens(e));

        let inv_init_vars = collect_referenced_init_vars(
            &clause_exprs,
            &state_vars,
            &state_var_tys,
            param_names,
            &ir.params,
        );

        let measure_body = hint
            .measure_lean
            .as_deref()
            .map(str::trim)
            .filter(|m| !m.is_empty())
            .unwrap_or("0")
            .to_string();
        let meas_init_vars = if measure_body == "0" {
            Vec::new()
        } else {
            collect_referenced_init_vars(
                &[measure_body.as_str()],
                &state_vars,
                &state_var_tys,
                param_names,
                &ir.params,
            )
        };

        out.push(PreparedLoopInvHint {
            hint,
            state_vars,
            state_var_tys,
            selected_clauses,
            inv_init_vars,
            meas_init_vars,
            measure_body,
            uses_ro,
            uses_rw_0,
            uses_init_rw,
            uses_rw,
            uses_lens,
        });
    }
    out
}

fn clause_needs_parens_in_conj(expr: &str) -> bool {
    let trimmed = expr.trim();
    if trimmed.starts_with('(') && trimmed.ends_with(')') {
        return false;
    }
    trimmed.contains('∨')
        || trimmed.contains('→')
        || trimmed.contains('↔')
        || trimmed.contains('∀')
        || trimmed.contains('∃')
        || trimmed.starts_with("let ")
        || trimmed.starts_with("if ")
}

fn format_loop_binders(
    uses_ro: bool,
    uses_rw_0: bool,
    uses_init_rw: bool,
    uses_rw: bool,
    init_vars: &[(String, ParamTy)],
    state_vars: &[String],
    state_var_tys: &[ParamTy],
) -> String {
    let mut parts: Vec<String> = Vec::with_capacity(init_vars.len() + state_vars.len() + 4);
    if uses_ro {
        parts.push("(ro : List ReadRegion)".to_string());
    }
    if uses_rw_0 {
        parts.push("(rw_0 : List RWRegion)".to_string());
    }
    if uses_init_rw {
        parts.push("(init_rw : List RWRegion)".to_string());
    }
    for (v, ty) in init_vars {
        parts.push(format!("({} : {})", v, lean_param_ty(*ty)));
    }
    for (idx, v) in state_vars.iter().enumerate() {
        let ty = state_var_tys.get(idx).copied().unwrap_or(ParamTy::I64);
        parts.push(format!("({} : {})", v, lean_param_ty(ty)));
    }
    if uses_rw {
        parts.push("(rw : List RWRegion)".to_string());
    }
    if parts.is_empty() {
        String::new()
    } else {
        format!(" {}", parts.join(" "))
    }
}

/// Emit the loop-invariant doc-comment summary plus ready-to-use `private def <fn>LoopInv_blk<H>`
/// and `private def <fn>LoopMeas_blk<H>` declarations for every natural loop header in `prepared`.
fn emit_loop_inv_section(s: &mut String, fn_name: &str, prepared: &[PreparedLoopInvHint<'_>]) {
    if prepared.is_empty() {
        return;
    }

    writeln!(s, "/-!").unwrap();
    writeln!(s, "## Synthesized Loop Invariants & Termination Measures\n").unwrap();
    writeln!(
        s,
        "Pre-filtered off-kernel via trace mining and Z3 Houdini inductiveness checks (advisory"
    )
    .unwrap();
    writeln!(
        s,
        "proof hints; all loop obligations are checked by the Lean kernel)."
    )
    .unwrap();
    for p in prepared {
        let state_desc = if p.state_vars.is_empty() {
            "(none)".to_string()
        } else {
            p.state_vars
                .iter()
                .map(|v| format!("`{}`", v))
                .collect::<Vec<_>>()
                .join(", ")
        };
        writeln!(
            s,
            "- Loop header `blk{}` (state: {}):",
            p.hint.header_block, state_desc
        )
        .unwrap();
        if p.hint.clauses.is_empty() {
            writeln!(s, "  - (no synthesized clauses; defaulting to `True`)").unwrap();
        } else {
            for c in &p.hint.clauses {
                let tag = if c.z3_inductive {
                    "[Houdini-inductive]"
                } else {
                    "[trace-observed]"
                };
                let wrap_tag = if c.requires_no_wrap {
                    " [requires no-wrap]"
                } else {
                    ""
                };
                writeln!(s, "  - {}{} `{}`", tag, wrap_tag, c.lean_prop.trim()).unwrap();
            }
        }
        match p
            .hint
            .measure_lean
            .as_deref()
            .map(str::trim)
            .filter(|m| !m.is_empty())
        {
            Some(m) => {
                let mtag = if p.hint.measure_z3_verified {
                    "[Houdini-inductive]"
                } else {
                    "[trace-observed]"
                };
                writeln!(s, "  - Termination measure {}: `{}`", mtag, m).unwrap();
            }
            None => {
                writeln!(s, "  - Termination measure: none (defaulting to `0`)").unwrap();
            }
        }
    }
    writeln!(s, "-/\n").unwrap();

    for p in prepared {
        let h = p.hint.header_block;
        let inv_binders = format_loop_binders(
            p.uses_ro,
            p.uses_rw_0,
            p.uses_init_rw,
            p.uses_rw,
            &p.inv_init_vars,
            &p.state_vars,
            &p.state_var_tys,
        );
        writeln!(
            s,
            "/-- Synthesized loop invariant candidate for natural loop header `blk{}`. -/",
            h
        )
        .unwrap();
        writeln!(
            s,
            "private def {}LoopInv_blk{}{} : Prop :=",
            fn_name, h, inv_binders
        )
        .unwrap();
        if p.selected_clauses.is_empty() {
            writeln!(s, "  True\n").unwrap();
        } else if p.selected_clauses.len() == 1 {
            writeln!(s, "  {}\n", p.selected_clauses[0].lean_prop.trim()).unwrap();
        } else {
            let formatted: Vec<String> = p
                .selected_clauses
                .iter()
                .map(|c| {
                    let t = c.lean_prop.trim();
                    if clause_needs_parens_in_conj(t) {
                        format!("({})", t)
                    } else {
                        t.to_string()
                    }
                })
                .collect();
            writeln!(s, "  {}\n", formatted.join(" ∧\n  ")).unwrap();
        }

        let meas_binders = format_loop_binders(
            false,
            false,
            false,
            false,
            &p.meas_init_vars,
            &p.state_vars,
            &p.state_var_tys,
        );
        writeln!(
            s,
            "/-- Synthesized termination measure candidate for natural loop header `blk{}`. -/",
            h
        )
        .unwrap();
        writeln!(
            s,
            "private def {}LoopMeas_blk{}{} : Nat :=",
            fn_name, h, meas_binders
        )
        .unwrap();
        writeln!(s, "  {}\n", p.measure_body).unwrap();
    }
}

/// Classify whether a natural loop at `header` uses multi-block `whileStepFuel` rather than
/// single-block / header-body `whileFuel`.
fn is_multiblock_loop(ir: &IrFn, header: usize) -> bool {
    let n = ir.blocks.len();
    if header >= n {
        return true;
    }
    let succs = |bi: usize| -> Vec<usize> {
        match &ir.blocks[bi].term {
            Term::Jump { target, .. } => vec![*target],
            Term::CondBr { t_bid, f_bid, .. } => {
                if t_bid == f_bid {
                    vec![*t_bid]
                } else {
                    vec![*t_bid, *f_bid]
                }
            }
            Term::Switch { cases, .. } => {
                let mut v = Vec::new();
                for &(_, tgt, _) in cases {
                    if !v.contains(&tgt) {
                        v.push(tgt);
                    }
                }
                v
            }
            Term::Ret(_)
            | Term::Unreachable
            | Term::TailCall { .. }
            | Term::CallNoRet { .. }
            | Term::TailCallIndirect { .. } => Vec::new(),
        }
    };

    let mut reachable = vec![false; n];
    let mut q = VecDeque::new();
    reachable[header] = true;
    q.push_back(header);
    while let Some(u) = q.pop_front() {
        for v in succs(u) {
            if v < n && !reachable[v] {
                reachable[v] = true;
                q.push_back(v);
            }
        }
    }

    let back_srcs: Vec<usize> = (0..n)
        .filter(|&b| reachable[b] && succs(b).contains(&header))
        .collect();

    if back_srcs.is_empty() {
        return true;
    }
    if back_srcs.len() == 1 && back_srcs[0] == header {
        return false;
    }
    if back_srcs.len() == 1 {
        let body = back_srcs[0];
        if succs(header).contains(&body)
            && matches!(ir.blocks[body].term, Term::Jump { target, .. } if target == header)
        {
            let other_preds =
                (0..n).any(|b| b != header && reachable[b] && succs(b).contains(&body));
            if !other_preds {
                return false;
            }
        }
    }
    true
}

/// Resolve an `init` variable name to an in-scope expression (either a function entry parameter
/// or a fresh local `let` binding when the initial value is not a direct entry parameter).
#[allow(clippy::too_many_arguments)]
fn resolve_init_arg_expr(
    s: &mut String,
    init_var: &str,
    init_ty: ParamTy,
    header: usize,
    param_names: &[String],
    use_rb_regs: Option<bool>,
    emitted_lets: &mut BTreeSet<String>,
) -> String {
    let base_param = param_names
        .iter()
        .enumerate()
        .find(|(_, p)| {
            p.as_str() == init_var
                || init_var.strip_prefix("init_") == Some(p.as_str())
                || init_var.strip_suffix("_init") == Some(p.as_str())
                || init_var.strip_suffix("_0") == Some(p.as_str())
        });
    if let Some((idx, pname)) = base_param {
        let base_expr = if let Some(is_sret) = use_rb_regs {
            reg_access_for_param(idx, is_sret)
        } else {
            pname.clone()
        };
        match init_ty {
            ParamTy::I64 => return base_expr,
            ParamTy::I32 => return format!("({}.truncate 32)", base_expr),
            _ => {}
        }
    }
    let local_nm = format!("{}_blk{}", init_var, header);
    if emitted_lets.insert(local_nm.clone()) {
        writeln!(
            s,
            "  let {} : {} := sorry -- initial value of `{}` at `blk{}`",
            local_nm,
            lean_param_ty(init_ty),
            init_var,
            header
        )
        .unwrap();
    }
    local_nm
}

fn loop_state_tuple_parts(
    state_vars: &[String],
    state_var_tys: &[ParamTy],
    include_rw: bool,
    bind_rw: bool,
) -> (String, String, String, Vec<String>, Option<String>) {
    let mut tys: Vec<&'static str> = (0..state_vars.len())
        .map(|i| lean_param_ty(state_var_tys.get(i).copied().unwrap_or(ParamTy::I64)))
        .collect();
    let scalar_vars: Vec<String> = state_vars.iter().map(|v| format!("{}'", v)).collect();
    let mut pat_vars: Vec<String> = scalar_vars.clone();
    let rw_arg = if include_rw {
        tys.push("List RWRegion");
        if bind_rw {
            pat_vars.push("rw'".to_string());
            Some("rw'".to_string())
        } else {
            pat_vars.push("_rw'".to_string());
            None
        }
    } else {
        None
    };

    match tys.len() {
        0 => (
            "Unit".to_string(),
            "Unit".to_string(),
            "_st".to_string(),
            Vec::new(),
            None,
        ),
        1 => (
            tys[0].to_string(),
            format!("({})", tys[0]),
            pat_vars[0].clone(),
            scalar_vars,
            rw_arg,
        ),
        _ => {
            let ty = tys.join(" × ");
            let ty_paren = format!("({})", ty);
            let pat = format!("({})", pat_vars.join(", "));
            (ty, ty_paren, pat, scalar_vars, rw_arg)
        }
    }
}

fn format_helper_app(
    name: &str,
    prefix_args: &[String],
    init_args: &[String],
    state_args: &[String],
    suffix_args: &[String],
) -> String {
    let mut parts = Vec::with_capacity(
        1 + prefix_args.len() + init_args.len() + state_args.len() + suffix_args.len(),
    );
    parts.push(name.to_string());
    parts.extend(prefix_args.iter().cloned());
    parts.extend(init_args.iter().cloned());
    parts.extend(state_args.iter().cloned());
    parts.extend(suffix_args.iter().cloned());
    parts.join(" ")
}

const BV_ORACLE_IMPORT: &str = "ProofLib.BV.SmtOracle";
const BV_ORACLE_DISCHARGE_COMMENT: &str =
    "-- replace via: bv-smt bv-discharge <Proof.lean> --vdec --workers 4 --apply";

fn push_bv_oracle_imports(s: &mut String, seen: &mut BTreeSet<String>) {
    push_unique_import(s, seen, false, BV_ORACLE_IMPORT);
    push_unique_import(s, seen, false, "ProofLib.VDec.High.Fuse");
    push_unique_import(s, seen, false, "ProofLib.VDec.Transfer.AutoEquiv");
}

fn emit_bv_oracle_workflow_doc(s: &mut String, target_thm: &str) {
    writeln!(
        s,
        r#"
## Fast Iteration & Parallel Zero-TCB Discharge (`--bv-oracle`)

Two-step workflow for this skeleton (discharge every `bv_oracle` before committing):
1. Structural iteration (`< 0.5s`/turn via warm persistent LSP server):
   - `.agents/skills/lean-ide/lean-ide check <Proof.lean>` (target: `{target_thm}`)
2. One-command parallel zero-TCB discharge (splices verified tactics back in place):
   - `.agents/skills/lean-ide/bv-smt bv-discharge <Proof.lean> --vdec --workers 4 --apply`"#,
        target_thm = target_thm,
    )
    .unwrap();
}

fn emit_bv_leaf_placeholder(s: &mut String, indent: &str, use_bv_oracle: bool) {
    if use_bv_oracle {
        writeln!(s, "{}{}", indent, BV_ORACLE_DISCHARGE_COMMENT).unwrap();
        writeln!(s, "{}bv_oracle", indent).unwrap();
    } else {
        writeln!(s, "{}sorry", indent).unwrap();
    }
}

fn emit_bv_oracle_loop_inv_guide(s: &mut String, header: usize) {
    writeln!(
        s,
        "  -- With `--bv-oracle`, place `bv_oracle` on pure bitvector/arithmetic leaf goals inside"
    )
    .unwrap();
    writeln!(
        s,
        "  -- `refine _hwhile_blk{} ...` after `intro` brings entry hypotheses, loop guard, and",
        header
    )
    .unwrap();
    writeln!(
        s,
        "  -- step transition equalities into context (omitting non-BV state like `List RWRegion`)."
    )
    .unwrap();
    writeln!(s, "  {}", BV_ORACLE_DISCHARGE_COMMENT).unwrap();
}

/// Emit `whileFuel_inv` / `whileStepFuel_inv` proof-obligation templates wiring
/// `<fn>LoopInv_blk<H>` and `<fn>LoopMeas_blk<H>` inside an extracted `<fn>_spec_lemma`.
#[allow(clippy::too_many_arguments)]
fn emit_extract_loop_inv_templates(
    s: &mut String,
    fn_name: &str,
    ir: &IrFn,
    param_names: &[String],
    is_state: bool,
    ro_in_scope: Option<&str>,
    rw_init_in_scope: Option<&str>,
    force_while_step: bool,
    prepared: &[PreparedLoopInvHint<'_>],
    use_bv_oracle: bool,
) {
    if prepared.is_empty() {
        return;
    }
    let mut emitted_lets: BTreeSet<String> = BTreeSet::new();
    let include_rw = is_state && !force_while_step;
    for p in prepared {
        let h = p.hint.header_block;
        let mut prefix_args: Vec<String> = Vec::new();
        if p.uses_ro {
            prefix_args.push(ro_in_scope.unwrap_or("[]").to_string());
        }
        if p.uses_rw_0 || p.uses_init_rw {
            let rw_init_arg = match rw_init_in_scope {
                Some(expr) => expr.to_string(),
                None => {
                    let local_nm = format!("rw0_blk{}", h);
                    if emitted_lets.insert(local_nm.clone()) {
                        writeln!(
                            s,
                            "  let {} : List RWRegion := sorry -- initial `rw` regions at `blk{}`",
                            local_nm, h
                        )
                        .unwrap();
                    }
                    local_nm
                }
            };
            if p.uses_rw_0 {
                prefix_args.push(rw_init_arg.clone());
            }
            if p.uses_init_rw {
                prefix_args.push(rw_init_arg);
            }
        }
        let inv_init_args: Vec<String> = p
            .inv_init_vars
            .iter()
            .map(|(v, ty)| {
                resolve_init_arg_expr(
                    s,
                    v,
                    *ty,
                    h,
                    param_names,
                    None,
                    &mut emitted_lets,
                )
            })
            .collect();
        let meas_init_args: Vec<String> = p
            .meas_init_vars
            .iter()
            .map(|(v, ty)| {
                resolve_init_arg_expr(
                    s,
                    v,
                    *ty,
                    h,
                    param_names,
                    None,
                    &mut emitted_lets,
                )
            })
            .collect();
        let (state_ty, state_ty_paren, inv_pat, state_args, rw_arg) =
            loop_state_tuple_parts(&p.state_vars, &p.state_var_tys, include_rw, p.uses_rw);
        let (_, _, meas_pat, meas_state_args, _) =
            loop_state_tuple_parts(&p.state_vars, &p.state_var_tys, include_rw, false);
        let mut suffix_args: Vec<String> = Vec::new();
        if p.uses_rw {
            if let Some(rw_v) = rw_arg {
                suffix_args.push(rw_v);
            } else if let Some(expr) = rw_init_in_scope {
                suffix_args.push(expr.to_string());
            } else {
                let local_nm = format!("rw_cur_blk{}", h);
                if emitted_lets.insert(local_nm.clone()) {
                    writeln!(
                        s,
                        "  let {} : List RWRegion := sorry -- current `rw` regions at `blk{}`",
                        local_nm, h
                    )
                    .unwrap();
                }
                suffix_args.push(local_nm);
            }
        }
        let inv_app = format_helper_app(
            &format!("{}LoopInv_blk{}", fn_name, h),
            &prefix_args,
            &inv_init_args,
            &state_args,
            &suffix_args,
        );
        let meas_app = format_helper_app(
            &format!("{}LoopMeas_blk{}", fn_name, h),
            &[],
            &meas_init_args,
            &meas_state_args,
            &[],
        );
        let use_step = force_while_step || is_multiblock_loop(ir, h);
        if use_step {
            writeln!(
                s,
                "  -- Synthesized loop-invariant & measure template for `blk{}` (`VDec.High.whileStepFuel_inv`):",
                h
            )
            .unwrap();
            writeln!(
                s,
                "  let inv_blk{} : {} → Prop :=\n    fun {} => {}",
                h, state_ty_paren, inv_pat, inv_app
            )
            .unwrap();
            writeln!(
                s,
                "  let meas_blk{} : {} → Nat :=\n    fun {} => {}",
                h, state_ty_paren, meas_pat, meas_app
            )
            .unwrap();
            writeln!(
                s,
                "  have _hwhile_blk{} : ∀ {{ρ : Type}}\n      (step : {} → Option (VDec.High.LoopStep {} ρ))\n      (Post : ρ → Prop) (s0 : {}) (k : Nat),\n      inv_blk{} s0 → meas_blk{} s0 < k →\n      (∀ t, inv_blk{} t →\n        (∃ t', step t = some (.cont t') ∧ inv_blk{} t' ∧ meas_blk{} t' < meas_blk{} t) ∨\n        (∃ r, step t = some (.done r) ∧ Post r)) →\n      ∃ r, VDec.High.whileStepFuel step k s0 = some r ∧ Post r :=\n    fun step Post _s0 _k hinit hfuel hstep =>\n      VDec.High.whileStepFuel_inv step inv_blk{} meas_blk{} Post hstep hinit hfuel",
                h, state_ty_paren, state_ty_paren, state_ty, h, h, h, h, h, h, h, h
            )
            .unwrap();
        } else {
            writeln!(
                s,
                "  -- Synthesized loop-invariant & measure template for `blk{}` (`VDec.High.whileFuel_inv`):",
                h
            )
            .unwrap();
            writeln!(
                s,
                "  let inv_blk{} : {} → Prop :=\n    fun {} => {}",
                h, state_ty_paren, inv_pat, inv_app
            )
            .unwrap();
            writeln!(
                s,
                "  let meas_blk{} : {} → Nat :=\n    fun {} => {}",
                h, state_ty_paren, meas_pat, meas_app
            )
            .unwrap();
            writeln!(
                s,
                "  have _hwhile_blk{} : ∀ (cond : {} → Bool)\n      (body : {} → Option {})\n      (s0 : {}),\n      inv_blk{} s0 →\n      (∀ t, inv_blk{} t → cond t = true →\n        ∃ t', body t = some t' ∧ inv_blk{} t' ∧ meas_blk{} t' < meas_blk{} t) →\n      ∃ s', VDec.High.whileFuel cond body (meas_blk{} s0 + 1) s0 = some s' ∧\n        inv_blk{} s' ∧ cond s' = false :=\n    fun cond body _s0 hinit hstep =>\n      VDec.High.whileFuel_inv cond body inv_blk{} meas_blk{} hstep hinit",
                h, state_ty_paren, state_ty_paren, state_ty_paren, state_ty, h, h, h, h, h, h, h, h, h
            )
            .unwrap();
        }
        if use_bv_oracle {
            emit_bv_oracle_loop_inv_guide(s, h);
        }
    }
}

/// Emit `VDec.Transfer.whileStepM_ok` proof-obligation templates wiring
/// `<fn>LoopInv_blk<H>` and `<fn>LoopMeas_blk<H>` inside a monadic `<fn>_mprog_ok`.
#[allow(clippy::too_many_arguments)]
fn emit_monadic_mprog_loop_inv_templates(
    s: &mut String,
    fn_name: &str,
    param_names: &[String],
    is_sret: bool,
    callees_expr: &str,
    call_post_fn: &str,
    read_args_fn: &str,
    arg_count: usize,
    ret_count: usize,
    prepared: &[PreparedLoopInvHint<'_>],
    use_bv_oracle: bool,
) {
    if prepared.is_empty() {
        return;
    }
    let mut emitted_lets: BTreeSet<String> = BTreeSet::new();
    let tail_post = format!(
        "(fun rv => {} abiSpec ({} rb {}) {} rv ∗ allocasUninit ab {}IR.allocas 0)",
        call_post_fn, read_args_fn, arg_count, ret_count, fn_name
    );
    let init_rw_expr = format!("(allocasToRWRegions ab {}IR.allocas 0 ++ rwIn rb)", fn_name);
    for p in prepared {
        let h = p.hint.header_block;
        let mut prefix_args: Vec<String> = Vec::new();
        if p.uses_ro {
            prefix_args.push("(sepRegionsToMem (roOf rb))".to_string());
        }
        if p.uses_rw_0 {
            prefix_args.push(init_rw_expr.clone());
        }
        if p.uses_init_rw {
            prefix_args.push(init_rw_expr.clone());
        }
        let inv_init_args: Vec<String> = p
            .inv_init_vars
            .iter()
            .map(|(v, ty)| {
                resolve_init_arg_expr(
                    s,
                    v,
                    *ty,
                    h,
                    param_names,
                    Some(is_sret),
                    &mut emitted_lets,
                )
            })
            .collect();
        let meas_init_args: Vec<String> = p
            .meas_init_vars
            .iter()
            .map(|(v, ty)| {
                resolve_init_arg_expr(
                    s,
                    v,
                    *ty,
                    h,
                    param_names,
                    Some(is_sret),
                    &mut emitted_lets,
                )
            })
            .collect();
        let (state_ty, state_ty_paren, pat, state_args, _) =
            loop_state_tuple_parts(&p.state_vars, &p.state_var_tys, false, false);
        let (rw_binder, suffix_args) = if p.uses_rw {
            ("rw'", vec!["rw'".to_string()])
        } else {
            ("_rw", Vec::new())
        };
        let inv_app = format_helper_app(
            &format!("{}LoopInv_blk{}", fn_name, h),
            &prefix_args,
            &inv_init_args,
            &state_args,
            &suffix_args,
        );
        let meas_app = format_helper_app(
            &format!("{}LoopMeas_blk{}", fn_name, h),
            &[],
            &meas_init_args,
            &state_args,
            &[],
        );
        writeln!(
            s,
            "  -- Synthesized loop-invariant & measure template for `blk{}` (`VDec.Transfer.whileStepM_ok`):",
            h
        )
        .unwrap();
        writeln!(
            s,
            "  let inv_blk{} : {} → List RWRegion → SepProp :=\n    fun {} {} => ⌜{}⌝",
            h, state_ty_paren, pat, rw_binder, inv_app
        )
        .unwrap();
        writeln!(
            s,
            "  let meas_blk{} : {} → Nat :=\n    fun {} => {}",
            h, state_ty_paren, pat, meas_app
        )
        .unwrap();
        writeln!(
            s,
            "  have _hwhile_blk{} : ∀ {{ρ : Type}}\n      (step : {} → MProg (VDec.High.LoopStep {} ρ))\n      (Post : ρ → List RWRegion → SepProp)\n      (s0 : {}) (rw0 : List RWRegion) (k : Nat),\n      meas_blk{} s0 < k →\n      (∀ s rw,\n        MProgOk ({}) (roOf rb)\n          {}\n          (step s) rw (inv_blk{} s rw)\n          (fun res rw' =>\n            rwRegionsOwn rw' ∗ regionsOwn (roOf rb) ∗\n              match res with\n              | .cont s' => ⌜meas_blk{} s' < meas_blk{} s⌝ ∗ inv_blk{} s' rw'\n              | .done r => Post r rw')) →\n      MProgOk ({}) (roOf rb)\n        {}\n        (VDec.Transfer.whileStepM step k s0) rw0 (inv_blk{} s0 rw0)\n        (fun r rw' => rwRegionsOwn rw' ∗ regionsOwn (roOf rb) ∗ Post r rw') :=\n    fun step Post _s0 _rw0 _k hfuel hstep =>\n      VDec.Transfer.whileStepM_ok step inv_blk{} meas_blk{} Post hstep hfuel",
            h,
            state_ty_paren,
            state_ty_paren,
            state_ty,
            h,
            callees_expr,
            tail_post,
            h,
            h,
            h,
            h,
            callees_expr,
            tail_post,
            h,
            h,
            h,
        )
        .unwrap();
        if use_bv_oracle {
            emit_bv_oracle_loop_inv_guide(s, h);
        }
    }
}

/// Emit a ready-to-compile Lean 4 proof skeleton module.
///
/// Automatically wires `VDec.High.structOwn` / `StructCodec` ownership scaffolding whenever
/// `cfg.hints` contains codec-eligible DWARF/CLI `param_structs` hints.
#[cfg_attr(not(test), allow(dead_code))]
pub fn emit_proof_skeleton(
    cfg: &SkeletonConfig<'_>,
    mach: &FnMachCfg,
    hints: &FnHints,
    ir: &IrFn,
) -> String {
    emit_proof_skeleton_with_lenses(cfg, cfg.hints.has_param_struct_lens(), mach, hints, ir)
}

/// Emit a ready-to-compile Lean 4 proof skeleton module with explicit control over whether
/// `--emit-lenses` declarations (`<Struct>.codec`) are emitted in `cfg.decomp_import`.
#[cfg_attr(not(test), allow(dead_code))]
pub fn emit_proof_skeleton_with_lenses(
    cfg: &SkeletonConfig<'_>,
    lenses_emitted: bool,
    mach: &FnMachCfg,
    hints: &FnHints,
    ir: &IrFn,
) -> String {
    emit_proof_skeleton_inner(cfg, lenses_emitted, mach, hints, ir, None, &[])
}

/// Emit a ready-to-compile Lean 4 proof skeleton module enriched with interprocedural region
/// summaries, shared crate-level lens imports, and typed `CalleeEnv` adapter stubs.
#[cfg_attr(not(test), allow(dead_code))]
#[allow(clippy::too_many_arguments)]
pub fn emit_proof_skeleton_interproc(
    cfg: &SkeletonConfig<'_>,
    ir: &IrFn,
    hints: &FnHints,
    pure_elig: Option<&PureEligibility>,
    has_high: bool,
    has_monadic: bool,
    dwarf_hints: Option<&DwarfHints>,
    interproc: Option<&InterprocSkeletonHints>,
) -> String {
    emit_proof_skeleton_full(
        cfg,
        ir,
        hints,
        pure_elig,
        has_high,
        has_monadic,
        dwarf_hints,
        interproc,
        &[],
    )
}

/// Emit a ready-to-compile Lean 4 proof skeleton module enriched with interprocedural region
/// summaries, shared crate-level lens imports, typed `CalleeEnv` adapter stubs, and synthesized
/// loop-invariant / termination-measure hints.
#[allow(clippy::too_many_arguments)]
pub fn emit_proof_skeleton_full(
    cfg: &SkeletonConfig<'_>,
    ir: &IrFn,
    hints: &FnHints,
    pure_elig: Option<&PureEligibility>,
    has_high: bool,
    has_monadic: bool,
    dwarf_hints: Option<&DwarfHints>,
    interproc: Option<&InterprocSkeletonHints>,
    loop_invs: &[SkeletonLoopInvHint],
) -> String {
    let effective_hints = dwarf_hints.unwrap_or(cfg.hints);
    let effective_cfg = SkeletonConfig {
        hints: effective_hints,
        pure_emitted: match pure_elig {
            Some(pe) => pe.eligible,
            None => cfg.pure_emitted,
        },
        monadic_emitted: cfg.monadic_emitted || has_monadic,
        high_emitted: cfg.high_emitted || has_high,
        ..cfg.clone()
    };
    let sym_sigs: Vec<CallSig> = interproc
        .map(|ip| {
            ip.callees
                .iter()
                .enumerate()
                .map(|(i, c)| CallSig {
                    sym_id: i,
                    target: TargetRef::Sym {
                        name: c.sym.clone(),
                        weak: false,
                    },
                    arg_count: c.arg_count,
                    ret_count: c.ret_count,
                    varg_count: 0,
                    vret_count: 0,
                    uses_sret: c.uses_sret,
                    sret_override: None,
                })
                .collect()
        })
        .unwrap_or_default();
    let sret_syms: Vec<usize> = sym_sigs
        .iter()
        .filter(|cs| cs.uses_sret)
        .map(|cs| cs.sym_id)
        .collect();
    let mach = FnMachCfg {
        entry: ir.entry,
        entry_off: 0,
        blocks: Vec::new(),
        sym_sigs,
        sret_syms,
    };
    let lenses_emitted = effective_hints.has_param_struct_lens()
        || interproc.is_some_and(|ip| {
            ip.shared_lenses_import
                .as_deref()
                .is_some_and(|s| !s.trim().is_empty())
                || ip.param_access.iter().any(|(_, a)| match a {
                    SkeletonParamAccess::StructReadOnly(st)
                    | SkeletonParamAccess::StructReadWrite(st) => {
                        struct_param_has_codec(effective_hints, st)
                    }
                    _ => false,
                })
        });
    emit_proof_skeleton_inner(
        &effective_cfg,
        lenses_emitted,
        &mach,
        hints,
        ir,
        interproc,
        loop_invs,
    )
}

/// Format a ProofLib V2 `CallSpec` body using typed constructors (`CallSpec.fn0`..`fn8`,
/// `fn*_void`, `fn*_pair`, `sret*`) or an explicit `RegLoc` signature when FP/SIMD (`v0..v7`)
/// arguments or returns are present.
fn format_v2_call_spec_body(
    gpr_args: usize,
    vreg_args: &[u8],
    is_sret: bool,
    gpr_rets: usize,
    vreg_rets: &[u8],
    stack_need: usize,
    param_names: &[String],
    indent: &str,
) -> String {
    let mut s = String::new();
    let has_v = !vreg_args.is_empty() || !vreg_rets.is_empty();
    let stack_arg = if stack_need > 0 {
        format!(" (stackNeed := {})", stack_need)
    } else {
        String::new()
    };

    let has_typed_ctor = !has_v
        && ((is_sret && gpr_rets == 0 && gpr_args <= 4)
            || (!is_sret && gpr_rets == 0 && gpr_args <= 8)
            || (!is_sret && gpr_rets == 1 && gpr_args <= 8)
            || (!is_sret && gpr_rets == 2 && gpr_args <= 4));
    if !has_typed_ctor {
        let mut arg_locs: Vec<String> = Vec::new();
        if is_sret {
            arg_locs.push("RegLoc.sret".to_string());
        }
        for i in 0..gpr_args.min(8) {
            arg_locs.push(format!("RegLoc.x ⟨{}, by decide⟩", i));
        }
        for &v in vreg_args {
            arg_locs.push(format!("RegLoc.v ⟨{}, by decide⟩", v));
        }
        let mut ret_locs: Vec<String> = Vec::new();
        for i in 0..gpr_rets.min(2) {
            ret_locs.push(format!("RegLoc.x ⟨{}, by decide⟩", i));
        }
        for &v in vreg_rets {
            ret_locs.push(format!("RegLoc.v ⟨{}, by decide⟩", v));
        }
        let _ = writeln!(s, "{indent}{{ sig :=");
        let _ = writeln!(s, "{indent}    {{ argLocs := [{}],", arg_locs.join(", "));
        let _ = writeln!(s, "{indent}      retLocs := [{}],", ret_locs.join(", "));
        let _ = writeln!(s, "{indent}      stackNeed := {} }},", stack_need);
        let _ = writeln!(s, "{indent}  pre := fun _args => emp,");
        let _ = writeln!(s, "{indent}  post := fun _args _rets => emp }}");
        return s;
    }

    let total_args = gpr_args + usize::from(is_sret);
    let mut binders: Vec<String> = Vec::with_capacity(total_args);
    for idx in 0..total_args {
        if let Some(name) = param_names.get(idx) {
            binders.push(format!("_{}", name));
        } else if is_sret && idx == 0 {
            binders.push("_sret".to_string());
        } else {
            let arg_i = if is_sret { idx - 1 } else { idx };
            binders.push(format!("_x{}", arg_i));
        }
    }
    let pre_expr = if binders.is_empty() {
        "emp".to_string()
    } else {
        format!("fun {} => emp", binders.join(" "))
    };
    let post_expr = match (is_sret, gpr_rets) {
        (true, 0) | (false, 0) => {
            if binders.is_empty() {
                "emp".to_string()
            } else {
                format!("fun {} => emp", binders.join(" "))
            }
        }
        (false, 1) => {
            if binders.is_empty() {
                "fun _ret => emp".to_string()
            } else {
                format!("fun {} _ret => emp", binders.join(" "))
            }
        }
        (false, 2) => {
            if binders.is_empty() {
                "fun _r0 _r1 => emp".to_string()
            } else {
                format!("fun {} _r0 _r1 => emp", binders.join(" "))
            }
        }
        _ => "fun _args _rets => emp".to_string(),
    };

    let ctor = if is_sret {
        format!("CallSpec.sret{}", gpr_args)
    } else {
        match gpr_rets {
            0 => format!("CallSpec.fn{}_void", gpr_args),
            1 => format!("CallSpec.fn{}", gpr_args),
            2 => format!("CallSpec.fn{}_pair", gpr_args),
            _ => unreachable!(),
        }
    };
    let _ = writeln!(s, "{indent}{ctor}{stack_arg}");
    let _ = writeln!(s, "{indent}  (pre := {pre_expr})");
    let _ = writeln!(s, "{indent}  (post := {post_expr})");
    s
}

/// Emit a clean, `module`-hygienic ProofLib V2 (`ProofLib.ABI.V2` + `ProofLib.VDec.V2`)
/// proof skeleton module.
#[allow(clippy::too_many_arguments)]
pub fn emit_v2_proof_skeleton(
    cfg: &SkeletonConfig<'_>,
    mach: &FnMachCfg,
    hints: &FnHints,
    ir: &IrFn,
    atom_has_relocs: bool,
    atom_has_call_relocs: bool,
    interproc: Option<&InterprocSkeletonHints>,
) -> String {
    let mut s = String::new();

    // Apache 2.0 license header BEFORE `module`.
    let _ = writeln!(s, "/-");
    let _ = writeln!(s, "Copyright 2026 Google LLC");
    let _ = writeln!(s);
    let _ = writeln!(
        s,
        "All code is licensed under the Apache License, Version 2.0 (the \"Apache 2.0\"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0"
    );
    let _ = writeln!(s);
    let _ = writeln!(
        s,
        "Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an \"AS IS\" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and"
    );
    let _ = writeln!(s, "limitations under the License.");
    let _ = writeln!(s, "-/\n");

    let _ = writeln!(s, "module\n");

    // Public imports: only what appears in the public theorem / CallSpec signature.
    let _ = writeln!(s, "public import ProofLib.ABI.V2");
    if !cfg.atom_import.trim().is_empty() {
        let _ = writeln!(s, "public import {}", cfg.atom_import.trim());
    }
    let mut seen_pub: BTreeSet<String> = BTreeSet::new();
    seen_pub.insert("ProofLib.ABI.V2".to_string());
    if !cfg.atom_import.trim().is_empty() {
        seen_pub.insert(cfg.atom_import.trim().to_string());
    }
    for imp in cfg.extra_imports {
        let t = imp.trim();
        if !t.is_empty() && seen_pub.insert(t.to_string()) {
            let _ = writeln!(s, "public import {}", t);
        }
    }
    // Private proof-only imports.
    let _ = writeln!(s, "import ProofLib.VDec.V2");
    let _ = writeln!(s, "import {}", cfg.decomp_import);
    if cfg.use_bv_oracle {
        let _ = writeln!(s, "import ProofLib.BV.SmtOracle");
    }
    let _ = writeln!(s);

    let _ = writeln!(
        s,
        "/-!\n# ProofLib V2 Proof Skeleton for `{}` (`{}`)\n\n\
         Auto-generated by `arm64-decompile --v2 --emit-skeleton`.\n\
         Replace the placeholder `CallSpec` pre/postconditions and complete the IPM proof below.\n-/\n",
        cfg.fn_name, cfg.debug_name
    );

    let _ = writeln!(s, "set_option autoImplicit false\n");
    let _ = writeln!(s, "public section\n");
    let _ = writeln!(s, "namespace {}\n", cfg.namespace);

    let mut opens = vec![
        "Arm64".to_string(),
        "AtomSep".to_string(),
        "AtomSep.IPM".to_string(),
        "AtomSep.ABI.V2".to_string(),
        "VDec.V2".to_string(),
    ];
    for o in cfg.extra_opens {
        let t = o.trim();
        if !t.is_empty() && !opens.iter().any(|x| x == t) {
            opens.push(t.to_string());
        }
    }
    let _ = writeln!(s, "open {}\n", opens.join(" "));

    // Discover entry argument locations & return locations.
    let entry_ssa = hints
        .block_ins
        .get(mach.entry)
        .map(|b| b.ssa_locs.as_slice())
        .unwrap_or(&[]);
    let is_sret = entry_ssa
        .first()
        .is_some_and(|(loc, _)| matches!(loc, Loc::Gpr(8)));
    let gpr_args = entry_ssa
        .iter()
        .filter_map(|(loc, _)| match *loc {
            Loc::Gpr(g) if g < 8 => Some(g as usize + 1),
            _ => None,
        })
        .max()
        .unwrap_or(0);
    let vreg_args: Vec<u8> = entry_ssa
        .iter()
        .filter_map(|(loc, _)| match *loc {
            Loc::Vreg(v) if v < 8 => Some(v),
            _ => None,
        })
        .collect();
    let gpr_rets = hints.ret_regs.len();
    let vreg_rets = &hints.ret_vregs;
    let stack_need = hints.layout.frame_size + hints.layout.max_callee_stack;
    let param_names = cfg
        .hints
        .resolve_param_names(gpr_args + usize::from(is_sret) + vreg_args.len());

    // Collect actually-called `SymId`s from `ir`.
    let mut called_syms: BTreeSet<usize> = BTreeSet::new();
    for blk in &ir.blocks {
        for op in &blk.ops {
            if let Op::Call { sym, .. } = *op {
                called_syms.insert(sym);
            }
        }
        match blk.term {
            Term::TailCall { sym_id, .. } => {
                called_syms.insert(sym_id);
            }
            Term::CallNoRet { sym, .. } => {
                called_syms.insert(sym);
            }
            _ => {}
        }
    }

    // Build callee specs and FnSpecAt hypotheses for every called symbol.
    struct V2CalleeStub {
        spec_name: String,
        hyp_name: String,
        addr_expr: String,
        sig_label: String,
        body: String,
    }
    let mut callee_stubs: Vec<V2CalleeStub> = Vec::new();
    let mut used_callee_names: BTreeSet<String> = BTreeSet::new();
    for &sym_id in &called_syms {
        let Some(cs) = mach.sym_sigs.get(sym_id) else {
            continue;
        };
        let (raw_name, addr_expr) = match &cs.target {
            TargetRef::Sym { name, .. } => (
                name.clone(),
                format!("pl.symAddr \"{}\"", name),
            ),
            TargetRef::Atom { id_expr, sec_off } => {
                let short = id_expr
                    .rsplit('.')
                    .next()
                    .unwrap_or(id_expr)
                    .strip_suffix("AtomId")
                    .unwrap_or(id_expr);
                let addr = if *sec_off == 0 {
                    format!("pl.atomAddr {}", id_expr)
                } else {
                    format!("pl.atomAddr {} + {}#64", id_expr, sec_off)
                };
                (short.to_string(), addr)
            }
        };
        let base_ident = sanitize_lean_ident(&raw_name, &format!("callee{}", sym_id));
        let mut unique = base_ident.clone();
        let mut suffix = 1usize;
        while !used_callee_names.insert(unique.clone()) {
            unique = format!("{}_{}", base_ident, suffix);
            suffix += 1;
        }
        let callee_stack = interproc
            .and_then(|ip| ip.callees.get(sym_id))
            .map(|c| c.stack_need)
            .unwrap_or(0);
        let callee_vargs: Vec<u8> = (0..cs.varg_count.min(8) as u8).collect();
        let callee_vrets: Vec<u8> = (0..cs.vret_count.min(8) as u8).collect();
        let body = format_v2_call_spec_body(
            cs.arg_count,
            &callee_vargs,
            cs.uses_sret,
            cs.ret_count,
            &callee_vrets,
            callee_stack,
            &[],
            "  ",
        );
        callee_stubs.push(V2CalleeStub {
            spec_name: format!("{}Spec", unique),
            hyp_name: format!("h_{}", unique),
            addr_expr,
            sig_label: raw_name,
            body,
        });
    }

    for c in &callee_stubs {
        let _ = writeln!(
            s,
            "/-- Placeholder V2 `CallSpec` for callee `{}`; replace with imported callee spec. -/",
            c.sig_label
        );
        let _ = writeln!(s, "private def {} : CallSpec :=", c.spec_name);
        s.push_str(&c.body);
        let _ = writeln!(s);
    }

    // Main function CallSpec.
    let _ = writeln!(
        s,
        "/-- ProofLib V2 calling-convention-abstract contract for `{}` (`{}`). -/",
        cfg.fn_name, cfg.debug_name
    );
    let _ = writeln!(s, "@[expose] def {}Spec : CallSpec :=", cfg.fn_name);
    s.push_str(&format_v2_call_spec_body(
        gpr_args,
        &vreg_args,
        is_sret,
        gpr_rets,
        vreg_rets,
        stack_need,
        &param_names,
        "  ",
    ));
    let _ = writeln!(s);

    // Choose the appropriate V2 soundness bridge.
    let has_dead_blocks = mach.blocks.iter().any(|b| b.is_unreachable);
    let has_live_call_relocs = mach.blocks.iter().filter(|b| !b.is_unreachable).any(|b| {
        b.insts.iter().chain(b.term.iter()).any(|mi| {
            matches!(
                mi.reloc,
                crate::fn_lift::RelocExpect::Call26 { .. }
                    | crate::fn_lift::RelocExpect::Call26Sret { .. }
                    | crate::fn_lift::RelocExpect::Jump26 { .. }
                    | crate::fn_lift::RelocExpect::Jump26Sret { .. }
            )
        })
    });
    let (bridge_name, needs_veneer) = if !atom_has_relocs && !has_dead_blocks {
        ("liftFn_abiCallOk_decompiled_noRelocs", false)
    } else if !atom_has_call_relocs && !has_dead_blocks {
        ("liftFn_abiCallOk_decompiled_noCallRelocs", false)
    } else if !has_live_call_relocs && has_dead_blocks {
        ("liftFn_abiCallOk_decompiled_deadBlocks", false)
    } else {
        ("liftFn_abiCallOk_decompiled", true)
    };

    let _ = writeln!(
        s,
        "/-- V2 machine-code correctness theorem for `{}` (`{}`). -/",
        cfg.fn_name, cfg.debug_name
    );
    let _ = writeln!(
        s,
        "public theorem {}_abiCallOk {{onExit : ProcessOutcome → Prop}} {{pl : LinkPlacement}}",
        cfg.fn_name
    );
    let _ = writeln!(s, "    {{ctx : SepProp}} [SepPersistent ctx]");
    let _ = writeln!(s, "    (hcode : ctx ⊢ CodeAtomLoaded {} pl)", cfg.atom_expr);
    if needs_veneer {
        let _ = writeln!(
            s,
            "    (hven : ctx ⊢ AtomVeneersLoaded {} pl)",
            cfg.atom_expr
        );
    }
    for c in &callee_stubs {
        let _ = writeln!(
            s,
            "    ({} : ctx ⊢ FnSpecAt onExit ({}) {})",
            c.hyp_name, c.addr_expr, c.spec_name
        );
    }
    let _ = writeln!(
        s,
        "    : AbiCallOk onExit (pl.atomAddr {}.id) ctx {}Spec.toAbiSpec {}Spec.sig.flavor := by",
        cfg.atom_expr, cfg.fn_name, cfg.fn_name
    );
    if needs_veneer {
        let _ = writeln!(
            s,
            "  refine VDec.V2.{} {} {}MachCFG {}Hints {}IR {}Spec",
            bridge_name, cfg.atom_expr, cfg.fn_name, cfg.fn_name, cfg.fn_name, cfg.fn_name
        );
        let _ = writeln!(s, "    hcode hven {}_decompiled ?_", cfg.fn_name);
    } else {
        let _ = writeln!(
            s,
            "  refine VDec.V2.{} {} {}MachCFG {}Hints {}IR {}Spec",
            bridge_name, cfg.atom_expr, cfg.fn_name, cfg.fn_name, cfg.fn_name, cfg.fn_name
        );
        let _ = writeln!(s, "    hcode {}_decompiled ?_", cfg.fn_name);
    }
    let _ = writeln!(s, "  v2_start");
    let _ = writeln!(s, "  wp_steps");
    for c in &callee_stubs {
        let _ = writeln!(
            s,
            "  -- Callee `{}`: use `wp_call {}` (with `{}`)",
            c.sig_label, c.spec_name, c.hyp_name
        );
    }
    if has_dead_blocks {
        let _ = writeln!(
            s,
            "  -- Dead/cold blocks are lifted to `Term.unreachable`; discharge with `wp_unreachable`."
        );
    }
    let _ = writeln!(s, "  wp_ret");
    if cfg.use_bv_oracle {
        let _ = writeln!(s, "  bv_oracle");
    } else {
        let _ = writeln!(s, "  sorry");
    }
    let _ = writeln!(s);
    let _ = writeln!(s, "end {}", cfg.namespace);
    let _ = writeln!(s, "end");
    s
}

fn emit_proof_skeleton_inner(
    cfg: &SkeletonConfig<'_>,
    lenses_emitted: bool,
    mach: &FnMachCfg,
    hints: &FnHints,
    ir: &IrFn,
    interproc: Option<&InterprocSkeletonHints>,
    loop_invs: &[SkeletonLoopInvHint],
) -> String {
    if cfg.monadic_emitted {
        if let Ok(plan) = monadic_emit::validate_monadic_ir(ir) {
            return emit_monadic_skeleton(
                cfg,
                lenses_emitted,
                mach,
                hints,
                ir,
                &plan,
                interproc,
                loop_invs,
            );
        }
    }

    let pure_shape = if cfg.pure_emitted {
        classify_pure_shape(mach, hints, ir)
    } else {
        None
    };

    if let Some(shape) = pure_shape {
        emit_extract_skeleton(cfg, lenses_emitted, hints, ir, shape, interproc, loop_invs)
    } else {
        emit_lowir_skeleton(
            cfg,
            lenses_emitted,
            mach,
            hints,
            ir,
            interproc,
            loop_invs,
        )
    }
}

fn emit_license_header(s: &mut String) {
    writeln!(
        s,
        r#"/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/"#
    )
    .unwrap();
}

fn emit_extract_skeleton(
    cfg: &SkeletonConfig<'_>,
    lenses_emitted: bool,
    fn_hints: &FnHints,
    ir: &IrFn,
    shape: SkeletonPureShape,
    interproc: Option<&InterprocSkeletonHints>,
    loop_invs: &[SkeletonLoopInvHint],
) -> String {
    let mut s = String::new();
    emit_license_header(&mut s);

    let param_names = cfg.hints.resolve_param_names(ir.params.len());
    let prepared_loop_invs = prepare_loop_inv_hints(loop_invs, ir, &param_names, lenses_emitted);
    let struct_wirings =
        collect_struct_param_wirings(cfg.hints, &param_names, shape.is_sret, lenses_emitted);
    let codec_count = struct_wirings.iter().filter(|w| w.has_codec).count();
    let ip_flags = analyze_interproc(interproc, cfg.hints);
    let callee_stubs = build_callee_stubs(None, interproc);
    let need_lens_import = codec_count > 0
        || ip_flags.shared_lenses_import.is_some()
        || ip_flags.has_struct_access
        || prepared_loop_invs.iter().any(|p| p.uses_lens);
    let decomp_is_public =
        (codec_count > 0 && ip_flags.shared_lenses_import.is_none()) || ip_flags.has_callees;

    let bridge_mod = if shape.is_state {
        "ProofLib.VDec.Extract.StateBridge"
    } else {
        "ProofLib.VDec.Extract.Bridge"
    };

    writeln!(s, "\nmodule\n").unwrap();
    let mut seen_imports: BTreeSet<String> = BTreeSet::new();
    push_unique_import(&mut s, &mut seen_imports, true, "ProofLib.VDec.Lift.FnSound");
    if ip_flags.has_callees {
        push_unique_import(&mut s, &mut seen_imports, true, "ProofLib.VDec.Lift.AbiBridge");
    }
    if need_lens_import {
        push_unique_import(&mut s, &mut seen_imports, true, "ProofLib.VDec.High.Lens");
    } else if ip_flags.has_ptr_access {
        push_unique_import(
            &mut s,
            &mut seen_imports,
            true,
            "ProofLib.VDec.Extract.StateSound",
        );
    }
    push_unique_import(&mut s, &mut seen_imports, true, cfg.atom_import);
    if let Some(sl_imp) = ip_flags.shared_lenses_import {
        push_unique_import(&mut s, &mut seen_imports, true, sl_imp);
    }
    for imp in cfg.extra_imports {
        push_unique_import(&mut s, &mut seen_imports, true, imp);
    }
    push_unique_import(&mut s, &mut seen_imports, decomp_is_public, cfg.decomp_import);
    push_unique_import(&mut s, &mut seen_imports, false, bridge_mod);
    if codec_count > 1 || ip_flags.needs_rw_sep_perm {
        push_unique_import(&mut s, &mut seen_imports, false, "ProofLib.Sep.Tactics");
    }
    if cfg.high_emitted {
        push_unique_import(&mut s, &mut seen_imports, false, "ProofLib.VDec.High.Fuse");
        push_unique_import(&mut s, &mut seen_imports, false, "ProofLib.VDec.High.Control");
    } else if !prepared_loop_invs.is_empty() {
        push_unique_import(&mut s, &mut seen_imports, false, "ProofLib.VDec.High.Control");
    }
    if cfg.use_bv_oracle {
        push_bv_oracle_imports(&mut s, &mut seen_imports);
    }

    let fn_name = cfg.fn_name;
    let stack_need = fn_hints.layout.frame_size + fn_hints.layout.max_callee_stack;

    let mut opens = vec![
        "Arm64",
        "Arm64.Process",
        "AtomSep",
        "AtomSep.ObjLink",
        "VDec.IR",
        "VDec.Lift",
        "VDec.Extract",
    ];
    if need_lens_import {
        opens.push("VDec.High");
    }
    if let Some(sl_ns) = ip_flags.shared_lenses_ns {
        if sl_ns != cfg.namespace && !opens.contains(&sl_ns) {
            opens.push(sl_ns);
        }
    }
    for o in cfg.extra_opens {
        let t = o.trim();
        if !t.is_empty() && !opens.contains(&t) {
            opens.push(t);
        }
    }

    if cfg.use_bv_oracle {
        writeln!(
            s,
            r#"
/-!
# Proof Skeleton for `{fn_name}` (`{debug_name}`)

Auto-generated by `tools/arm64-decompile --emit-skeleton --bv-oracle`.
Fill in the target contract definitions (`{fn_name}Pre`, `{fn_name}Model`, framing regions),
prove the structural logic in `{fn_name}_spec_lemma`, and discharge all `bv_oracle` leaves."#,
            fn_name = fn_name,
            debug_name = cfg.debug_name,
        )
        .unwrap();
        emit_bv_oracle_workflow_doc(&mut s, &format!("{fn_name}_spec_lemma"));
        writeln!(
            s,
            r#"-/

public section

set_option autoImplicit false

namespace {ns}

open {opens}
"#,
            ns = cfg.namespace,
            opens = opens.join(" "),
        )
        .unwrap();
    } else {
        writeln!(
            s,
            r#"
/-!
# Proof Skeleton for `{fn_name}` (`{debug_name}`)

Auto-generated by `tools/arm64-decompile --emit-skeleton`.
Fill in the target contract definitions (`{fn_name}Pre`, `{fn_name}Model`, framing regions)
and replace the `sorry` in `{fn_name}_spec_lemma` with the functional correctness proof.
-/

public section

set_option autoImplicit false

namespace {ns}

open {opens}
"#,
            fn_name = fn_name,
            debug_name = cfg.debug_name,
            ns = cfg.namespace,
            opens = opens.join(" "),
        )
        .unwrap();
    }

    // Document entry parameter mapping.
    if !param_names.is_empty() {
        writeln!(s, "-- Parameter register mapping:").unwrap();
        for (i, nm) in param_names.iter().enumerate() {
            let struct_note = struct_wirings
                .iter()
                .find(|w| w.param_idx == i)
                .map(|w| {
                    if w.has_codec {
                        format!("  [struct `*{}`, codec `{}.codec`]", w.struct_name, w.struct_name)
                    } else {
                        format!("  [struct `*{}`]", w.struct_name)
                    }
                })
                .unwrap_or_default();
            writeln!(
                s,
                "--   `{}` : BitVec 64  (from `{}`){}",
                nm,
                reg_access_for_param(i, shape.is_sret),
                struct_note
            )
            .unwrap();
        }
        writeln!(s).unwrap();
    }
    emit_struct_codec_scaffolding(&mut s, fn_name, &struct_wirings);
    emit_interproc_region_scaffolding(&mut s, fn_name, &param_names, shape.is_sret, cfg.hints, interproc);
    emit_interproc_callee_stubs(&mut s, cfg, &callee_stubs);

    // Target function name in Decomp module (`High`/`HighFuel` or `Pure`/`PureFuel`).
    let eval_fn_stem = match (cfg.high_emitted, shape.is_cyclic) {
        (true, false) => format!("{}High", fn_name),
        (true, true) => format!("{}HighFuel", fn_name),
        (false, false) => format!("{}Pure", fn_name),
        (false, true) => format!("{}PureFuel", fn_name),
    };
    let ro_name = if shape.is_state { "ro" } else { "mem" };

    // Build binders and call arguments for `<fn>_spec_lemma`.
    let mut lemma_binders = Vec::new();
    let mut eval_args = Vec::new();
    let mut rb_eval_args = Vec::new();
    if shape.is_state || shape.is_cyclic {
        if shape.uses_sym {
            lemma_binders.push("(symAddr : SymId → BitVec 64)".to_string());
            eval_args.push("symAddr".to_string());
            rb_eval_args.push(format!("(symAddrOfSigs pl {}MachCFG.symSigs)", fn_name));
        }
        if shape.uses_mem {
            lemma_binders.push(format!("({} : List ReadRegion)", ro_name));
            eval_args.push(ro_name.to_string());
            let regions_fn = if shape.is_state { "roOf" } else { "regsOf" };
            rb_eval_args.push(format!("(sepRegionsToMem ({} rb))", regions_fn));
        }
    } else if !shape.is_pure_reg {
        lemma_binders.push("(symAddr : SymId → BitVec 64)".to_string());
        lemma_binders.push("(mem : List ReadRegion)".to_string());
        eval_args.push("symAddr".to_string());
        eval_args.push("mem".to_string());
        rb_eval_args.push(format!("(symAddrOfSigs pl {}MachCFG.symSigs)", fn_name));
        rb_eval_args.push("(sepRegionsToMem (regsOf rb))".to_string());
    }
    if shape.is_cyclic {
        lemma_binders.push("(fuel : Nat)".to_string());
        eval_args.push("fuel".to_string());
        rb_eval_args.push("(fuelOf rb)".to_string());
    }
    for (i, nm) in param_names.iter().enumerate() {
        lemma_binders.push(format!("({} : BitVec 64)", nm));
        eval_args.push(nm.clone());
        rb_eval_args.push(reg_access_for_param(i, shape.is_sret));
    }
    if shape.is_state {
        lemma_binders.push("(rw : List RWRegion)".to_string());
        eval_args.push("rw".to_string());
        rb_eval_args.push("(rwIn rb)".to_string());
    }

    let eval_call = if eval_args.is_empty() {
        eval_fn_stem.clone()
    } else {
        format!("{} {}", eval_fn_stem, eval_args.join(" "))
    };

    // Optional synthesized loop-invariant summary & helper declarations.
    emit_loop_inv_section(&mut s, fn_name, &prepared_loop_invs);

    let ro_in_scope: Option<&str> = if (shape.is_state || shape.is_cyclic) && shape.uses_mem {
        Some(ro_name)
    } else if !shape.is_state && !shape.is_cyclic && !shape.is_pure_reg {
        Some("mem")
    } else {
        None
    };
    let rw_init_in_scope: Option<&str> = if shape.is_state { Some("rw") } else { None };

    // Spec lemma signature.
    // Only place `bv_oracle` directly as the top-level proof placeholder on acyclic,
    // non-stateful goals without synthesized loop-invariant templates; cyclic/stateful
    // goals use `whileFuel` / `List RWRegion` and require structural loop proofs before
    // discharging pure bitvector side conditions with `bv_oracle`.
    let direct_bv_oracle =
        cfg.use_bv_oracle && !shape.is_cyclic && !shape.is_state && prepared_loop_invs.is_empty();
    writeln!(s, "/-- Core functional correctness obligation for `{}`. -/", fn_name).unwrap();
    match (shape.is_state, shape.is_pure_reg, shape.is_cyclic, shape.ret_count) {
        (false, true, false, 1) => {
            writeln!(
                s,
                "private theorem {}_spec_lemma {} (retVal : BitVec 64) :",
                fn_name,
                lemma_binders.join(" ")
            )
            .unwrap();
            writeln!(s, "    {} = retVal := by", eval_call).unwrap();
            emit_extract_loop_inv_templates(
                &mut s,
                fn_name,
                ir,
                &param_names,
                false,
                ro_in_scope,
                rw_init_in_scope,
                false,
                &prepared_loop_invs,
                cfg.use_bv_oracle,
            );
            emit_bv_leaf_placeholder(&mut s, "  ", direct_bv_oracle);
            writeln!(s).unwrap();
        }
        (false, _, _, 1) => {
            writeln!(
                s,
                "private theorem {}_spec_lemma {} (retVal : BitVec 64) :",
                fn_name,
                lemma_binders.join(" ")
            )
            .unwrap();
            writeln!(s, "    {} = some retVal := by", eval_call).unwrap();
            emit_extract_loop_inv_templates(
                &mut s,
                fn_name,
                ir,
                &param_names,
                false,
                ro_in_scope,
                rw_init_in_scope,
                false,
                &prepared_loop_invs,
                cfg.use_bv_oracle,
            );
            emit_bv_leaf_placeholder(&mut s, "  ", direct_bv_oracle);
            writeln!(s).unwrap();
        }
        (false, _, _, 2) => {
            writeln!(
                s,
                "private theorem {}_spec_lemma {} (r0 r1 : BitVec 64) :",
                fn_name,
                lemma_binders.join(" ")
            )
            .unwrap();
            writeln!(s, "    {} = some (r0, r1) := by", eval_call).unwrap();
            emit_extract_loop_inv_templates(
                &mut s,
                fn_name,
                ir,
                &param_names,
                false,
                ro_in_scope,
                rw_init_in_scope,
                false,
                &prepared_loop_invs,
                cfg.use_bv_oracle,
            );
            emit_bv_leaf_placeholder(&mut s, "  ", direct_bv_oracle);
            writeln!(s).unwrap();
        }
        (true, _, _, 0) => {
            writeln!(
                s,
                "private theorem {}_spec_lemma {} (rwOut : List RWRegion) :",
                fn_name,
                lemma_binders.join(" ")
            )
            .unwrap();
            writeln!(s, "    {} = some rwOut := by", eval_call).unwrap();
            emit_extract_loop_inv_templates(
                &mut s,
                fn_name,
                ir,
                &param_names,
                true,
                ro_in_scope,
                rw_init_in_scope,
                false,
                &prepared_loop_invs,
                cfg.use_bv_oracle,
            );
            emit_bv_leaf_placeholder(&mut s, "  ", direct_bv_oracle);
            writeln!(s).unwrap();
        }
        (true, _, _, 1) => {
            writeln!(
                s,
                "private theorem {}_spec_lemma {} (retVal : BitVec 64) (rwOut : List RWRegion) :",
                fn_name,
                lemma_binders.join(" ")
            )
            .unwrap();
            writeln!(s, "    {} = some (retVal, rwOut) := by", eval_call).unwrap();
            emit_extract_loop_inv_templates(
                &mut s,
                fn_name,
                ir,
                &param_names,
                true,
                ro_in_scope,
                rw_init_in_scope,
                false,
                &prepared_loop_invs,
                cfg.use_bv_oracle,
            );
            emit_bv_leaf_placeholder(&mut s, "  ", direct_bv_oracle);
            writeln!(s).unwrap();
        }
        (true, _, _, 2) => {
            writeln!(
                s,
                "private theorem {}_spec_lemma {} (r0 r1 : BitVec 64) (rwOut : List RWRegion) :",
                fn_name,
                lemma_binders.join(" ")
            )
            .unwrap();
            writeln!(s, "    {} = some (r0, r1, rwOut) := by", eval_call).unwrap();
            emit_extract_loop_inv_templates(
                &mut s,
                fn_name,
                ir,
                &param_names,
                true,
                ro_in_scope,
                rw_init_in_scope,
                false,
                &prepared_loop_invs,
                cfg.use_bv_oracle,
            );
            emit_bv_leaf_placeholder(&mut s, "  ", direct_bv_oracle);
            writeln!(s).unwrap();
        }
        _ => {}
    }

    // Choose exact bridge theorem + consequence wrapper.
    let (lift_thm, conseq_thm, spec_ctor) = match (
        shape.is_state,
        shape.is_pure_reg,
        shape.is_cyclic,
        shape.ret_count,
        shape.is_sret,
    ) {
        (false, true, false, 1, false) => (
            "liftFnAtom_extractPure_reg_sound",
            "abiCallOk_of_pureReg_spec_conseq",
            "pureRegAbiSpec",
        ),
        (false, true, true, 1, false) => (
            "liftFnAtom_pure_reg_sound",
            "abiCallOk_of_pureReg_spec_conseq",
            "pureRegAbiSpec",
        ),
        (false, false, false, 1, _) => (
            "liftFnAtom_extractPure_sound",
            "abiCallOk_of_pure_spec_conseq",
            "pureAbiSpec",
        ),
        (false, false, true, 1, _) => (
            "liftFnAtom_pure_sound",
            "abiCallOk_of_pure_spec_conseq",
            "pureAbiSpec",
        ),
        (false, _, false, 2, _) => (
            "liftFnAtom_extractPure_pairRel_sound",
            "abiCallOk_of_purePairRel_spec_conseq",
            "purePairRelAbiSpec",
        ),
        (false, _, true, 2, _) => (
            "liftFnAtom_pure_pairRel_sound",
            "abiCallOk_of_purePairRel_spec_conseq",
            "purePairRelAbiSpec",
        ),
        (true, _, false, 0, true) => (
            "liftFnAtom_extractState_sret_void_sound",
            "abiCallOk_of_stateVoid_spec_conseq",
            "stateVoidAbiSpec",
        ),
        (true, _, true, 0, true) => (
            "liftFnAtom_state_sret_void_sound",
            "abiCallOk_of_stateVoid_spec_conseq",
            "stateVoidAbiSpec",
        ),
        (true, _, false, 0, false) => (
            "liftFnAtom_extractState_void_sound",
            "abiCallOk_of_stateVoid_spec_conseq",
            "stateVoidAbiSpec",
        ),
        (true, _, true, 0, false) => (
            "liftFnAtom_state_void_sound",
            "abiCallOk_of_stateVoid_spec_conseq",
            "stateVoidAbiSpec",
        ),
        (true, _, false, 1, _) => (
            "liftFnAtom_extractState_sound",
            "abiCallOk_of_state_spec_conseq",
            "stateAbiSpec",
        ),
        (true, _, true, 1, _) => (
            "liftFnAtom_state_sound",
            "abiCallOk_of_state_spec_conseq",
            "stateAbiSpec",
        ),
        (true, _, false, 2, _) => (
            "liftFnAtom_extractState_pairRel_sound",
            "abiCallOk_of_statePairRel_spec_conseq",
            "statePairRelAbiSpec",
        ),
        _ => (
            "liftFnAtom_state_pairRel_sound",
            "abiCallOk_of_statePairRel_spec_conseq",
            "statePairRelAbiSpec",
        ),
    };

    // Emit extracted AbiCallOk theorem + consequence wrapper.
    writeln!(
        s,
        "/-- End-to-end `AtomSep.AbiCallOk` via `{}` and `{}`. -/",
        lift_thm, conseq_thm
    )
    .unwrap();
    writeln!(
        s,
        "theorem {}_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)",
        fn_name
    )
    .unwrap();
    writeln!(
        s,
        "    (ctx : SepProp) [SepPersistent ctx] (target : AbiSpec)"
    )
    .unwrap();
    writeln!(
        s,
        "    (preP : MachineRegs → Prop)"
    )
    .unwrap();
    if shape.is_state {
        writeln!(s, "    (roOf : MachineRegs → List SepRegion)").unwrap();
        writeln!(s, "    (rwIn rwOut : MachineRegs → List RWRegion)").unwrap();
    } else if !shape.is_pure_reg {
        writeln!(s, "    (regsOf : MachineRegs → List SepRegion)").unwrap();
    }
    match shape.ret_count {
        1 => writeln!(s, "    (retFn : MachineRegs → BitVec 64)").unwrap(),
        2 => writeln!(s, "    (retRel : MachineRegs → BitVec 64 → BitVec 64 → Prop)").unwrap(),
        _ => {}
    }
    if shape.is_cyclic {
        writeln!(s, "    (fuelOf : MachineRegs → Nat)").unwrap();
    }
    writeln!(
        s,
        "    (hctx : ctx ⊢ CodeAtomLoaded {} pl)",
        cfg.atom_expr
    )
    .unwrap();
    writeln!(
        s,
        "    (hneed : {} ≤ target.stackNeed)",
        stack_need
    )
    .unwrap();
    if shape.is_state {
        writeln!(
            s,
            "    (hpre : ∀ rb, target.pre rb ⊢ ⌜preP rb⌝ ∗ rwRegionsOwn (rwIn rb) ∗ regionsOwn (roOf rb))"
        )
        .unwrap();
        match shape.ret_count {
            0 => writeln!(
                s,
                "    (hpost : ∀ rb rb', rwRegionsOwn (rwOut rb) ∗ regionsOwn (roOf rb) ⊢ target.post rb rb')"
            )
            .unwrap(),
            1 => writeln!(
                s,
                "    (hpost : ∀ rb rb', ⌜rb'.x0 = retFn rb⌝ ∗ rwRegionsOwn (rwOut rb) ∗ regionsOwn (roOf rb) ⊢ target.post rb rb')"
            )
            .unwrap(),
            _ => writeln!(
                s,
                "    (hpost : ∀ rb rb', ⌜retRel rb rb'.x0 rb'.x1⌝ ∗ rwRegionsOwn (rwOut rb) ∗ regionsOwn (roOf rb) ⊢ target.post rb rb')"
            )
            .unwrap(),
        }
    } else if shape.is_pure_reg {
        writeln!(s, "    (hpre : ∀ rb, target.pre rb ⊢ ⌜preP rb⌝)").unwrap();
        writeln!(
            s,
            "    (hpost : ∀ rb rb', ⌜rb'.x0 = retFn rb⌝ ⊢ target.post rb rb')"
        )
        .unwrap();
    } else {
        writeln!(
            s,
            "    (hpre : ∀ rb, target.pre rb ⊢ ⌜preP rb⌝ ∗ regionsOwn (regsOf rb))"
        )
        .unwrap();
        if shape.ret_count == 1 {
            writeln!(
                s,
                "    (hpost : ∀ rb rb', ⌜rb'.x0 = retFn rb⌝ ∗ regionsOwn (regsOf rb) ⊢ target.post rb rb')"
            )
            .unwrap();
        } else {
            writeln!(
                s,
                "    (hpost : ∀ rb rb', ⌜retRel rb rb'.x0 rb'.x1⌝ ∗ regionsOwn (regsOf rb) ⊢ target.post rb rb')"
            )
            .unwrap();
        }
    }
    let only_pred = if shape.is_sret {
        format!("OnlyArgsRetsSret {} {}", shape.arg_count, shape.ret_count)
    } else {
        format!("OnlyArgsRets {} {}", shape.arg_count, shape.ret_count)
    };
    let spec_app = match (shape.is_state, shape.is_pure_reg, shape.ret_count) {
        (false, true, 1) => format!("({} {} preP retFn)", spec_ctor, stack_need),
        (false, false, 1) => format!("({} {} preP regsOf retFn)", spec_ctor, stack_need),
        (false, _, 2) => format!("({} {} preP regsOf retRel)", spec_ctor, stack_need),
        (true, _, 0) => format!("({} {} preP roOf rwIn rwOut)", spec_ctor, stack_need),
        (true, _, 1) => format!("({} {} preP roOf rwIn retFn rwOut)", spec_ctor, stack_need),
        _ => format!("({} {} preP roOf rwIn retRel rwOut)", spec_ctor, stack_need),
    };
    writeln!(s, "    (honly : {} {}) :", only_pred, spec_app).unwrap();
    writeln!(
        s,
        "    AbiCallOk onExit (pl.atomAddr {}.id) ctx target := by",
        cfg.atom_expr
    )
    .unwrap();
    writeln!(s, "  refine {} hneed hpre hpost ?_", conseq_thm).unwrap();
    writeln!(s, "  refine {}", lift_thm).unwrap();
    writeln!(
        s,
        "    {} {}MachCFG {}Hints {}IR",
        cfg.atom_expr, fn_name, fn_name, fn_name
    )
    .unwrap();
    if !shape.is_cyclic {
        if shape.is_state {
            writeln!(s, "    {}StateProg {}", fn_name, shape.arg_count).unwrap();
        } else {
            writeln!(
                s,
                "    {{ fn := {}IR, maxFuel := {} }} {}",
                fn_name,
                ir.blocks.len(),
                shape.arg_count
            )
            .unwrap();
        }
    } else {
        writeln!(s, "    {}", shape.arg_count).unwrap();
    }

    match (shape.is_state, shape.is_pure_reg, shape.ret_count) {
        (false, true, 1) => {
            if shape.is_cyclic {
                writeln!(s, "    preP retFn fuelOf").unwrap();
            } else {
                writeln!(s, "    preP retFn").unwrap();
            }
        }
        (false, false, 1) => {
            if shape.is_cyclic {
                writeln!(s, "    preP regsOf retFn fuelOf").unwrap();
            } else {
                writeln!(s, "    preP regsOf retFn").unwrap();
            }
        }
        (false, _, 2) => {
            if shape.is_cyclic {
                writeln!(s, "    preP regsOf retRel fuelOf").unwrap();
            } else {
                writeln!(s, "    preP regsOf retRel").unwrap();
            }
        }
        (true, _, 0) => {
            if shape.is_cyclic {
                writeln!(s, "    preP roOf rwIn rwOut fuelOf").unwrap();
            } else {
                writeln!(s, "    preP roOf rwIn rwOut").unwrap();
            }
        }
        (true, _, 1) => {
            if shape.is_cyclic {
                writeln!(s, "    preP roOf rwIn retFn rwOut fuelOf").unwrap();
            } else {
                writeln!(s, "    preP roOf rwIn retFn rwOut").unwrap();
            }
        }
        _ => {
            if shape.is_cyclic {
                writeln!(s, "    preP roOf rwIn retRel rwOut fuelOf").unwrap();
            } else {
                writeln!(s, "    preP roOf rwIn retRel rwOut").unwrap();
            }
        }
    }

    writeln!(
        s,
        "    hctx {}_decompiled {}_all64 rfl rfl rfl",
        fn_name, fn_name
    )
    .unwrap();
    if !shape.is_cyclic {
        if shape.is_state {
            writeln!(s, "    {}_extractState honly ?_", fn_name).unwrap();
        } else {
            writeln!(s, "    {}_extractPure honly ?_", fn_name).unwrap();
        }
    } else {
        writeln!(s, "    honly ?_").unwrap();
    }

    // Discharge `heval` from `<fn>_spec_lemma` (+ `<fn>High_eq_pure` if `--emit-high`).
    writeln!(s, "  intro rb _hpre").unwrap();
    let spec_call = if rb_eval_args.is_empty() {
        format!("{}_spec_lemma", fn_name)
    } else {
        format!("{}_spec_lemma {}", fn_name, rb_eval_args.join(" "))
    };
    let eq_thm = if shape.is_cyclic {
        format!("{}PureFuel_eq_some", fn_name)
    } else if shape.is_state || !shape.is_pure_reg {
        format!("{}Pure_eq_some", fn_name)
    } else {
        format!("{}Pure_eq", fn_name)
    };
    let eq_some_wildcards = {
        let mut n_eq_args = 2 + ir.params.len(); // symAddr, ro/mem, a0..a{k-1}
        if shape.is_cyclic {
            n_eq_args += 1; // fuel
        }
        if shape.is_state {
            n_eq_args += 1; // rw
        }
        vec!["_"; n_eq_args].join(" ")
    };
    match shape.ret_count {
        0 => {
            writeln!(s, "  have hspec := {} (rwOut rb)", spec_call).unwrap();
            if cfg.high_emitted {
                writeln!(s, "  rw [{}High_eq_pure] at hspec", fn_name).unwrap();
            }
            writeln!(s, "  exact {} {} hspec", eq_thm, eq_some_wildcards).unwrap();
        }
        1 => {
            if shape.is_state {
                writeln!(s, "  have hspec := {} (retFn rb) (rwOut rb)", spec_call).unwrap();
            } else {
                writeln!(s, "  have hspec := {} (retFn rb)", spec_call).unwrap();
            }
            if cfg.high_emitted {
                writeln!(s, "  rw [{}High_eq_pure] at hspec", fn_name).unwrap();
            }
            if shape.is_pure_reg && !shape.is_cyclic {
                writeln!(
                    s,
                    "  have heq := {} (symAddrOfSigs pl {}MachCFG.symSigs) [] {}",
                    eq_thm,
                    fn_name,
                    (0..ir.params.len())
                        .map(|i| reg_access_for_param(i, shape.is_sret))
                        .collect::<Vec<_>>()
                        .join(" ")
                )
                .unwrap();
                writeln!(s, "  rw [hspec] at heq; exact heq").unwrap();
            } else {
                writeln!(s, "  exact {} {} hspec", eq_thm, eq_some_wildcards).unwrap();
            }
        }
        _ => {
            writeln!(s, "  -- Connect `retRel` witness `(r0, r1)` via `{}` and `{}`.", spec_call, eq_thm)
                .unwrap();
            writeln!(s, "  sorry").unwrap();
        }
    }

    writeln!(s, "\nend {}", cfg.namespace).unwrap();
    s
}

fn emit_lowir_skeleton(
    cfg: &SkeletonConfig<'_>,
    lenses_emitted: bool,
    mach: &FnMachCfg,
    fn_hints: &FnHints,
    ir: &IrFn,
    interproc: Option<&InterprocSkeletonHints>,
    loop_invs: &[SkeletonLoopInvHint],
) -> String {
    let mut s = String::new();
    emit_license_header(&mut s);

    let fn_name = cfg.fn_name;
    let is_sret = detect_sret(mach, fn_hints);
    let arg_count = if is_sret {
        ir.params.len().saturating_sub(1)
    } else {
        ir.params.len()
    };
    let ret_count = ir.ret_tys.len();
    let frame_size = fn_hints.layout.frame_size;
    let param_names = cfg.hints.resolve_param_names(ir.params.len());
    let prepared_loop_invs = prepare_loop_inv_hints(loop_invs, ir, &param_names, lenses_emitted);
    let struct_wirings =
        collect_struct_param_wirings(cfg.hints, &param_names, is_sret, lenses_emitted);
    let codec_count = struct_wirings.iter().filter(|w| w.has_codec).count();
    let ip_flags = analyze_interproc(interproc, cfg.hints);
    let callee_stubs = build_callee_stubs(Some(mach), interproc);
    let need_lens_import = codec_count > 0
        || ip_flags.shared_lenses_import.is_some()
        || ip_flags.has_struct_access
        || prepared_loop_invs.iter().any(|p| p.uses_lens);
    let decomp_is_public =
        (codec_count > 0 && ip_flags.shared_lenses_import.is_none()) || ip_flags.has_callees;
    let needs_abi_7_8 = !is_sret && (arg_count == 7 || arg_count == 8);

    writeln!(s, "\nmodule\n").unwrap();
    let mut seen_imports: BTreeSet<String> = BTreeSet::new();
    push_unique_import(&mut s, &mut seen_imports, true, "ProofLib.VDec.Lift.FnSound");
    if ip_flags.has_callees {
        push_unique_import(&mut s, &mut seen_imports, true, "ProofLib.VDec.Lift.AbiBridge");
    }
    if need_lens_import {
        push_unique_import(&mut s, &mut seen_imports, true, "ProofLib.VDec.High.Lens");
    } else if ip_flags.has_ptr_access {
        push_unique_import(
            &mut s,
            &mut seen_imports,
            true,
            "ProofLib.VDec.Extract.StateSound",
        );
    }
    push_unique_import(&mut s, &mut seen_imports, true, cfg.atom_import);
    if let Some(sl_imp) = ip_flags.shared_lenses_import {
        push_unique_import(&mut s, &mut seen_imports, true, sl_imp);
    }
    for imp in cfg.extra_imports {
        push_unique_import(&mut s, &mut seen_imports, true, imp);
    }
    push_unique_import(&mut s, &mut seen_imports, decomp_is_public, cfg.decomp_import);
    push_unique_import(&mut s, &mut seen_imports, false, "ProofLib.VDec.IR.Tactics");
    push_unique_import(&mut s, &mut seen_imports, false, "ProofLib.VDec.Lift.AbiBridge");
    push_unique_import(&mut s, &mut seen_imports, false, "ProofLib.VDec.Extract.LiftMacro");
    if needs_abi_7_8 {
        push_unique_import(
            &mut s,
            &mut seen_imports,
            false,
            "ProofLib.VDec.Extract.MonadicBridge",
        );
    }
    if codec_count > 1 || ip_flags.needs_rw_sep_perm {
        push_unique_import(&mut s, &mut seen_imports, false, "ProofLib.Sep.Tactics");
    }
    if cfg.use_bv_oracle {
        push_bv_oracle_imports(&mut s, &mut seen_imports);
    }

    let mut opens = vec![
        "Arm64",
        "Arm64.Process",
        "AtomSep",
        "AtomSep.ObjLink",
        "VDec.IR",
        "VDec.Lift",
    ];
    if need_lens_import || ip_flags.has_ptr_access {
        opens.push("VDec.Extract");
    }
    if need_lens_import {
        opens.push("VDec.High");
    }
    if let Some(sl_ns) = ip_flags.shared_lenses_ns {
        if sl_ns != cfg.namespace && !opens.contains(&sl_ns) {
            opens.push(sl_ns);
        }
    }
    for o in cfg.extra_opens {
        let t = o.trim();
        if !t.is_empty() && !opens.contains(&t) {
            opens.push(t);
        }
    }

    let has_call_stubs = callee_stubs.iter().any(|c| c.is_call);
    let callees_doc_name = if has_call_stubs {
        format!("{}_callees", fn_name)
    } else {
        format!("{}Callees", fn_name)
    };
    if cfg.use_bv_oracle {
        writeln!(
            s,
            r#"
/-!
# LowIR Proof Skeleton for `{fn_name}` (`{debug_name}`)

Auto-generated by `tools/arm64-decompile --emit-skeleton --bv-oracle` (LowIR fallback for callees/allocas).
Fill in the callee contracts in `{callees_doc_name}` and the `IRFnOk` proof body in `{fn_name}_ir_ok`."#,
            fn_name = fn_name,
            callees_doc_name = callees_doc_name,
            debug_name = cfg.debug_name,
        )
        .unwrap();
        emit_bv_oracle_workflow_doc(&mut s, &format!("{fn_name}_ir_ok"));
        writeln!(
            s,
            r#"-/

public section

set_option autoImplicit false

namespace {ns}

open {opens}
"#,
            ns = cfg.namespace,
            opens = opens.join(" "),
        )
        .unwrap();
    } else {
        writeln!(
            s,
            r#"
/-!
# LowIR Proof Skeleton for `{fn_name}` (`{debug_name}`)

Auto-generated by `tools/arm64-decompile --emit-skeleton` (LowIR fallback for callees/allocas).
Fill in the callee contracts in `{callees_doc_name}` and the `IRFnOk` proof body in `{fn_name}_ir_ok`.
-/

public section

set_option autoImplicit false

namespace {ns}

open {opens}
"#,
            fn_name = fn_name,
            callees_doc_name = callees_doc_name,
            debug_name = cfg.debug_name,
            ns = cfg.namespace,
            opens = opens.join(" "),
        )
        .unwrap();
    }

    // 1. Optional DWARF/Lens `StructCodec` ownership scaffolding & pre-populated `CalleeEnv`.
    emit_struct_codec_scaffolding(&mut s, fn_name, &struct_wirings);
    emit_interproc_region_scaffolding(&mut s, fn_name, &param_names, is_sret, cfg.hints, interproc);
    let (callees_expr, callee_spec_binders, callee_spec_args) = if has_call_stubs {
        emit_interproc_callee_stubs(&mut s, cfg, &callee_stubs);
        let binders = callee_stubs
            .iter()
            .filter(|c| c.is_call)
            .map(|c| format!(" (spec_{} : AbiSpec)", c.ident))
            .collect::<String>();
        let args = callee_stubs
            .iter()
            .filter(|c| c.is_call)
            .map(|c| format!(" spec_{}", c.ident))
            .collect::<String>();
        (format!("{}_callees pl{}", fn_name, args), binders, args)
    } else {
        writeln!(
            s,
            "/-- Callee environment matching `{}MachCFG.symSigs` ({} entries). -/",
            fn_name,
            mach.sym_sigs.len()
        )
        .unwrap();
        if mach.sym_sigs.is_empty() {
            writeln!(
                s,
                "@[expose] def {}Callees (pl : LinkPlacement) : CalleeEnv :=\n  calleeEnvOfList pl {}MachCFG.symSigs []\n",
                fn_name, fn_name
            )
            .unwrap();
        } else {
            writeln!(
                s,
                "@[expose] def {}Callees (pl : LinkPlacement) : CalleeEnv :=\n  calleeEnvOfList pl {}MachCFG.symSigs [",
                fn_name, fn_name
            )
            .unwrap();
            for (idx, sig) in mach.sym_sigs.iter().enumerate() {
                let comma = if idx + 1 < mach.sym_sigs.len() { "," } else { "" };
                let is_sret_callee = sig.uses_sret || mach.sret_syms.contains(&sig.sym_id);
                if is_sret_callee {
                    let entry_thm = match sig.target {
                        TargetRef::Atom { .. } => "calleeEntryOk_abi_sret_atom",
                        TargetRef::Sym { .. } => "calleeEntryOk_abi_sret",
                    };
                    writeln!(
                        s,
                        "    -- SymId {}: {} (sret + {} args -> {} rets; use `abiCallSpecSret` / `{}`)",
                        sig.sym_id, sig.target, sig.arg_count, sig.ret_count, entry_thm
                    )
                    .unwrap();
                } else {
                    writeln!(
                        s,
                        "    -- SymId {}: {} ({} args -> {} rets)",
                        sig.sym_id, sig.target, sig.arg_count, sig.ret_count
                    )
                    .unwrap();
                }
                writeln!(
                    s,
                    "    (fun _s => False){}",
                    comma
                )
                .unwrap();
            }
            writeln!(s, "  ]\n").unwrap();
        }
        (format!("{}Callees pl", fn_name), String::new(), String::new())
    };

    // Optional synthesized loop-invariant summary & helper declarations.
    emit_loop_inv_section(&mut s, fn_name, &prepared_loop_invs);

    // 2. `IRFnOk` theorem with explicit `sorry` hole.
    let call_spec_ctor = if is_sret {
        "abiCallSpecSret"
    } else {
        "abiCallSpec"
    };
    writeln!(
        s,
        "/-- LowIR verification obligation for `{}` (allocas: {:?}, params: {}). -/",
        fn_name,
        ir.allocas,
        param_names.join(", ")
    )
    .unwrap();
    writeln!(
        s,
        "theorem {}_ir_ok (pl : LinkPlacement){} (spec : Nat → AbiSpec) :",
        fn_name, callee_spec_binders
    )
    .unwrap();
    writeln!(
        s,
        "    IRFnOk {}IR ({}) ({} {} {} (spec 0)) := by",
        fn_name, callees_expr, call_spec_ctor, arg_count, ret_count
    )
    .unwrap();
    if !is_sret && arg_count <= 6 {
        writeln!(s, "  apply irFnOk_abi{}", arg_count).unwrap();
        if param_names.is_empty() {
            writeln!(s, "  intro ab").unwrap();
        } else {
            writeln!(s, "  intro ab {}", param_names.join(" ")).unwrap();
        }
    } else if !is_sret && (arg_count == 7 || arg_count == 8) {
        writeln!(s, "  apply VDec.Extract.irFnOk_abi{}", arg_count).unwrap();
        writeln!(s, "  intro ab {}", param_names.join(" ")).unwrap();
    } else {
        writeln!(s, "  intro ab args").unwrap();
    }
    if ir.allocas.is_empty() {
        writeln!(s, "  apply irReaches_noAllocas rfl").unwrap();
    }
    writeln!(s, "  ir_enter").unwrap();
    writeln!(s, "  ir_steps").unwrap();
    let has_ir_calls = ir.blocks.iter().any(|b| {
        b.ops
            .iter()
            .any(|op| matches!(op, Op::Call { .. } | Op::CallIndirect { .. }))
            || matches!(
                b.term,
                Term::TailCall { .. } | Term::CallNoRet { .. } | Term::TailCallIndirect { .. }
            )
    });
    writeln!(
        s,
        "  -- Open struct/region invariants inline with `ir_open_inv <inv_open> as [x, y, hxy]`."
    )
    .unwrap();
    if has_ir_calls {
        writeln!(
            s,
            "  -- Step direct/indirect/tail calls inline with `ir_call <calleeSpec> with r0`."
        )
        .unwrap();
    }
    let mut lowir_emitted_lets: BTreeSet<String> = BTreeSet::new();
    let lowir_in_scope_params: &[String] = if !is_sret && arg_count <= 8 {
        &param_names
    } else {
        &[]
    };
    for p in &prepared_loop_invs {
        writeln!(
            s,
            "  -- Loop `blk{}` synthesized hints: `{fn_name}LoopInv_blk{}`, `{fn_name}LoopMeas_blk{}`",
            p.hint.header_block, p.hint.header_block, p.hint.header_block
        )
        .unwrap();
        if cfg.use_bv_oracle {
            let h = p.hint.header_block;
            let mut prefix_args: Vec<String> = Vec::new();
            if p.uses_ro {
                prefix_args.push("[]".to_string());
            }
            if p.uses_rw_0 || p.uses_init_rw {
                let local_nm = format!("rw0_blk{}", h);
                if lowir_emitted_lets.insert(local_nm.clone()) {
                    writeln!(
                        s,
                        "  let {} : List RWRegion := sorry -- initial `rw` regions at `blk{}`",
                        local_nm, h
                    )
                    .unwrap();
                }
                if p.uses_rw_0 {
                    prefix_args.push(local_nm.clone());
                }
                if p.uses_init_rw {
                    prefix_args.push(local_nm);
                }
            }
            let inv_init_args: Vec<String> = p
                .inv_init_vars
                .iter()
                .map(|(v, ty)| {
                    resolve_init_arg_expr(
                        &mut s,
                        v,
                        *ty,
                        h,
                        lowir_in_scope_params,
                        None,
                        &mut lowir_emitted_lets,
                    )
                })
                .collect();
            let meas_init_args: Vec<String> = p
                .meas_init_vars
                .iter()
                .map(|(v, ty)| {
                    resolve_init_arg_expr(
                        &mut s,
                        v,
                        *ty,
                        h,
                        lowir_in_scope_params,
                        None,
                        &mut lowir_emitted_lets,
                    )
                })
                .collect();
            let (_state_ty, state_ty_paren, pat, state_args, _) =
                loop_state_tuple_parts(&p.state_vars, &p.state_var_tys, false, false);
            let mut suffix_args: Vec<String> = Vec::new();
            if p.uses_rw {
                let local_nm = format!("rw_cur_blk{}", h);
                if lowir_emitted_lets.insert(local_nm.clone()) {
                    writeln!(
                        s,
                        "  let {} : List RWRegion := sorry -- current `rw` regions at `blk{}`",
                        local_nm, h
                    )
                    .unwrap();
                }
                suffix_args.push(local_nm);
            }
            let inv_app = format_helper_app(
                &format!("{}LoopInv_blk{}", fn_name, h),
                &prefix_args,
                &inv_init_args,
                &state_args,
                &suffix_args,
            );
            let meas_app = format_helper_app(
                &format!("{}LoopMeas_blk{}", fn_name, h),
                &[],
                &meas_init_args,
                &state_args,
                &[],
            );
            writeln!(
                s,
                "  let inv_blk{} : {} → Prop :=\n    fun {} => {}",
                h, state_ty_paren, pat, inv_app
            )
            .unwrap();
            writeln!(
                s,
                "  let meas_blk{} : {} → Nat :=\n    fun {} => {}",
                h, state_ty_paren, pat, meas_app
            )
            .unwrap();
            emit_bv_oracle_loop_inv_guide(&mut s, h);
        }
    }
    if cfg.use_bv_oracle {
        writeln!(
            s,
            "  -- Place `bv_oracle` on pure bitvector/arithmetic side conditions, then discharge via:"
        )
        .unwrap();
        writeln!(s, "  {}", BV_ORACLE_DISCHARGE_COMMENT).unwrap();
    }
    writeln!(s, "  sorry\n").unwrap();

    // 3. End-to-end `AtomSep.AbiCallOk` via declarative `vdec_lift ir`.
    let only_pred = if is_sret {
        format!("OnlyArgsRetsSret {} {}", arg_count, ret_count)
    } else {
        format!("OnlyArgsRets {} {}", arg_count, ret_count)
    };
    let mut lift_ir_opts: Vec<String> = Vec::new();
    if is_sret {
        lift_ir_opts.push("sret".to_string());
    }
    if !ir.allocas.is_empty() {
        lift_ir_opts.push("alloca".to_string());
    }
    lift_ir_opts.push("mcs := mcs".to_string());
    lift_ir_opts.push(format!("callees := {}", callees_expr));
    lift_ir_opts.push("hcallees := hcallees".to_string());
    lift_ir_opts.push(format!("decompiled := {}_decompiled", fn_name));
    lift_ir_opts.push(format!("all64 := {}_all64", fn_name));
    lift_ir_opts.push("hctx := hctx".to_string());
    writeln!(
        s,
        "/-- End-to-end `AtomSep.AbiCallOk` lifted via `vdec_lift ir` (pass `{}_noVen pl hven` to `{}_hcallees`). -/",
        fn_name, fn_name
    )
    .unwrap();
    writeln!(
        s,
        "theorem {}_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)",
        fn_name
    )
    .unwrap();
    writeln!(
        s,
        "    (ctx : SepProp) [SepPersistent ctx]{} (spec : Nat → AbiSpec) (mcs : Nat)",
        callee_spec_binders
    )
    .unwrap();
    writeln!(
        s,
        "    (hctx : ctx ⊢ CodeAtomLoaded {} pl)",
        cfg.atom_expr
    )
    .unwrap();
    writeln!(
        s,
        "    (hstack : (spec ({} + mcs)).stackNeed = {} + mcs)",
        frame_size, frame_size
    )
    .unwrap();
    writeln!(
        s,
        "    (honly : {} (spec ({} + mcs)))",
        only_pred, frame_size
    )
    .unwrap();
    writeln!(
        s,
        "    (hcallees : CalleeAbiEnv onExit {} pl ctx mcs {}MachCFG.symSigs ({})) :",
        cfg.atom_expr, fn_name, callees_expr
    )
    .unwrap();
    writeln!(
        s,
        "    AbiCallOk onExit (pl.atomAddr {}.id) ctx (spec ({} + mcs)) := by",
        cfg.atom_expr, frame_size
    )
    .unwrap();
    writeln!(
        s,
        "  vdec_lift ir {} {}MachCFG {}Hints {}IR ({}, {})",
        cfg.atom_expr, fn_name, fn_name, fn_name, arg_count, ret_count
    )
    .unwrap();
    writeln!(s, "    ({})", lift_ir_opts.join(", ")).unwrap();
    writeln!(
        s,
        "  -- Or delegate directly via `{}_ir_ok pl{} spec` when keeping `IRFnOk` separate.",
        fn_name, callee_spec_args
    )
    .unwrap();
    writeln!(s, "  ir_enter").unwrap();
    writeln!(s, "  ir_steps").unwrap();
    writeln!(s, "  sorry").unwrap();

    writeln!(s, "\nend {}", cfg.namespace).unwrap();
    s
}

#[allow(clippy::too_many_arguments)]
fn emit_monadic_skeleton(
    cfg: &SkeletonConfig<'_>,
    lenses_emitted: bool,
    mach: &FnMachCfg,
    fn_hints: &FnHints,
    ir: &IrFn,
    plan: &MonadicPlan,
    interproc: Option<&InterprocSkeletonHints>,
    loop_invs: &[SkeletonLoopInvHint],
) -> String {
    let mut s = String::new();
    emit_license_header(&mut s);

    let fn_name = cfg.fn_name;
    let is_sret = detect_sret(mach, fn_hints);
    let arg_count = if is_sret {
        ir.params.len().saturating_sub(1)
    } else {
        ir.params.len()
    };
    let ret_count = ir.ret_tys.len();
    let frame_size = fn_hints.layout.frame_size;
    let stack_need = fn_hints.layout.frame_size + fn_hints.layout.max_callee_stack;
    let param_names = cfg.hints.resolve_param_names(ir.params.len());
    let prepared_loop_invs = prepare_loop_inv_hints(loop_invs, ir, &param_names, lenses_emitted);
    let struct_wirings =
        collect_struct_param_wirings(cfg.hints, &param_names, is_sret, lenses_emitted);
    let codec_count = struct_wirings.iter().filter(|w| w.has_codec).count();
    let ip_flags = analyze_interproc(interproc, cfg.hints);
    let callee_stubs = build_callee_stubs(Some(mach), interproc);
    let need_lens_import = codec_count > 0
        || ip_flags.shared_lenses_import.is_some()
        || ip_flags.has_struct_access
        || prepared_loop_invs.iter().any(|p| p.uses_lens);

    let use_mprog_pure =
        plan.is_pure_mprog_eligible() && (!is_sret || ret_count == 0) && !ip_flags.has_callees;
    let decomp_is_public =
        !use_mprog_pure || (codec_count > 0 && ip_flags.shared_lenses_import.is_none());

    writeln!(s, "\nmodule\n").unwrap();
    let mut seen_imports: BTreeSet<String> = BTreeSet::new();
    push_unique_import(&mut s, &mut seen_imports, true, "ProofLib.VDec.Lift.FnSound");
    push_unique_import(
        &mut s,
        &mut seen_imports,
        true,
        "ProofLib.VDec.Extract.MonadicBridge",
    );
    if ip_flags.has_callees {
        push_unique_import(&mut s, &mut seen_imports, true, "ProofLib.VDec.Lift.AbiBridge");
    }
    if need_lens_import {
        push_unique_import(&mut s, &mut seen_imports, true, "ProofLib.VDec.High.Lens");
    } else if ip_flags.has_ptr_access {
        push_unique_import(
            &mut s,
            &mut seen_imports,
            true,
            "ProofLib.VDec.Extract.StateSound",
        );
    }
    push_unique_import(&mut s, &mut seen_imports, true, cfg.atom_import);
    if let Some(sl_imp) = ip_flags.shared_lenses_import {
        push_unique_import(&mut s, &mut seen_imports, true, sl_imp);
    }
    for imp in cfg.extra_imports {
        push_unique_import(&mut s, &mut seen_imports, true, imp);
    }
    push_unique_import(&mut s, &mut seen_imports, decomp_is_public, cfg.decomp_import);
    if !use_mprog_pure {
        push_unique_import(&mut s, &mut seen_imports, false, "ProofLib.VDec.Extract.LiftMacro");
        push_unique_import(&mut s, &mut seen_imports, false, "ProofLib.VDec.Extract.MProgAuto");
    }
    if (!use_mprog_pure && plan.is_cyclic) || !prepared_loop_invs.is_empty() {
        push_unique_import(
            &mut s,
            &mut seen_imports,
            false,
            "ProofLib.VDec.Transfer.Imperative",
        );
    }
    if codec_count > 1 || ip_flags.needs_rw_sep_perm {
        push_unique_import(&mut s, &mut seen_imports, false, "ProofLib.Sep.Tactics");
    }
    if cfg.use_bv_oracle {
        push_bv_oracle_imports(&mut s, &mut seen_imports);
    }

    let mut opens = vec![
        "Arm64",
        "Arm64.Process",
        "AtomSep",
        "AtomSep.ObjLink",
        "VDec.IR",
        "VDec.Lift",
        "VDec.Extract",
    ];
    if need_lens_import {
        opens.push("VDec.High");
    }
    if let Some(sl_ns) = ip_flags.shared_lenses_ns {
        if sl_ns != cfg.namespace && !opens.contains(&sl_ns) {
            opens.push(sl_ns);
        }
    }
    for o in cfg.extra_opens {
        let t = o.trim();
        if !t.is_empty() && !opens.contains(&t) {
            opens.push(t);
        }
    }

    let mode_desc = if use_mprog_pure {
        "call-free `evalMProgPure` bridge (zero separation logic)"
    } else {
        "effect-polymorphic `MProgOk` bridge"
    };
    if cfg.use_bv_oracle {
        let target_thm = if use_mprog_pure {
            format!("{fn_name}_spec_lemma")
        } else {
            format!("{fn_name}_mprog_ok")
        };
        writeln!(
            s,
            r#"
/-!
# Monadic Proof Skeleton for `{fn_name}` (`{debug_name}`)

Auto-generated by `tools/arm64-decompile --emit-monadic --emit-skeleton --bv-oracle` ({mode_desc})."#,
            fn_name = fn_name,
            debug_name = cfg.debug_name,
            mode_desc = mode_desc,
        )
        .unwrap();
        emit_bv_oracle_workflow_doc(&mut s, &target_thm);
        writeln!(s, "-/").unwrap();
    } else {
        writeln!(
            s,
            r#"
/-!
# Monadic Proof Skeleton for `{fn_name}` (`{debug_name}`)

Auto-generated by `tools/arm64-decompile --emit-monadic --emit-skeleton` ({mode_desc}).
-/"#,
            fn_name = fn_name,
            debug_name = cfg.debug_name,
            mode_desc = mode_desc,
        )
        .unwrap();
    }
    writeln!(s, "\npublic section\n").unwrap();
    writeln!(s, "set_option autoImplicit false\n").unwrap();
    writeln!(s, "namespace {}\n", cfg.namespace).unwrap();
    writeln!(s, "open {}\n", opens.join(" ")).unwrap();

    if !param_names.is_empty() {
        writeln!(s, "-- Parameter register mapping:").unwrap();
        for (i, nm) in param_names.iter().enumerate() {
            let struct_note = struct_wirings
                .iter()
                .find(|w| w.param_idx == i)
                .map(|w| {
                    if w.has_codec {
                        format!("  [struct `*{}`, codec `{}.codec`]", w.struct_name, w.struct_name)
                    } else {
                        format!("  [struct `*{}`]", w.struct_name)
                    }
                })
                .unwrap_or_default();
            writeln!(
                s,
                "--   `{}` : BitVec 64  (from `{}`){}",
                nm,
                reg_access_for_param(i, is_sret),
                struct_note
            )
            .unwrap();
        }
        writeln!(s).unwrap();
    }
    emit_struct_codec_scaffolding(&mut s, fn_name, &struct_wirings);
    emit_interproc_region_scaffolding(&mut s, fn_name, &param_names, is_sret, cfg.hints, interproc);

    // Build `<fn>Monadic` / `<fn>MonadicFuel` invocation and `evalMonadicFuel` rewrite step.
    let eval_fn_stem = if plan.is_cyclic {
        format!("{}MonadicFuel", fn_name)
    } else {
        format!("{}Monadic", fn_name)
    };
    let reg_args: Vec<String> = (0..ir.params.len())
        .map(|i| reg_access_for_param(i, is_sret))
        .collect();
    let read_args_fn = if is_sret {
        "readCallArgValsSret"
    } else {
        "readCallArgVals"
    };

    let fmt_mon_app = |sym_expr: &str, ab_expr: &str, fuel_expr: &str, args: &[String]| -> String {
        let mut parts = vec![eval_fn_stem.clone()];
        if plan.pass_sym {
            parts.push(sym_expr.to_string());
        }
        if plan.pass_alloca {
            parts.push(ab_expr.to_string());
        }
        if plan.is_cyclic {
            parts.push(fuel_expr.to_string());
        }
        parts.extend(args.iter().cloned());
        parts.join(" ")
    };

    let fmt_mon_eq_rw = |sym_expr: &str, ab_expr: &str, fuel_expr: &str| -> String {
        let mut parts = Vec::new();
        if plan.is_cyclic {
            parts.push(format!("{}MonadicFuel_eq", fn_name));
            parts.push(sym_expr.to_string());
            parts.push(ab_expr.to_string());
            parts.push(fuel_expr.to_string());
        } else if plan.needs_fuel {
            parts.push(format!("{}Monadic_eq", fn_name));
            parts.push(sym_expr.to_string());
            parts.push(ab_expr.to_string());
        } else {
            parts.push(format!("{}Monadic_eq", fn_name));
            parts.push(sym_expr.to_string());
            parts.push(ab_expr.to_string());
            parts.push("0".to_string());
        }
        parts.extend(reg_args.iter().cloned());
        parts.join(" ")
    };

    if use_mprog_pure {
        // Call-free escaped-alloca (or pure) bridge via `liftFnAtom_mprogPure_*_sound`.
        let mut lemma_binders = Vec::new();
        let mut lemma_rb_args = Vec::new();
        if plan.pass_sym {
            lemma_binders.push("(symAddr : SymId → BitVec 64)".to_string());
            lemma_rb_args.push(format!("(symAddrOfSigs pl {}MachCFG.symSigs)", fn_name));
        }
        lemma_binders.push("(ab : AllocaId → BitVec 64)".to_string());
        lemma_rb_args.push("ab".to_string());
        lemma_binders.push("(ro : List ReadRegion)".to_string());
        lemma_rb_args.push("(sepRegionsToMem (roOf rb))".to_string());
        if plan.is_cyclic {
            lemma_binders.push("(fuel : Nat)".to_string());
            lemma_rb_args.push("(fuelOf rb)".to_string());
        }
        for (i, nm) in param_names.iter().enumerate() {
            lemma_binders.push(format!("({} : BitVec 64)", nm));
            lemma_rb_args.push(reg_access_for_param(i, is_sret));
        }
        lemma_binders.push("(rw : List RWRegion)".to_string());
        lemma_rb_args.push("(rwIn rb)".to_string());

        let mon_call = fmt_mon_app("symAddr", "ab", "fuel", &param_names);
        emit_loop_inv_section(&mut s, fn_name, &prepared_loop_invs);
        writeln!(
            s,
            "/-- Core pure `evalMProgPure` correctness obligation for `{}` (allocas: {:?}). -/",
            fn_name, ir.allocas
        )
        .unwrap();
        let cyclic_hint = if plan.is_cyclic {
            "  -- Cyclic monadic loop: rewrite `whileStepM` via `VDec.Transfer.evalMProgPure_whileStepM`\n  -- (or use `VDec.Transfer.whileStepM_ok` when proving directly over `MProgOk`).\n"
        } else {
            ""
        };
        match ret_count {
            0 => {
                writeln!(
                    s,
                    "private theorem {}_spec_lemma {} (rwOut : List RWRegion) :",
                    fn_name,
                    lemma_binders.join(" ")
                )
                .unwrap();
                writeln!(
                    s,
                    "    ∃ rwAllOut : List RWRegion,\n      evalMProgPure ro ({}) (allocasToRWRegions ab {}IR.allocas 0 ++ rw) = some ([], rwAllOut) ∧\n      rwAllOut.drop {}IR.allocas.length = rwOut := by",
                    mon_call, fn_name, fn_name
                )
                .unwrap();
                write!(s, "{}", cyclic_hint).unwrap();
                emit_extract_loop_inv_templates(
                    &mut s,
                    fn_name,
                    ir,
                    &param_names,
                    false,
                    Some("ro"),
                    Some("rw"),
                    true,
                    &prepared_loop_invs,
                    cfg.use_bv_oracle,
                );
                emit_bv_leaf_placeholder(&mut s, "  ", cfg.use_bv_oracle);
                writeln!(s).unwrap();
            }
            1 => {
                writeln!(
                    s,
                    "private theorem {}_spec_lemma {} (retVal : BitVec 64) (rwOut : List RWRegion) :",
                    fn_name,
                    lemma_binders.join(" ")
                )
                .unwrap();
                writeln!(
                    s,
                    "    ∃ rwAllOut : List RWRegion,\n      evalMProgPure ro ({}) (allocasToRWRegions ab {}IR.allocas 0 ++ rw) = some ([.i64 retVal], rwAllOut) ∧\n      rwAllOut.drop {}IR.allocas.length = rwOut := by",
                    mon_call, fn_name, fn_name
                )
                .unwrap();
                write!(s, "{}", cyclic_hint).unwrap();
                emit_extract_loop_inv_templates(
                    &mut s,
                    fn_name,
                    ir,
                    &param_names,
                    false,
                    Some("ro"),
                    Some("rw"),
                    true,
                    &prepared_loop_invs,
                    cfg.use_bv_oracle,
                );
                emit_bv_leaf_placeholder(&mut s, "  ", cfg.use_bv_oracle);
                writeln!(s).unwrap();
            }
            _ => {
                writeln!(
                    s,
                    "private theorem {}_spec_lemma {} (retRel : BitVec 64 → BitVec 64 → Prop) (rwOut : List RWRegion) :",
                    fn_name,
                    lemma_binders.join(" ")
                )
                .unwrap();
                writeln!(
                    s,
                    "    ∃ (r0 r1 : BitVec 64) (rwAllOut : List RWRegion),\n      evalMProgPure ro ({}) (allocasToRWRegions ab {}IR.allocas 0 ++ rw) = some ([.i64 r0, .i64 r1], rwAllOut) ∧\n      rwAllOut.drop {}IR.allocas.length = rwOut ∧\n      retRel r0 r1 := by",
                    mon_call, fn_name, fn_name
                )
                .unwrap();
                write!(s, "{}", cyclic_hint).unwrap();
                emit_extract_loop_inv_templates(
                    &mut s,
                    fn_name,
                    ir,
                    &param_names,
                    false,
                    Some("ro"),
                    Some("rw"),
                    true,
                    &prepared_loop_invs,
                    cfg.use_bv_oracle,
                );
                emit_bv_leaf_placeholder(&mut s, "  ", cfg.use_bv_oracle);
                writeln!(s).unwrap();
            }
        }

        let (bridge_thm, spec_ty, extra_sig_binders, extra_bridge_args) = match (is_sret, ret_count)
        {
            (true, 0) => (
                "liftFnAtom_mprogPure_sret_void_sound",
                format!(
                    "stateVoidAbiSpec {} preP roOf rwIn rwOut",
                    stack_need
                ),
                "",
                "preP roOf rwIn rwOut",
            ),
            (false, 0) => (
                "liftFnAtom_mprogPure_void_sound",
                format!(
                    "stateVoidAbiSpec {} preP roOf rwIn rwOut",
                    stack_need
                ),
                "",
                "preP roOf rwIn rwOut",
            ),
            (false, 1) => (
                "liftFnAtom_mprogPure_sound",
                format!(
                    "stateAbiSpec {} preP roOf rwIn retFn rwOut",
                    stack_need
                ),
                " (retFn : MachineRegs → BitVec 64)",
                "preP roOf rwIn retFn rwOut",
            ),
            _ => (
                "liftFnAtom_mprogPure_pairRel_sound",
                format!(
                    "statePairRelAbiSpec {} preP roOf rwIn retRel rwOut",
                    stack_need
                ),
                " (retRel : MachineRegs → BitVec 64 → BitVec 64 → Prop)",
                "preP roOf rwIn retRel rwOut",
            ),
        };
        let only_pred = if is_sret {
            format!("OnlyArgsRetsSret {} {}", arg_count, ret_count)
        } else {
            format!("OnlyArgsRets {} {}", arg_count, ret_count)
        };
        let fuel_binder = if plan.is_cyclic {
            " (fuelOf : MachineRegs → Nat)"
        } else {
            ""
        };
        let fuel_arg = if plan.is_cyclic {
            "fuelOf".to_string()
        } else {
            format!("(fun _ => {}MonadicMaxFuel)", fn_name)
        };

        writeln!(
            s,
            "/-- End-to-end `AtomSep.AbiCallOk` via `{}` (zero separation logic). -/",
            bridge_thm
        )
        .unwrap();
        writeln!(
            s,
            "theorem {}_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)",
            fn_name
        )
        .unwrap();
        writeln!(
            s,
            "    (ctx : SepProp) [SepPersistent ctx]"
        )
        .unwrap();
        writeln!(
            s,
            "    (preP : MachineRegs → Prop) (roOf : MachineRegs → List SepRegion)"
        )
        .unwrap();
        writeln!(
            s,
            "    (rwIn : MachineRegs → List RWRegion){} (rwOut : MachineRegs → List RWRegion){}",
            extra_sig_binders, fuel_binder
        )
        .unwrap();
        writeln!(
            s,
            "    (hctx : ctx ⊢ CodeAtomLoaded {} pl)",
            cfg.atom_expr
        )
        .unwrap();
        writeln!(s, "    (honly : {} ({})) :", only_pred, spec_ty).unwrap();
        writeln!(
            s,
            "    AbiCallOk onExit (pl.atomAddr {}.id) ctx ({}) := by",
            cfg.atom_expr, spec_ty
        )
        .unwrap();
        writeln!(s, "  refine {}", bridge_thm).unwrap();
        writeln!(
            s,
            "    {} {}MachCFG {}Hints {}IR {}",
            cfg.atom_expr, fn_name, fn_name, fn_name, arg_count
        )
        .unwrap();
        writeln!(s, "    {} {}", extra_bridge_args, fuel_arg).unwrap();
        writeln!(
            s,
            "    hctx {}_decompiled {}_all64 rfl rfl rfl honly ?_",
            fn_name, fn_name
        )
        .unwrap();
        writeln!(s, "  intro rb ab _hpre").unwrap();
        let sym_expr = format!("(symAddrOfSigs pl {}MachCFG.symSigs)", fn_name);
        let fuel_val_expr = if plan.is_cyclic {
            "(fuelOf rb)".to_string()
        } else {
            format!("{}MonadicMaxFuel", fn_name)
        };
        let mon_rb_call = fmt_mon_app(&sym_expr, "ab", "(fuelOf rb)", &reg_args);
        let rw_expr = fmt_mon_eq_rw(&sym_expr, "ab", "(fuelOf rb)");
        writeln!(
            s,
            "  have heq : evalMonadicFuel {}IR {} ab {} {}IR.entry ({} rb {}) = {} :=",
            fn_name, sym_expr, fuel_val_expr, fn_name, read_args_fn, arg_count, mon_rb_call
        )
        .unwrap();
        writeln!(s, "    {}", rw_expr).unwrap();
        writeln!(s, "  rw [heq]").unwrap();
        let spec_suffix = match ret_count {
            0 => "(rwOut rb)",
            1 => "(retFn rb) (rwOut rb)",
            _ => "(retRel rb) (rwOut rb)",
        };
        writeln!(
            s,
            "  exact {}_spec_lemma {} {}",
            fn_name,
            lemma_rb_args.join(" "),
            spec_suffix
        )
        .unwrap();
    } else {
        // Effect-polymorphic `MProgOk` bridge with pre-populated `CalleeEnv`.
        let has_call_stubs = callee_stubs.iter().any(|c| c.is_call);
        let (callees_expr, _callees_def_name, callee_spec_binders, callee_spec_args) =
            if has_call_stubs {
                emit_interproc_callee_stubs(&mut s, cfg, &callee_stubs);
                let binders = callee_stubs
                    .iter()
                    .filter(|c| c.is_call)
                    .map(|c| format!(" (spec_{} : AbiSpec)", c.ident))
                    .collect::<String>();
                let args = callee_stubs
                    .iter()
                    .filter(|c| c.is_call)
                    .map(|c| format!(" spec_{}", c.ident))
                    .collect::<String>();
                (
                    format!("{}_callees pl{}", fn_name, args),
                    format!("{}_callees", fn_name),
                    binders,
                    args,
                )
            } else {
                writeln!(
                    s,
                    "/-- Callee environment matching `{}MachCFG.symSigs` ({} entries). -/",
                    fn_name,
                    mach.sym_sigs.len()
                )
                .unwrap();
                if mach.sym_sigs.is_empty() {
                    writeln!(
                        s,
                        "@[expose] def {}Callees (pl : LinkPlacement) : CalleeEnv :=\n  calleeEnvOfList pl {}MachCFG.symSigs []\n",
                        fn_name, fn_name
                    )
                    .unwrap();
                } else {
                    writeln!(
                        s,
                        "@[expose] def {}Callees (pl : LinkPlacement) : CalleeEnv :=\n  calleeEnvOfList pl {}MachCFG.symSigs [",
                        fn_name, fn_name
                    )
                    .unwrap();
                    for (idx, sig) in mach.sym_sigs.iter().enumerate() {
                        let comma = if idx + 1 < mach.sym_sigs.len() { "," } else { "" };
                        let is_sret_callee = sig.uses_sret || mach.sret_syms.contains(&sig.sym_id);
                        if is_sret_callee {
                            let entry_thm = match sig.target {
                                TargetRef::Atom { .. } => "calleeEntryOk_abi_sret_atom",
                                TargetRef::Sym { .. } => "calleeEntryOk_abi_sret",
                            };
                            writeln!(
                                s,
                                "    -- SymId {}: {} (sret + {} args -> {} rets; use `abiCallSpecSret` / `{}`)",
                                sig.sym_id, sig.target, sig.arg_count, sig.ret_count, entry_thm
                            )
                            .unwrap();
                        } else {
                            writeln!(
                                s,
                                "    -- SymId {}: {} ({} args -> {} rets)",
                                sig.sym_id, sig.target, sig.arg_count, sig.ret_count
                            )
                            .unwrap();
                        }
                        writeln!(s, "    (fun _s => False){}", comma).unwrap();
                    }
                    writeln!(s, "  ]\n").unwrap();
                }
                (
                    format!("{}Callees pl", fn_name),
                    format!("{}Callees", fn_name),
                    String::new(),
                    String::new(),
                )
            };

        let call_post_fn = if is_sret {
            "abiCallPostSret"
        } else {
            "abiCallPost"
        };
        let fuel_binder = if plan.is_cyclic {
            " (fuelOf : MachineRegs → Nat)"
        } else {
            ""
        };
        let fuel_arg = if plan.is_cyclic {
            "fuelOf".to_string()
        } else {
            format!("(fun _ => {}MonadicMaxFuel)", fn_name)
        };
        let mon_call = fmt_mon_app(
            &format!("({}).symAddr", callees_expr),
            "ab",
            "(fuelOf rb)",
            &reg_args,
        );

        emit_loop_inv_section(&mut s, fn_name, &prepared_loop_invs);
        writeln!(
            s,
            "/-- Monadic `MProgOk` obligation for `{}` (allocas: {:?}, params: {}). -/",
            fn_name,
            ir.allocas,
            param_names.join(", ")
        )
        .unwrap();
        writeln!(
            s,
            "private theorem {}_mprog_ok (pl : LinkPlacement){} (abiSpec : AbiSpec)",
            fn_name, callee_spec_binders
        )
        .unwrap();
        writeln!(
            s,
            "    (roOf : MachineRegs → List SepRegion) (rwIn : MachineRegs → List RWRegion)"
        )
        .unwrap();
        writeln!(
            s,
            "    (frameIn : MachineRegs → SepProp){} (rb : MachineRegs) (ab : AllocaId → BitVec 64) :",
            fuel_binder
        )
        .unwrap();
        writeln!(
            s,
            "    MProgOk ({}) (roOf rb)",
            callees_expr
        )
        .unwrap();
        writeln!(
            s,
            "      (fun rv => {} abiSpec ({} rb {}) {} rv ∗ allocasUninit ab {}IR.allocas 0)",
            call_post_fn, read_args_fn, arg_count, ret_count, fn_name
        )
        .unwrap();
        writeln!(s, "      ({})", mon_call).unwrap();
        writeln!(
            s,
            "      (allocasToRWRegions ab {}IR.allocas 0 ++ rwIn rb)",
            fn_name
        )
        .unwrap();
        writeln!(s, "      (frameIn rb)").unwrap();
        writeln!(
            s,
            "      (fun rv _ => {} abiSpec ({} rb {}) {} rv ∗ allocasUninit ab {}IR.allocas 0) := by",
            call_post_fn, read_args_fn, arg_count, ret_count, fn_name
        )
        .unwrap();
        if plan.is_cyclic {
            writeln!(
                s,
                "  -- Cyclic monadic loop: discharge structured `whileStepM` loops via `VDec.Transfer.whileStepM_ok`"
            )
            .unwrap();
            writeln!(
                s,
                "  -- (or `VDec.Transfer.whileStepM_ok_rw` / `VDec.Transfer.whileStepM_ok_post`), supplying"
            )
            .unwrap();
            writeln!(
                s,
                "  -- loop invariant `Inv : σ → List RWRegion → SepProp`, decreasing measure `meas : σ → Nat`,"
            )
            .unwrap();
            writeln!(
                s,
                "  -- and exit postcondition `Post : ρ → List RWRegion → SepProp` (zero manual fuel induction)."
            )
            .unwrap();
        }
        emit_monadic_mprog_loop_inv_templates(
            &mut s,
            fn_name,
            &param_names,
            is_sret,
            &callees_expr,
            call_post_fn,
            read_args_fn,
            arg_count,
            ret_count,
            &prepared_loop_invs,
            cfg.use_bv_oracle,
        );
        if cfg.use_bv_oracle {
            writeln!(
                s,
                "  -- Place `bv_oracle` on pure bitvector/arithmetic side conditions, then discharge via:"
            )
            .unwrap();
            writeln!(s, "  {}", BV_ORACLE_DISCHARGE_COMMENT).unwrap();
        }
        writeln!(s, "  mprog_steps").unwrap();
        writeln!(
            s,
            "  -- Step direct/indirect/tail calls inline with `mprog_call <calleeSpec> with r0`."
        )
        .unwrap();
        writeln!(s, "  sorry\n").unwrap();

        let only_pred = if is_sret {
            format!("OnlyArgsRetsSret {} {}", arg_count, ret_count)
        } else {
            format!("OnlyArgsRets {} {}", arg_count, ret_count)
        };
        let use_abi_7_8 = !is_sret && (arg_count == 7 || arg_count == 8);
        let eq_thm_name = if plan.is_cyclic {
            format!("{}MonadicFuel_eq", fn_name)
        } else {
            format!("{}Monadic_eq", fn_name)
        };
        let mut lift_mon_opts: Vec<String> = Vec::new();
        if is_sret {
            lift_mon_opts.push("sret".to_string());
        }
        if !ir.allocas.is_empty() {
            lift_mon_opts.push("alloca".to_string());
        }
        if !is_sret && !use_abi_7_8 {
            lift_mon_opts.push("mcs := mcs".to_string());
        }
        lift_mon_opts.push(format!("callees := {}", callees_expr));
        lift_mon_opts.push("hcallees := hcallees".to_string());
        lift_mon_opts.push("ro := roOf".to_string());
        lift_mon_opts.push("rw := rwIn".to_string());
        lift_mon_opts.push("frame := frameIn".to_string());
        lift_mon_opts.push(format!("fuel := {}", fuel_arg));
        lift_mon_opts.push(format!("decompiled := {}_decompiled", fn_name));
        lift_mon_opts.push(format!("all64 := {}_all64", fn_name));
        lift_mon_opts.push("hctx := hctx".to_string());
        lift_mon_opts.push(format!("eq := {}", eq_thm_name));

        writeln!(
            s,
            "/-- End-to-end `AtomSep.AbiCallOk` via declarative `vdec_lift monadic` (pass `{}_noVen pl hven` to `{}_hcallees`). -/",
            fn_name, fn_name
        )
        .unwrap();
        writeln!(
            s,
            "theorem {}_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)",
            fn_name
        )
        .unwrap();
        if is_sret || use_abi_7_8 {
            writeln!(
                s,
                "    (ctx : SepProp) [SepPersistent ctx]{} (abiSpec : AbiSpec)",
                callee_spec_binders
            )
            .unwrap();
        } else {
            writeln!(
                s,
                "    (ctx : SepProp) [SepPersistent ctx]{} (abiSpec : AbiSpec) (mcs : Nat)",
                callee_spec_binders
            )
            .unwrap();
        }
        writeln!(
            s,
            "    (roOf : MachineRegs → List SepRegion) (rwIn : MachineRegs → List RWRegion)"
        )
        .unwrap();
        writeln!(
            s,
            "    (frameIn : MachineRegs → SepProp){}",
            fuel_binder
        )
        .unwrap();
        writeln!(
            s,
            "    (hctx : ctx ⊢ CodeAtomLoaded {} pl)",
            cfg.atom_expr
        )
        .unwrap();
        if is_sret || use_abi_7_8 {
            writeln!(
                s,
                "    (hstack : abiSpec.stackNeed = {})",
                stack_need
            )
            .unwrap();
            writeln!(s, "    (honly : {} abiSpec)", only_pred).unwrap();
            writeln!(
                s,
                "    (hcallees : CalleeAbiEnv onExit {} pl ctx {} {}MachCFG.symSigs ({}))",
                cfg.atom_expr, fn_hints.layout.max_callee_stack, fn_name, callees_expr
            )
            .unwrap();
        } else {
            writeln!(
                s,
                "    (hstack : abiSpec.stackNeed = {} + mcs)",
                frame_size
            )
            .unwrap();
            writeln!(s, "    (honly : {} abiSpec)", only_pred).unwrap();
            writeln!(
                s,
                "    (hcallees : CalleeAbiEnv onExit {} pl ctx mcs {}MachCFG.symSigs ({}))",
                cfg.atom_expr, fn_name, callees_expr
            )
            .unwrap();
        }
        writeln!(
            s,
            "    (hpre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ |==> (rwRegionsOwn (rwIn rb) ∗ regionsOwn (roOf rb) ∗ frameIn rb)) :"
        )
        .unwrap();
        writeln!(
            s,
            "    AbiCallOk onExit (pl.atomAddr {}.id) ctx abiSpec := by",
            cfg.atom_expr
        )
        .unwrap();
        writeln!(
            s,
            "  vdec_lift monadic {} {}MachCFG {}Hints {}IR ({}, {})",
            cfg.atom_expr, fn_name, fn_name, fn_name, arg_count, ret_count
        )
        .unwrap();
        writeln!(s, "    ({})", lift_mon_opts.join(", ")).unwrap();
        writeln!(s, "  · exact hpre").unwrap();
        writeln!(s, "  · intro rb ab").unwrap();
        let fuel_pass = if plan.is_cyclic { " fuelOf" } else { "" };
        writeln!(
            s,
            "    exact {}_mprog_ok pl{} abiSpec roOf rwIn frameIn{} rb ab",
            fn_name, callee_spec_args, fuel_pass
        )
        .unwrap();
    }

    writeln!(s, "\nend {}", cfg.namespace).unwrap();
    s
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::atoms::TargetRef;
    use crate::dwarf_hints::DwarfHints;
    use crate::fn_lift::{CallSig, FnBlockInHint, FnHints, FnMachCfg, FrameLayout};
    use crate::lift::{BasicBlock, Cond, IrFn, Op, ParamTy, PureOp, Term};

    fn dummy_mach_and_hints(
        arg_regs: &[u8],
        ret_regs: &[u8],
        sym_sigs: Vec<CallSig>,
    ) -> (FnMachCfg, FnHints) {
        let sret_syms: Vec<usize> = sym_sigs
            .iter()
            .filter(|cs| cs.uses_sret)
            .map(|cs| cs.sym_id)
            .collect();
        let mach = FnMachCfg {
            entry: 0,
            entry_off: 0,
            blocks: vec![],
            sym_sigs,
            sret_syms,
        };
        let ssa_locs = arg_regs
            .iter()
            .map(|&r| (Loc::Gpr(r), crate::cfg::IrTy::I64))
            .collect();
        let hints = FnHints {
            layout: FrameLayout {
                frame_size: 16,
                max_callee_stack: 0,
                regions: vec![],
                stack_args_bytes: 0,
            },
            block_ins: vec![FnBlockInHint {
                sp_off: 0,
                sym_locs: vec![],
                ssa_locs,
                has_flags: false,
                d_saved: 0xff,
            }],
            ret_regs: ret_regs
                .iter()
                .map(|&r| (crate::decode::Reg::Gpr(r), crate::cfg::IrTy::I64))
                .collect(),
            ret_vregs: Vec::new(),
        };
        (mach, hints)
    }

    #[test]
    fn emits_pure_extract_skeleton_with_dwarf_names_and_high_bridge() {
        let (mach, fn_hints) = dummy_mach_and_hints(&[0, 1], &[0], vec![]);
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![BasicBlock {
                id: 0,
                params: vec![ParamTy::I64, ParamTy::I64],
                ops: vec![Op::Pure(PureOp::Add64, vec![1, 0])],
                term: Term::Ret(vec![0]),
            }],
        };
        let mut dwarf = DwarfHints::default();
        dwarf.param_names = vec!["lhs".into(), "rhs".into()];
        let cfg = SkeletonConfig {
            namespace: "MyPkg.Proofs",
            decomp_import: "MyPkg.Proofs.AddDecomp",
            atom_import: "MyPkg.Generated.Atoms",
            atom_expr: "addAtom",
            fn_name: "add",
            debug_name: ".text.add",
            hints: &dwarf,
            pure_emitted: true,
            monadic_emitted: false,
            high_emitted: true,
            extra_imports: &[],
            extra_opens: &[],
            use_bv_oracle: false,
        };
        let skel = emit_proof_skeleton(&cfg, &mach, &fn_hints, &ir);
        assert!(skel.contains("module\n"));
        assert!(skel.contains("import MyPkg.Proofs.AddDecomp"));
        assert!(skel.contains("import ProofLib.VDec.Extract.Bridge"));
        assert!(skel.contains("liftFnAtom_extractPure_reg_sound"));
        assert!(skel.contains("abiCallOk_of_pureReg_spec_conseq"));
        assert!(skel.contains("private theorem add_spec_lemma (lhs : BitVec 64) (rhs : BitVec 64)"));
        assert!(skel.contains("rw [addHigh_eq_pure] at hspec"));
    }

    #[test]
    fn emits_cyclic_rw_void_state_skeleton() {
        let (mach, fn_hints) = dummy_mach_and_hints(&[0, 1], &[], vec![]);
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![],
            allocas: vec![],
            blocks: vec![BasicBlock {
                id: 0,
                params: vec![ParamTy::I64, ParamTy::I64],
                ops: vec![Op::Store {
                    width: crate::decode::MemWidth::B8,
                    addr: 1,
                    val: 0,
                }],
                term: Term::CondBr {
                    cond: Cond::NeZero64(0),
                    t_bid: 0,
                    t_args: vec![1, 0],
                    f_bid: 1,
                    f_args: vec![],
                },
            }, BasicBlock {
                id: 1,
                params: vec![],
                ops: vec![],
                term: Term::Ret(vec![]),
            }],
        };
        let mut dwarf = DwarfHints::default();
        dwarf.param_names = vec!["buf".into(), "len".into()];
        let cfg = SkeletonConfig {
            namespace: "MyPkg.Proofs",
            decomp_import: "MyPkg.Proofs.FillDecomp",
            atom_import: "MyPkg.Generated.Atoms",
            atom_expr: "fillAtom",
            fn_name: "fill",
            debug_name: ".text.fill",
            hints: &dwarf,
            pure_emitted: true,
            monadic_emitted: false,
            high_emitted: false,
            extra_imports: &[],
            extra_opens: &[],
            use_bv_oracle: false,
        };
        let skel = emit_proof_skeleton(&cfg, &mach, &fn_hints, &ir);
        assert!(skel.contains("import ProofLib.VDec.Extract.StateBridge"));
        assert!(skel.contains("liftFnAtom_state_void_sound"));
        assert!(skel.contains("abiCallOk_of_stateVoid_spec_conseq"));
        assert!(skel.contains("rwRegionsOwn (rwIn rb)"));
        assert!(skel.contains("(buf : BitVec 64) (len : BitVec 64)"));
    }

    #[test]
    fn emits_lowir_fallback_skeleton_with_callee_env_and_allocas() {
        let sigs = vec![
            CallSig {
                sym_id: 0,
                target: TargetRef::Sym {
                    name: "helper_a".into(),
                    weak: false,
                },
                arg_count: 2,
                ret_count: 1,
                varg_count: 0,
                vret_count: 0,
                uses_sret: false,
                sret_override: None,
            },
            CallSig {
                sym_id: 1,
                target: TargetRef::Atom {
                    id_expr: "helperBId".into(),
                    sec_off: 0,
                },
                arg_count: 1,
                ret_count: 0,
                varg_count: 0,
                vret_count: 0,
                uses_sret: false,
                sret_override: None,
            },
        ];
        let (mach, fn_hints) = dummy_mach_and_hints(&[0], &[0], sigs);
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![32],
            blocks: vec![BasicBlock {
                id: 0,
                params: vec![ParamTy::I64],
                ops: vec![Op::Call {
                    sym: 0,
                    args: vec![0, 0],
                    ret_count: 1,
                vret_count: 0,
                }],
                term: Term::Ret(vec![0]),
            }],
        };
        let mut dwarf = DwarfHints::default();
        dwarf.param_names = vec!["n".into()];
        let cfg = SkeletonConfig {
            namespace: "MyPkg.Proofs",
            decomp_import: "MyPkg.Proofs.DispatchDecomp",
            atom_import: "MyPkg.Generated.Atoms",
            atom_expr: "dispatchAtom",
            fn_name: "dispatch",
            debug_name: ".text.dispatch",
            hints: &dwarf,
            pure_emitted: false,
            monadic_emitted: false,
            high_emitted: false,
            extra_imports: &[],
            extra_opens: &[],
            use_bv_oracle: false,
        };
        let skel = emit_proof_skeleton(&cfg, &mach, &fn_hints, &ir);
        assert!(skel.contains("import ProofLib.VDec.IR.Tactics"));
        assert!(skel.contains("import ProofLib.VDec.Lift.AbiBridge"));
        assert!(skel.contains("def dispatchCallees (pl : LinkPlacement) : CalleeEnv :="));
        assert!(skel.contains("calleeEnvOfList pl dispatchMachCFG.symSigs ["));
        assert!(skel.contains("SymId 0:"));
        assert!(skel.contains("SymId 1:"));
        assert!(skel.contains("theorem dispatch_ir_ok"));
        assert!(skel.contains("import ProofLib.VDec.Extract.LiftMacro"));
        assert!(skel.contains("vdec_lift ir dispatchAtom dispatchMachCFG dispatchHints dispatchIR (1, 1)"));
        assert!(skel.contains("ir_enter"));
        assert!(skel.contains("ir_steps"));
        assert!(skel.contains("ir_open_inv"));
        assert!(skel.contains("ir_call"));
        assert!(skel.contains("dispatch_noVen"));
    }

    #[test]
    fn emits_monadic_mprog_pure_skeleton_for_call_free_escaped_alloca() {
        let (mach, fn_hints) = dummy_mach_and_hints(&[0, 1], &[0], vec![]);
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![16],
            blocks: vec![BasicBlock {
                id: 0,
                params: vec![ParamTy::I64, ParamTy::I64],
                ops: vec![
                    Op::Pure(PureOp::AllocaAddr(0, 0), vec![]),
                    Op::Store {
                        width: crate::decode::MemWidth::X64,
                        addr: 0,
                        val: 2,
                    },
                    Op::Load {
                        width: crate::decode::MemWidth::X64,
                        signed: false,
                        out64: true,
                        addr: 0,
                    },
                ],
                term: Term::Ret(vec![0]),
            }],
        };
        let mut dwarf = DwarfHints::default();
        dwarf.param_names = vec!["x".into(), "y".into()];
        let cfg = SkeletonConfig {
            namespace: "MyPkg.Proofs",
            decomp_import: "MyPkg.Proofs.AllocaDecomp",
            atom_import: "MyPkg.Generated.Atoms",
            atom_expr: "allocaFnAtom",
            fn_name: "allocaFn",
            debug_name: ".text.allocaFn",
            hints: &dwarf,
            pure_emitted: false,
            monadic_emitted: true,
            high_emitted: false,
            extra_imports: &[],
            extra_opens: &[],
            use_bv_oracle: false,
        };
        let skel = emit_proof_skeleton(&cfg, &mach, &fn_hints, &ir);
        assert!(skel.contains("public import ProofLib.VDec.Extract.MonadicBridge"));
        assert!(skel.contains("liftFnAtom_mprogPure_sound"));
        assert!(skel.contains("allocaFnMonadic_eq"));
        assert!(skel.contains("(x : BitVec 64) (y : BitVec 64)"));
    }

    #[test]
    fn emits_monadic_callee_skeleton_with_max_callee_stack() {
        let sigs = vec![CallSig {
            sym_id: 0,
            target: TargetRef::Sym {
                name: "callee_fn".into(),
                weak: false,
            },
            arg_count: 2,
            ret_count: 1,
            varg_count: 0,
            vret_count: 0,
            uses_sret: false,
            sret_override: None,
        }];
        let (mach, fn_hints) = dummy_mach_and_hints(&[0], &[0], sigs);
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![16],
            blocks: vec![BasicBlock {
                id: 0,
                params: vec![ParamTy::I64],
                ops: vec![
                    Op::Pure(PureOp::AllocaAddr(0, 0), vec![]),
                    Op::Call {
                        sym: 0,
                        args: vec![0, 1],
                        ret_count: 1,
                vret_count: 0,
                    },
                ],
                term: Term::Ret(vec![0]),
            }],
        };
        let mut dwarf = DwarfHints::default();
        dwarf.param_names = vec!["val".into()];
        let cfg = SkeletonConfig {
            namespace: "MyPkg.Proofs",
            decomp_import: "MyPkg.Proofs.CallerDecomp",
            atom_import: "MyPkg.Generated.Atoms",
            atom_expr: "callerAtom",
            fn_name: "caller",
            debug_name: ".text.caller",
            hints: &dwarf,
            pure_emitted: false,
            monadic_emitted: true,
            high_emitted: false,
            extra_imports: &[],
            extra_opens: &[],
            use_bv_oracle: false,
        };
        let skel = emit_proof_skeleton(&cfg, &mach, &fn_hints, &ir);
        assert!(skel.contains("public import ProofLib.VDec.Extract.MonadicBridge"));
        assert!(skel.contains("import ProofLib.VDec.Extract.LiftMacro"));
        assert!(skel.contains("import ProofLib.VDec.Extract.MProgAuto"));
        assert!(skel.contains("def callerCallees (pl : LinkPlacement) : CalleeEnv :="));
        assert!(skel.contains("vdec_lift monadic callerAtom callerMachCFG callerHints callerIR (1, 1)"));
        assert!(skel.contains("eq := callerMonadic_eq"));
        assert!(skel.contains("private theorem caller_mprog_ok"));
        assert!(skel.contains("mprog_steps"));
        assert!(skel.contains("mprog_call"));
        assert!(skel.contains("caller_noVen"));
    }

    #[test]
    fn emits_monadic_abi7_and_abi8_skeletons() {
        for argc in [7usize, 8usize] {
            let expected_lift = format!(
                "vdec_lift monadic fnAtom fn{argc}MachCFG fn{argc}Hints fn{argc}IR ({argc}, 1)"
            );
            let regs: Vec<u8> = (0..argc as u8).collect();
            let sigs = vec![CallSig {
                sym_id: 0,
                target: TargetRef::Sym {
                    name: "helper".into(),
                    weak: false,
                },
                arg_count: 1,
                ret_count: 1,
                varg_count: 0,
                vret_count: 0,
                uses_sret: false,
                sret_override: None,
            }];
            let (mach, fn_hints) = dummy_mach_and_hints(&regs, &[0], sigs);
            let ir = IrFn {
                entry: 0,
                params: vec![ParamTy::I64; argc],
                ret_tys: vec![ParamTy::I64],
                allocas: vec![],
                blocks: vec![BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64; argc],
                    ops: vec![Op::Call {
                        sym: 0,
                        args: vec![0],
                        ret_count: 1,
                vret_count: 0,
                    }],
                    term: Term::Ret(vec![0]),
                }],
            };
            let mut dwarf = DwarfHints::default();
            dwarf.param_names = (0..argc).map(|i| format!("a{}", i)).collect();
            let fn_name = format!("fn{}", argc);
            let cfg = SkeletonConfig {
                namespace: "MyPkg.Proofs",
                decomp_import: "MyPkg.Proofs.FnDecomp",
                atom_import: "MyPkg.Generated.Atoms",
                atom_expr: "fnAtom",
                fn_name: &fn_name,
                debug_name: ".text.fn",
                hints: &dwarf,
                pure_emitted: false,
                monadic_emitted: true,
                high_emitted: false,
                extra_imports: &[],
                extra_opens: &[],
                use_bv_oracle: false,
            };
            let skel = emit_proof_skeleton(&cfg, &mach, &fn_hints, &ir);
            assert!(skel.contains(&expected_lift), "missing {} in:\n{}", expected_lift, skel);
            assert!(skel.contains(&format!("OnlyArgsRets {} 1", argc)));
            assert!(skel.contains(&format!("readCallArgVals rb {}", argc)));
            assert!(skel.contains(&format!("(from `rb.x{}`)", argc - 1)));
        }
    }

    #[test]
    fn emits_struct_codec_struct_own_and_while_step_scaffolding() {
        use crate::dwarf_hints::parse_struct_spec;

        let sigs = vec![CallSig {
            sym_id: 0,
            target: TargetRef::Sym {
                name: "step_fn".into(),
                weak: false,
            },
            arg_count: 1,
            ret_count: 1,
            varg_count: 0,
            vret_count: 0,
            uses_sret: false,
            sret_override: None,
        }];
        let (mach, fn_hints) = dummy_mach_and_hints(&[0, 1], &[0], sigs);
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64, ParamTy::I64],
                    ops: vec![Op::Call {
                        sym: 0,
                        args: vec![1],
                        ret_count: 1,
                vret_count: 0,
                    }],
                    term: Term::CondBr {
                        cond: Cond::NeZero64(0),
                        t_bid: 0,
                        t_args: vec![2, 0],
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
        let mut dwarf = DwarfHints::default();
        dwarf.param_names = vec!["ctx".into(), "dst".into()];
        let sh = parse_struct_spec("Counter(16):tag@0:u32,flags@4:u32,total@8:u64").unwrap();
        dwarf.structs.insert(sh.name.clone(), sh);
        dwarf.param_structs.insert(0, "Counter".into());
        dwarf.param_structs.insert(1, "Counter".into());

        let cfg = SkeletonConfig {
            namespace: "MyPkg.Proofs",
            decomp_import: "MyPkg.Proofs.LoopDecomp",
            atom_import: "MyPkg.Generated.Atoms",
            atom_expr: "loopAtom",
            fn_name: "loopStep",
            debug_name: ".text.loopStep",
            hints: &dwarf,
            pure_emitted: false,
            monadic_emitted: true,
            high_emitted: false,
            extra_imports: &[],
            extra_opens: &[],
            use_bv_oracle: false,
        };
        let skel = emit_proof_skeleton(&cfg, &mach, &fn_hints, &ir);
        assert!(skel.contains("public import ProofLib.VDec.High.Lens"));
        assert!(skel.contains("import ProofLib.VDec.Transfer.Imperative"));
        assert!(skel.contains("import ProofLib.Sep.Tactics"));
        assert!(skel.contains("def loopStepStructPre (rb : MachineRegs) (s_ctx : Counter) (s_dst : Counter) : SepProp"));
        assert!(skel.contains("VDec.High.structOwn Counter.codec rb.x0 s_ctx ∗ VDec.High.structOwn Counter.codec rb.x1 s_dst"));
        assert!(skel.contains("def loopStepStructPost (rb : MachineRegs) (s_ctx_out : Counter) (s_dst_out : Counter) : SepProp"));
        assert!(skel.contains("def loopStepStructRW (rb : MachineRegs) (s_ctx : Counter) (s_dst : Counter) : List RWRegion"));
        assert!(skel.contains("theorem loopStepStructPre_to_rwRegionsOwn"));
        assert!(skel.contains("theorem loopStepStructPost_of_rwRegionsOwn"));
        assert!(skel.contains("VDec.Transfer.whileStepM_ok"));

        // Single-struct extract skeleton uses singleton lemma without requiring Sep.Tactics.
        let (mach1, fn_hints1) = dummy_mach_and_hints(&[0], &[0], vec![]);
        let ir1 = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![BasicBlock {
                id: 0,
                params: vec![ParamTy::I64],
                ops: vec![Op::Load {
                    width: crate::decode::MemWidth::X64,
                    signed: false,
                    out64: true,
                    addr: 0,
                }],
                term: Term::Ret(vec![0]),
            }],
        };
        let mut dwarf1 = DwarfHints::default();
        dwarf1.param_names = vec!["st".into()];
        let sh1 = parse_struct_spec("Header(8):val@0:u64").unwrap();
        dwarf1.structs.insert(sh1.name.clone(), sh1);
        dwarf1.param_structs.insert(0, "Header".into());
        let cfg1 = SkeletonConfig {
            namespace: "MyPkg.Proofs",
            decomp_import: "MyPkg.Proofs.ReadDecomp",
            atom_import: "MyPkg.Generated.Atoms",
            atom_expr: "readAtom",
            fn_name: "readHdr",
            debug_name: ".text.readHdr",
            hints: &dwarf1,
            pure_emitted: true,
            monadic_emitted: false,
            high_emitted: false,
            extra_imports: &[],
            extra_opens: &[],
            use_bv_oracle: false,
        };
        let skel1 = emit_proof_skeleton(&cfg1, &mach1, &fn_hints1, &ir1);
        assert!(skel1.contains("public import ProofLib.VDec.High.Lens"));
        assert!(skel1.contains("public import MyPkg.Proofs.ReadDecomp"));
        assert!(!skel1.contains("import ProofLib.Sep.Tactics"));
        assert!(skel1.contains("VDec.High.structOwn_to_rwRegionsOwn_singleton Header.codec rb.x0 s_st"));
        assert!(skel1.contains("VDec.High.rwRegionsOwn_singleton_to_structOwn Header.codec rb.x0 s_st_out"));
    }

    #[test]
    fn routes_undef64_monadic_skeleton_to_mprog_ok() {
        let (mach, fn_hints) = dummy_mach_and_hints(&[0], &[0], vec![]);
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![BasicBlock {
                id: 0,
                params: vec![ParamTy::I64],
                ops: vec![Op::Undef64, Op::Pure(PureOp::Add64, vec![1, 0])],
                term: Term::Ret(vec![0]),
            }],
        };
        let cfg = SkeletonConfig {
            namespace: "MyPkg.Proofs",
            decomp_import: "MyPkg.Proofs.UndefDecomp",
            atom_import: "MyPkg.Generated.Atoms",
            atom_expr: "undefAtom",
            fn_name: "undefFn",
            debug_name: ".text.undefFn",
            hints: &DwarfHints::default(),
            pure_emitted: false,
            monadic_emitted: true,
            high_emitted: false,
            extra_imports: &[],
            extra_opens: &[],
            use_bv_oracle: false,
        };
        let skel = emit_proof_skeleton(&cfg, &mach, &fn_hints, &ir);
        assert!(skel.contains("private theorem undefFn_mprog_ok"));
        assert!(skel.contains("vdec_lift monadic undefAtom undefFnMachCFG undefFnHints undefFnIR (1, 1)"));
        assert!(skel.contains("mprog_steps"));
        assert!(!skel.contains("evalMProgPure"));
    }

    #[test]
    fn emits_interproc_skeleton_with_shared_lenses_and_ro_rw_regions() {
        let (_mach, fn_hints) = dummy_mach_and_hints(&[0, 1, 2, 3, 4], &[0], vec![]);
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64; 5],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![BasicBlock {
                id: 0,
                params: vec![ParamTy::I64; 5],
                ops: vec![
                    Op::Load {
                        width: crate::decode::MemWidth::W32,
                        signed: false,
                        out64: true,
                        addr: 0,
                    },
                    Op::Store {
                        width: crate::decode::MemWidth::W32,
                        addr: 2,
                        val: 0,
                    },
                ],
                term: Term::Ret(vec![0]),
            }],
        };
        let mut dwarf = DwarfHints::default();
        dwarf.param_names = vec![
            "hdr".into(),
            "dst".into(),
            "raw_in".into(),
            "raw_out".into(),
            "len".into(),
        ];
        dwarf.structs.insert(
            "Header".into(),
            crate::dwarf_hints::StructHint {
                name: "Header".into(),
                size: 8,
                fields: vec![crate::dwarf_hints::FieldHint {
                    name: "tag".into(),
                    offset: 0,
                    size: 8,
                }],
            },
        );
        dwarf.structs.insert(
            "Counter".into(),
            crate::dwarf_hints::StructHint {
                name: "Counter".into(),
                size: 8,
                fields: vec![crate::dwarf_hints::FieldHint {
                    name: "val".into(),
                    offset: 0,
                    size: 8,
                }],
            },
        );
        let cfg = SkeletonConfig {
            namespace: "MyPkg.Proofs",
            decomp_import: "MyPkg.Generated.UpdateDecomp",
            atom_import: "MyPkg.Generated.Atoms",
            atom_expr: "updateAtom",
            fn_name: "update",
            debug_name: ".text.update",
            hints: &DwarfHints::default(),
            pure_emitted: false,
            monadic_emitted: false,
            high_emitted: false,
            extra_imports: &[],
            extra_opens: &[],
            use_bv_oracle: false,
        };
        let pure_elig = PureEligibility {
            eligible: true,
            is_pure_no_store: false,
            uses_mem: true,
            uses_sym: false,
            has_store: true,
            has_unreachable: false,
            pure_is_monadic: true,
        };
        let ip = InterprocSkeletonHints {
            param_access: vec![
                (0, SkeletonParamAccess::StructReadOnly("Header".into())),
                (1, SkeletonParamAccess::StructReadWrite("Counter".into())),
                (2, SkeletonParamAccess::ReadOnlyPtr),
                (3, SkeletonParamAccess::ReadWritePtr),
                (4, SkeletonParamAccess::Scalar),
            ],
            disjoint_rw_pairs: vec![(1, 3)],
            callees: vec![],
            shared_lenses_import: Some("MyPkg.Generated.CrateLenses".into()),
            shared_lenses_namespace: Some("MyPkg.Generated.CrateLenses".into()),
        };

        let skel = emit_proof_skeleton_interproc(
            &cfg,
            &ir,
            &fn_hints,
            Some(&pure_elig),
            true,
            false,
            Some(&dwarf),
            Some(&ip),
        );

        // Shared lenses imported publicly & opened; decomp stays private since lenses live in shared module.
        assert!(skel.contains("public import ProofLib.VDec.High.Lens"));
        assert!(skel.contains("public import MyPkg.Generated.CrateLenses"));
        assert!(skel.contains("\nimport MyPkg.Generated.UpdateDecomp\n"));
        assert!(skel.contains("MyPkg.Generated.CrateLenses"));
        assert!(skel.contains("import ProofLib.Sep.Tactics"));

        // Interprocedural summary block.
        assert!(skel.contains("## Interprocedural Region Summary"));
        assert!(skel.contains("param 0 (`hdr`, `rb.x0`): RO struct `Header`"));
        assert!(skel.contains("param 1 (`dst`, `rb.x1`): RW struct `Counter`"));
        assert!(skel.contains("param 2 (`raw_in`, `rb.x2`): RO ptr"));
        assert!(skel.contains("param 3 (`raw_out`, `rb.x3`): RW ptr"));
        assert!(skel.contains("param 4 (`len`, `rb.x4`): scalar"));
        assert!(skel.contains("(param 1 `dst` / `rb.x1`, param 3 `raw_out` / `rb.x3`)"));

        // Pre-populated `roOf`, `rwIn`, `rwPre` (`structOwn` + `rwBytesOwn`), and bridge lemmas.
        assert!(skel.contains("@[expose] def updateRoOf (rb : MachineRegs)"));
        assert!(skel.contains("(rb.x0, dq_hdr, (Header.codec.encode s_hdr).map (fun b => b.getD 0#8))"));
        assert!(skel.contains("(rb.x2, dq_raw_in, bytes_raw_in)"));
        assert!(skel.contains("@[expose] def updateRwIn (rb : MachineRegs)"));
        assert!(skel.contains("(rb.x1, Counter.codec.encode s_dst)"));
        assert!(skel.contains("(rb.x3, bytes_raw_out)"));
        assert!(skel.contains("@[expose] def updateRwPre (rb : MachineRegs)"));
        assert!(skel.contains("VDec.High.structOwn Counter.codec rb.x1 s_dst ∗ rwBytesOwn rb.x3 bytes_raw_out"));
        assert!(skel.contains("theorem updateRwPre_to_rwRegionsOwn"));
        assert!(skel.contains("theorem updateRwPre_of_rwRegionsOwn"));
        assert!(skel.contains("rw [updateHigh_eq_pure] at hspec"));
    }

    #[test]
    fn emits_interproc_typed_callee_env_adapters_in_monadic_and_lowir_skeletons() {
        let (_mach, fn_hints) = dummy_mach_and_hints(&[0, 1], &[0], vec![]);
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![16],
            blocks: vec![BasicBlock {
                id: 0,
                params: vec![ParamTy::I64, ParamTy::I64],
                ops: vec![
                    Op::Pure(PureOp::AllocaAddr(0, 0), vec![]),
                    Op::Call {
                        sym: 0,
                        args: vec![1, 2],
                        ret_count: 1,
                vret_count: 0,
                    },
                    Op::Call {
                        sym: 1,
                        args: vec![0],
                        ret_count: 0,
                vret_count: 0,
                    },
                ],
                term: Term::Ret(vec![1]),
            }],
        };
        let mut dwarf = DwarfHints::default();
        dwarf.param_names = vec!["ctx".into(), "src".into()];
        dwarf.structs.insert(
            "State".into(),
            crate::dwarf_hints::StructHint {
                name: "State".into(),
                size: 8,
                fields: vec![crate::dwarf_hints::FieldHint {
                    name: "acc".into(),
                    offset: 0,
                    size: 8,
                }],
            },
        );
        let cfg = SkeletonConfig {
            namespace: "MyPkg.Proofs",
            decomp_import: "MyPkg.Generated.DriverDecomp",
            atom_import: "MyPkg.Generated.Atoms",
            atom_expr: "driverAtom",
            fn_name: "driver",
            debug_name: ".text.driver",
            hints: &dwarf,
            pure_emitted: false,
            monadic_emitted: false,
            high_emitted: false,
            extra_imports: &[],
            extra_opens: &[],
            use_bv_oracle: false,
        };
        let ip = InterprocSkeletonHints {
            param_access: vec![
                (0, SkeletonParamAccess::StructReadWrite("State".into())),
                (1, SkeletonParamAccess::ReadOnlyPtr),
            ],
            disjoint_rw_pairs: vec![],
            callees: vec![
                SkeletonCalleeInfo {
                    sym: "helper_step".into(),
                    arg_count: 2,
                    ret_count: 1,
                    stack_need: 64,
                    is_call: true,
                    uses_sret: false,
                },
                SkeletonCalleeInfo {
                    sym: "pkg::finish".into(),
                    arg_count: 1,
                    ret_count: 0,
                    stack_need: 32,
                    is_call: true,
                    uses_sret: false,
                },
            ],
            shared_lenses_import: Some("MyPkg.Generated.Lenses".into()),
            shared_lenses_namespace: Some("MyPkg.Proofs".into()),
        };

        // 1. Monadic `MProgOk` path.
        let mon_skel = emit_proof_skeleton_interproc(
            &cfg,
            &ir,
            &fn_hints,
            None,
            false,
            true,
            None,
            Some(&ip),
        );
        assert!(mon_skel.contains("public import ProofLib.VDec.Lift.AbiBridge"));
        assert!(mon_skel.contains("public import MyPkg.Generated.Lenses"));
        // Same namespace as `cfg.namespace` should not be added to `open`.
        assert!(!mon_skel.contains("open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VDec.IR VDec.Lift VDec.Extract VDec.High MyPkg.Proofs"));
        assert!(mon_skel.contains("@[expose] def calleeSpec_helper_step (spec : AbiSpec) (irSpec : IRCallSpec) : Prop :="));
        assert!(mon_skel.contains("irSpec = abiCallSpec 2 1 spec ∧ OnlyArgsRets 2 1 spec ∧ spec.stackNeed ≤ 64"));
        assert!(mon_skel.contains("@[expose] def calleeSpec_pkg__finish (spec : AbiSpec) (irSpec : IRCallSpec) : Prop :="));
        assert!(mon_skel.contains("irSpec = abiCallSpec 1 0 spec ∧ OnlyArgsRets 1 0 spec ∧ spec.stackNeed ≤ 32"));
        assert!(mon_skel.contains("@[expose] def driver_callees (pl : LinkPlacement) (spec_helper_step : AbiSpec) (spec_pkg__finish : AbiSpec) : CalleeEnv :="));
        assert!(mon_skel.contains("calleeSpec_helper_step spec_helper_step,"));
        assert!(mon_skel.contains("calleeSpec_pkg__finish spec_pkg__finish"));
        assert!(mon_skel.contains("theorem driver_hcallees"));
        assert!(mon_skel.contains("callee_abi_env ["));
        assert!(mon_skel.contains("driver_noVen"));
        assert!(mon_skel.contains("CalleeAbiEnv onExit driverAtom pl ctx 64 driverMachCFG.symSigs (driver_callees pl spec_helper_step spec_pkg__finish)"));
        assert!(!mon_skel.contains("(fun _s => False)"));
        // Single `StructReadWrite` param uses singleton bridge lemma.
        assert!(mon_skel.contains("VDec.High.structOwn_to_rwRegionsOwn_singleton State.codec rb.x0 s_ctx"));

        // 2. LowIR path (`has_monadic = false`).
        let low_skel = emit_proof_skeleton_interproc(
            &cfg,
            &ir,
            &fn_hints,
            None,
            false,
            false,
            None,
            Some(&ip),
        );
        assert!(low_skel.contains("public import ProofLib.VDec.Lift.AbiBridge"));
        assert!(low_skel.contains("@[expose] def driver_callees (pl : LinkPlacement) (spec_helper_step : AbiSpec) (spec_pkg__finish : AbiSpec) : CalleeEnv :="));
        assert!(low_skel.contains("theorem driver_hcallees"));
        assert!(low_skel.contains("IRFnOk driverIR (driver_callees pl spec_helper_step spec_pkg__finish)"));
        assert!(!low_skel.contains("(fun _s => False)"));
    }

    #[test]
    fn emits_loop_inv_and_measure_hints_in_cyclic_state_and_pure_skeletons() {
        // 1. Cyclic self-loop RW State function -> `VDec.High.whileFuel_inv`.
        let (_mach, fn_hints) = dummy_mach_and_hints(&[0, 1], &[], vec![]);
        let state_ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![],
            allocas: vec![],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64, ParamTy::I64],
                    ops: vec![Op::Store {
                        width: crate::decode::MemWidth::B8,
                        addr: 1,
                        val: 0,
                    }],
                    term: Term::CondBr {
                        cond: Cond::NeZero64(0),
                        t_bid: 0,
                        t_args: vec![1, 0],
                        f_bid: 1,
                        f_args: vec![],
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![],
                    ops: vec![],
                    term: Term::Ret(vec![]),
                },
            ],
        };
        let mut dwarf = DwarfHints::default();
        dwarf.param_names = vec!["buf".into(), "len".into()];
        let cfg = SkeletonConfig {
            namespace: "MyPkg.Proofs",
            decomp_import: "MyPkg.Proofs.FillDecomp",
            atom_import: "MyPkg.Generated.Atoms",
            atom_expr: "fillAtom",
            fn_name: "fill",
            debug_name: ".text.fill",
            hints: &dwarf,
            pure_emitted: true,
            monadic_emitted: false,
            high_emitted: true,
            extra_imports: &[],
            extra_opens: &[],
            use_bv_oracle: false,
        };
        let hints = vec![
            SkeletonLoopInvHint {
                header_block: 0,
                state_var_names: vec!["buf".into(), "len".into()],
                clauses: vec![
                    SkeletonInvClause {
                        lean_prop: "init_buf ≤ buf".into(),
                        z3_inductive: true,
                        requires_no_wrap: true,
                    },
                    SkeletonInvClause {
                        lean_prop: "len ≤ init_len".into(),
                        z3_inductive: true,
                        requires_no_wrap: false,
                    },
                    SkeletonInvClause {
                        lean_prop: "buf &&& 7#64 = 0#64".into(),
                        z3_inductive: false,
                        requires_no_wrap: false,
                    },
                ],
                measure_lean: Some("len.toNat".into()),
                measure_z3_verified: true,
            },
            // Duplicate header should be deduplicated cleanly (zero duplicate definitions).
            SkeletonLoopInvHint {
                header_block: 0,
                state_var_names: vec!["buf".into(), "len".into()],
                clauses: vec![],
                measure_lean: None,
                measure_z3_verified: false,
            },
        ];

        let state_skel = emit_proof_skeleton_full(
            &cfg,
            &state_ir,
            &fn_hints,
            None,
            true,
            false,
            None,
            None,
            &hints,
        );
        assert!(state_skel.contains("Apache License, Version 2.0"));
        assert!(state_skel.contains("\nmodule\n"));
        assert!(state_skel.contains("## Synthesized Loop Invariants & Termination Measures"));
        assert!(state_skel.contains("- Loop header `blk0` (state: `buf`, `len`):"));
        assert!(state_skel.contains("[Houdini-inductive] [requires no-wrap] `init_buf ≤ buf`"));
        assert!(state_skel.contains("[Houdini-inductive] `len ≤ init_len`"));
        assert!(state_skel.contains("[trace-observed] `buf &&& 7#64 = 0#64`"));
        assert!(state_skel.contains("Termination measure [Houdini-inductive]: `len.toNat`"));
        assert!(state_skel.contains(
            "private def fillLoopInv_blk0 (init_buf : BitVec 64) (init_len : BitVec 64) (buf : BitVec 64) (len : BitVec 64) : Prop :=\n  init_buf ≤ buf ∧\n  len ≤ init_len"
        ));
        assert!(state_skel.contains(
            "private def fillLoopMeas_blk0 (buf : BitVec 64) (len : BitVec 64) : Nat :=\n  len.toNat"
        ));
        // Only the Z3-inductive clauses appear in `fillLoopInv_blk0`, not the trace-only clause.
        assert_eq!(state_skel.matches("private def fillLoopInv_blk0").count(), 1);
        assert_eq!(state_skel.matches("private def fillLoopMeas_blk0").count(), 1);
        assert!(state_skel.contains("let inv_blk0 : (BitVec 64 × BitVec 64 × List RWRegion) → Prop :="));
        assert!(state_skel.contains("fun (buf', len', _rw') => fillLoopInv_blk0 buf len buf' len'"));
        assert!(state_skel.contains("fun (buf', len', _rw') => fillLoopMeas_blk0 buf' len'"));
        assert!(state_skel.contains("VDec.High.whileFuel_inv cond body inv_blk0 meas_blk0 hstep hinit"));
        assert!(!state_skel.contains("bv_decide"));
        assert!(!state_skel.contains("bv_oracle"));

        // 2. Cyclic multi-block Pure function -> `VDec.High.whileStepFuel_inv`, fallback to
        //    trace-observed clauses when none are Z3-inductive, and `None` measure -> `0`.
        let (_mach2, fn_hints2) = dummy_mach_and_hints(&[0, 1], &[0], vec![]);
        let pure_ir = IrFn {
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
                    ops: vec![],
                    term: Term::CondBr {
                        cond: Cond::NeZero64(1),
                        t_bid: 0,
                        t_args: vec![1, 0],
                        f_bid: 2,
                        f_args: vec![1],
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
        let mut dwarf2 = DwarfHints::default();
        dwarf2.param_names = vec!["acc".into(), "rem".into()];
        let cfg2 = SkeletonConfig {
            namespace: "MyPkg.Proofs",
            decomp_import: "MyPkg.Proofs.ScanDecomp",
            atom_import: "MyPkg.Generated.Atoms",
            atom_expr: "scanAtom",
            fn_name: "scan",
            debug_name: ".text.scan",
            hints: &dwarf2,
            pure_emitted: true,
            monadic_emitted: false,
            high_emitted: false,
            extra_imports: &[],
            extra_opens: &[],
            use_bv_oracle: false,
        };
        let pure_hints = vec![SkeletonLoopInvHint {
            header_block: 0,
            state_var_names: vec!["acc".into(), "rem".into()],
            clauses: vec![SkeletonInvClause {
                lean_prop: "rem ≤ 64#64".into(),
                z3_inductive: false,
                requires_no_wrap: false,
            }],
            measure_lean: None,
            measure_z3_verified: false,
        }];
        let pure_skel = emit_proof_skeleton_full(
            &cfg2,
            &pure_ir,
            &fn_hints2,
            None,
            false,
            false,
            None,
            None,
            &pure_hints,
        );
        assert!(pure_skel.contains("import ProofLib.VDec.High.Control"));
        assert!(pure_skel.contains(
            "private def scanLoopInv_blk0 (acc : BitVec 64) (rem : BitVec 64) : Prop :=\n  rem ≤ 64#64"
        ));
        assert!(pure_skel.contains(
            "private def scanLoopMeas_blk0 (acc : BitVec 64) (rem : BitVec 64) : Nat :=\n  0"
        ));
        assert!(pure_skel.contains(
            "VDec.High.whileStepFuel_inv step inv_blk0 meas_blk0 Post hstep hinit hfuel"
        ));
    }

    #[test]
    fn emits_loop_inv_and_measure_hints_in_cyclic_monadic_skeletons() {
        // 1. Cyclic Monadic `MProgOk` path (with callee) -> `VDec.Transfer.whileStepM_ok`.
        let (_mach, fn_hints) = dummy_mach_and_hints(&[0, 1], &[0], vec![]);
        let mon_callee_ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![16],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64, ParamTy::I64],
                    ops: vec![
                        Op::Pure(PureOp::AllocaAddr(0, 0), vec![]),
                        Op::Call {
                            sym: 0,
                            args: vec![2, 1],
                            ret_count: 1,
                vret_count: 0,
                        },
                    ],
                    term: Term::CondBr {
                        cond: Cond::NeZero64(0),
                        t_bid: 0,
                        t_args: vec![3, 0],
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
        let mut dwarf = DwarfHints::default();
        dwarf.param_names = vec!["ctx".into(), "cnt".into()];
        let cfg = SkeletonConfig {
            namespace: "MyPkg.Proofs",
            decomp_import: "MyPkg.Proofs.LoopStepDecomp",
            atom_import: "MyPkg.Generated.Atoms",
            atom_expr: "loopStepAtom",
            fn_name: "loopStep",
            debug_name: ".text.loopStep",
            hints: &dwarf,
            pure_emitted: false,
            monadic_emitted: true,
            high_emitted: false,
            extra_imports: &[],
            extra_opens: &[],
            use_bv_oracle: false,
        };
        let ip = InterprocSkeletonHints {
            callees: vec![SkeletonCalleeInfo {
                sym: "step_one".into(),
                arg_count: 2,
                ret_count: 1,
                stack_need: 32,
                is_call: true,
                uses_sret: false,
            }],
            ..Default::default()
        };
        let hints = vec![SkeletonLoopInvHint {
            header_block: 0,
            state_var_names: vec!["ctx".into(), "cnt".into()],
            clauses: vec![
                SkeletonInvClause {
                    lean_prop: "ctx = init_ctx".into(),
                    z3_inductive: true,
                    requires_no_wrap: false,
                },
                SkeletonInvClause {
                    lean_prop: "cnt ≤ init_cnt".into(),
                    z3_inductive: true,
                    requires_no_wrap: true,
                },
            ],
            measure_lean: Some("cnt.toNat".into()),
            measure_z3_verified: true,
        }];

        let mon_skel = emit_proof_skeleton_full(
            &cfg,
            &mon_callee_ir,
            &fn_hints,
            None,
            false,
            true,
            None,
            Some(&ip),
            &hints,
        );
        assert!(mon_skel.contains("import ProofLib.VDec.Transfer.Imperative"));
        assert!(mon_skel.contains(
            "private def loopStepLoopInv_blk0 (init_ctx : BitVec 64) (init_cnt : BitVec 64) (ctx : BitVec 64) (cnt : BitVec 64) : Prop :=\n  ctx = init_ctx ∧\n  cnt ≤ init_cnt"
        ));
        assert!(mon_skel.contains(
            "private def loopStepLoopMeas_blk0 (ctx : BitVec 64) (cnt : BitVec 64) : Nat :=\n  cnt.toNat"
        ));
        assert!(mon_skel.contains(
            "let inv_blk0 : (BitVec 64 × BitVec 64) → List RWRegion → SepProp :=\n    fun (ctx', cnt') _rw => ⌜loopStepLoopInv_blk0 rb.x0 rb.x1 ctx' cnt'⌝"
        ));
        assert!(mon_skel.contains(
            "let meas_blk0 : (BitVec 64 × BitVec 64) → Nat :=\n    fun (ctx', cnt') => loopStepLoopMeas_blk0 ctx' cnt'"
        ));
        assert!(mon_skel.contains(
            "VDec.Transfer.whileStepM_ok step inv_blk0 meas_blk0 Post hstep hfuel"
        ));
        assert!(!mon_skel.contains("bv_decide"));
        assert!(!mon_skel.contains("bv_oracle"));

        // 2. Cyclic call-free Monadic `evalMProgPure` path -> `VDec.High.whileStepFuel_inv`.
        let mon_pure_ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![16],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64, ParamTy::I64],
                    ops: vec![
                        Op::Pure(PureOp::AllocaAddr(0, 0), vec![]),
                        Op::Store {
                            width: crate::decode::MemWidth::X64,
                            addr: 0,
                            val: 2,
                        },
                    ],
                    term: Term::CondBr {
                        cond: Cond::NeZero64(1),
                        t_bid: 0,
                        t_args: vec![2, 1],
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
        let mon_pure_skel = emit_proof_skeleton_full(
            &cfg,
            &mon_pure_ir,
            &fn_hints,
            None,
            false,
            true,
            None,
            None,
            &hints,
        );
        assert!(mon_pure_skel.contains("import ProofLib.VDec.Transfer.Imperative"));
        assert!(mon_pure_skel.contains("private def loopStepLoopInv_blk0"));
        assert!(mon_pure_skel.contains("private def loopStepLoopMeas_blk0"));
        assert!(mon_pure_skel.contains(
            "VDec.High.whileStepFuel_inv step inv_blk0 meas_blk0 Post hstep hinit hfuel"
        ));
    }

    #[test]
    fn emit_proof_skeleton_full_empty_loop_invs_matches_interproc_verbatim() {
        let (_mach, fn_hints) = dummy_mach_and_hints(&[0, 1], &[], vec![]);
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![],
            allocas: vec![],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64, ParamTy::I64],
                    ops: vec![Op::Store {
                        width: crate::decode::MemWidth::B8,
                        addr: 1,
                        val: 0,
                    }],
                    term: Term::CondBr {
                        cond: Cond::NeZero64(0),
                        t_bid: 0,
                        t_args: vec![1, 0],
                        f_bid: 1,
                        f_args: vec![],
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![],
                    ops: vec![],
                    term: Term::Ret(vec![]),
                },
            ],
        };
        let mut dwarf = DwarfHints::default();
        dwarf.param_names = vec!["buf".into(), "len".into()];
        let cfg = SkeletonConfig {
            namespace: "MyPkg.Proofs",
            decomp_import: "MyPkg.Proofs.FillDecomp",
            atom_import: "MyPkg.Generated.Atoms",
            atom_expr: "fillAtom",
            fn_name: "fill",
            debug_name: ".text.fill",
            hints: &dwarf,
            pure_emitted: true,
            monadic_emitted: false,
            high_emitted: false,
            extra_imports: &[],
            extra_opens: &[],
            use_bv_oracle: false,
        };

        let old_out =
            emit_proof_skeleton_interproc(&cfg, &ir, &fn_hints, None, false, false, None, None);
        let new_out = emit_proof_skeleton_full(
            &cfg, &ir, &fn_hints, None, false, false, None, None, &[],
        );
        assert_eq!(old_out, new_out);
        assert!(!new_out.contains("LoopInv_blk"));
        assert!(!new_out.contains("LoopMeas_blk"));
    }

    #[test]
    fn bv_oracle_extract_pure_and_default_has_zero_bv_oracle() {
        let (mach, fn_hints) = dummy_mach_and_hints(&[0, 1], &[0], vec![]);
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![BasicBlock {
                id: 0,
                params: vec![ParamTy::I64, ParamTy::I64],
                ops: vec![Op::Pure(PureOp::Add64, vec![0, 1])],
                term: Term::Ret(vec![2]),
            }],
        };
        let mut dwarf = DwarfHints::default();
        dwarf.param_names = vec!["lhs".into(), "rhs".into()];
        let default_cfg = SkeletonConfig {
            namespace: "MyPkg.Proofs",
            decomp_import: "MyPkg.Proofs.AddDecomp",
            atom_import: "MyPkg.Generated.Atoms",
            atom_expr: "addAtom",
            fn_name: "add",
            debug_name: ".text.add",
            hints: &dwarf,
            pure_emitted: true,
            monadic_emitted: false,
            high_emitted: true,
            extra_imports: &[],
            extra_opens: &[],
            use_bv_oracle: false,
        };
        let default_skel = emit_proof_skeleton(&default_cfg, &mach, &fn_hints, &ir);
        assert!(!default_skel.contains("bv_oracle"));
        assert!(!default_skel.contains("ProofLib.BV.SmtOracle"));
        assert!(!default_skel.contains("bv-discharge"));
        assert!(default_skel.contains("  sorry\n"));

        let oracle_cfg = SkeletonConfig {
            use_bv_oracle: true,
            ..default_cfg
        };
        let oracle_skel = emit_proof_skeleton(&oracle_cfg, &mach, &fn_hints, &ir);
        assert!(oracle_skel.contains("\nimport ProofLib.BV.SmtOracle\n"));
        assert!(oracle_skel.contains("\nimport ProofLib.VDec.High.Fuse\n"));
        assert!(oracle_skel.contains("\nimport ProofLib.VDec.Transfer.AutoEquiv\n"));
        assert!(!oracle_skel.contains("public import ProofLib.BV.SmtOracle"));
        assert!(!oracle_skel.contains("public import ProofLib.VDec.High.Fuse"));
        assert!(!oracle_skel.contains("public import ProofLib.VDec.Transfer.AutoEquiv"));
        assert!(
            oracle_skel.contains(".agents/skills/lean-ide/lean-ide check <Proof.lean> (target: `add_spec_lemma`)")
                || oracle_skel.contains(".agents/skills/lean-ide/lean-ide check <Proof.lean>` (target: `add_spec_lemma`)")
        );
        assert!(oracle_skel.contains(
            ".agents/skills/lean-ide/bv-smt bv-discharge <Proof.lean> --vdec --workers 4 --apply"
        ));
        assert!(oracle_skel.contains(
            "  -- replace via: bv-smt bv-discharge <Proof.lean> --vdec --workers 4 --apply\n  bv_oracle\n"
        ));
        assert!(!oracle_skel.contains("  sorry\n"));
    }

    #[test]
    fn bv_oracle_cyclic_loop_invs_extract_monadic_and_lowir() {
        let (_mach, fn_hints) = dummy_mach_and_hints(&[0, 1], &[], vec![]);
        let state_ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![],
            allocas: vec![],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64, ParamTy::I64],
                    ops: vec![Op::Store {
                        width: crate::decode::MemWidth::B8,
                        addr: 0,
                        val: 1,
                    }],
                    term: Term::CondBr {
                        cond: Cond::NeZero64(1),
                        t_bid: 0,
                        t_args: vec![0, 1],
                        f_bid: 1,
                        f_args: vec![],
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![],
                    ops: vec![],
                    term: Term::Ret(vec![]),
                },
            ],
        };
        let mut dwarf = DwarfHints::default();
        dwarf.param_names = vec!["buf".into(), "len".into()];
        let loop_hints = vec![SkeletonLoopInvHint {
            header_block: 0,
            state_var_names: vec!["buf".into(), "len".into()],
            clauses: vec![
                SkeletonInvClause {
                    lean_prop: "init_buf ≤ buf".into(),
                    z3_inductive: true,
                    requires_no_wrap: true,
                },
                SkeletonInvClause {
                    lean_prop: "len ≤ init_len".into(),
                    z3_inductive: true,
                    requires_no_wrap: false,
                },
            ],
            measure_lean: Some("len.toNat".into()),
            measure_z3_verified: true,
        }];

        // 1. Cyclic extract skeleton with loop invariants + `use_bv_oracle: true`.
        let cfg_extract = SkeletonConfig {
            namespace: "MyPkg.Proofs",
            decomp_import: "MyPkg.Proofs.FillDecomp",
            atom_import: "MyPkg.Generated.Atoms",
            atom_expr: "fillAtom",
            fn_name: "fill",
            debug_name: ".text.fill",
            hints: &dwarf,
            pure_emitted: true,
            monadic_emitted: false,
            high_emitted: true,
            extra_imports: &[],
            extra_opens: &[],
            use_bv_oracle: true,
        };
        let extract_skel = emit_proof_skeleton_full(
            &cfg_extract,
            &state_ir,
            &fn_hints,
            None,
            true,
            false,
            None,
            None,
            &loop_hints,
        );
        assert!(extract_skel.contains("\nimport ProofLib.BV.SmtOracle\n"));
        assert!(extract_skel.contains("\nimport ProofLib.VDec.High.Fuse\n"));
        assert!(extract_skel.contains("\nimport ProofLib.VDec.Transfer.AutoEquiv\n"));
        assert!(!extract_skel.contains("public import ProofLib.BV.SmtOracle"));
        assert!(!extract_skel.contains("public import ProofLib.VDec.High.Fuse"));
        assert!(!extract_skel.contains("public import ProofLib.VDec.Transfer.AutoEquiv"));
        assert!(!extract_skel.contains("have _hinv_init_blk0"));
        assert!(!extract_skel.contains("have _hinv_step_blk0"));
        assert!(!extract_skel.contains("\n  bv_oracle\n"));
        assert!(extract_skel.contains("  sorry\n"));
        assert!(extract_skel.contains("refine _hwhile_blk0"));
        assert!(extract_skel.contains("lean-ide check <Proof.lean>"));
        assert!(extract_skel.contains("bv-smt bv-discharge <Proof.lean> --vdec --workers 4 --apply"));

        // 2. Monadic `MProgOk` cyclic skeleton with callees + loop invariants + `use_bv_oracle: true`.
        let (_mach_m, fn_hints_m) = dummy_mach_and_hints(&[0, 1], &[0], vec![]);
        let mon_callee_ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64, ParamTy::I64],
                    ops: vec![Op::Call {
                        sym: 0,
                        args: vec![0, 1],
                        ret_count: 1,
                vret_count: 0,
                    }],
                    term: Term::CondBr {
                        cond: Cond::NeZero64(1),
                        t_bid: 0,
                        t_args: vec![0, 1],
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
        let ip = InterprocSkeletonHints {
            callees: vec![SkeletonCalleeInfo {
                sym: "step_one".into(),
                arg_count: 2,
                ret_count: 1,
                stack_need: 32,
                is_call: true,
                uses_sret: false,
            }],
            ..Default::default()
        };
        let cfg_mon = SkeletonConfig {
            namespace: "MyPkg.Proofs",
            decomp_import: "MyPkg.Proofs.LoopStepDecomp",
            atom_import: "MyPkg.Generated.Atoms",
            atom_expr: "loopStepAtom",
            fn_name: "loopStep",
            debug_name: ".text.loopStep",
            hints: &dwarf,
            pure_emitted: false,
            monadic_emitted: true,
            high_emitted: false,
            extra_imports: &[],
            extra_opens: &[],
            use_bv_oracle: true,
        };
        let mon_skel = emit_proof_skeleton_full(
            &cfg_mon,
            &mon_callee_ir,
            &fn_hints_m,
            None,
            false,
            true,
            None,
            Some(&ip),
            &loop_hints,
        );
        assert!(mon_skel.contains("\nimport ProofLib.BV.SmtOracle\n"));
        assert!(mon_skel.contains("\nimport ProofLib.VDec.High.Fuse\n"));
        assert!(mon_skel.contains("\nimport ProofLib.VDec.Transfer.AutoEquiv\n"));
        assert!(mon_skel.contains("target: `loopStep_mprog_ok`"));
        assert!(!mon_skel.contains("invPure_blk0"));
        assert!(!mon_skel.contains("have _hinv_init_blk0"));
        assert!(!mon_skel.contains("have _hinv_step_blk0"));
        assert!(mon_skel.contains("refine _hwhile_blk0"));

        // 3. LowIR fallback skeleton with loop invariants + `use_bv_oracle: true` vs `false`.
        let cfg_low = SkeletonConfig {
            pure_emitted: false,
            monadic_emitted: false,
            use_bv_oracle: true,
            ..cfg_mon.clone()
        };
        let low_skel = emit_proof_skeleton_full(
            &cfg_low,
            &mon_callee_ir,
            &fn_hints_m,
            None,
            false,
            false,
            None,
            Some(&ip),
            &loop_hints,
        );
        assert!(low_skel.contains("\nimport ProofLib.BV.SmtOracle\n"));
        assert!(low_skel.contains("\nimport ProofLib.VDec.High.Fuse\n"));
        assert!(low_skel.contains("\nimport ProofLib.VDec.Transfer.AutoEquiv\n"));
        assert!(low_skel.contains("target: `loopStep_ir_ok`"));
        assert!(!low_skel.contains("have _hinv_init_blk0"));
        assert!(!low_skel.contains("have _hinv_step_blk0"));
        assert!(low_skel.contains("refine _hwhile_blk0"));

        let cfg_low_default = SkeletonConfig {
            use_bv_oracle: false,
            ..cfg_low
        };
        let low_default_skel = emit_proof_skeleton_full(
            &cfg_low_default,
            &mon_callee_ir,
            &fn_hints_m,
            None,
            false,
            false,
            None,
            Some(&ip),
            &loop_hints,
        );
        assert!(!low_default_skel.contains("bv_oracle"));
        assert!(!low_default_skel.contains("ProofLib.BV.SmtOracle"));
    }

    #[test]
    fn interproc_skeleton_preserves_symid_order_with_non_call_slots_and_non_codec_struct_fallback() {
        let (_mach, fn_hints) = dummy_mach_and_hints(&[0, 1], &[0], vec![]);
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![BasicBlock {
                id: 0,
                params: vec![ParamTy::I64, ParamTy::I64],
                ops: vec![
                    Op::Pure(PureOp::SymAddr(0, 0), vec![]),
                    Op::Call {
                        sym: 1,
                        args: vec![2],
                        ret_count: 1,
                vret_count: 0,
                    },
                    Op::Call {
                        sym: 2,
                        args: vec![2],
                        ret_count: 1,
                vret_count: 0,
                    },
                ],
                term: Term::Ret(vec![0]),
            }],
        };
        let mut dwarf = DwarfHints::default();
        dwarf.param_names = vec!["pkt_in".into(), "pkt_out".into()];
        // Non-codec struct: has an embedded 16-byte array field (`size: 16`, not 1|2|4|8).
        dwarf.structs.insert(
            "Packet".into(),
            crate::dwarf_hints::StructHint {
                name: "Packet".into(),
                size: 24,
                fields: vec![
                    crate::dwarf_hints::FieldHint {
                        name: "len".into(),
                        offset: 0,
                        size: 8,
                    },
                    crate::dwarf_hints::FieldHint {
                        name: "payload".into(),
                        offset: 8,
                        size: 16,
                    },
                ],
            },
        );
        let cfg = SkeletonConfig {
            namespace: "MyPkg.Proofs",
            decomp_import: "MyPkg.Generated.DispatchDecomp",
            atom_import: "MyPkg.Generated.Atoms",
            atom_expr: "dispatchAtom",
            fn_name: "dispatch",
            debug_name: ".text.dispatch",
            hints: &dwarf,
            pure_emitted: false,
            monadic_emitted: true,
            high_emitted: false,
            extra_imports: &[],
            extra_opens: &[],
            use_bv_oracle: false,
        };
        let ip = InterprocSkeletonHints {
            param_access: vec![
                (0, SkeletonParamAccess::StructReadOnly("Packet".into())),
                (1, SkeletonParamAccess::StructReadWrite("Packet".into())),
            ],
            disjoint_rw_pairs: vec![],
            // Deliberately non-alphabetical + non-call `SymAddr` at SymId 0.
            callees: vec![
                SkeletonCalleeInfo {
                    sym: "g_lookup_table".into(),
                    arg_count: 0,
                    ret_count: 0,
                    stack_need: 0,
                    is_call: false,
                    uses_sret: false,
                },
                SkeletonCalleeInfo {
                    sym: "zeta_first".into(),
                    arg_count: 1,
                    ret_count: 1,
                    stack_need: 32,
                    is_call: true,
                    uses_sret: false,
                },
                SkeletonCalleeInfo {
                    sym: "alpha_second".into(),
                    arg_count: 1,
                    ret_count: 1,
                    stack_need: 16,
                    is_call: true,
                    uses_sret: false,
                },
            ],
            shared_lenses_import: Some("MyPkg.Generated.Lenses".into()),
            shared_lenses_namespace: Some("MyPkg.Types".into()),
        };

        let skel = emit_proof_skeleton_interproc(
            &cfg,
            &ir,
            &fn_hints,
            None,
            false,
            true,
            Some(&dwarf),
            Some(&ip),
        );
        // Non-codec struct must NOT emit `Packet.codec`; falls back to raw byte lists.
        assert!(!skel.contains("Packet.codec"));
        assert!(skel.contains("(bytes_pkt_in : List (BitVec 8))"));
        assert!(skel.contains("(bytes_pkt_out : List (Option (BitVec 8)))"));
        assert!(skel.contains("rwBytesOwn rb.x1 bytes_pkt_out"));
        // Non-call SymAddr slot gets `(fun _ => False)` at SymId 0; no `calleeSpec_g_lookup_table`.
        assert!(!skel.contains("calleeSpec_g_lookup_table"));
        assert!(!skel.contains("spec_g_lookup_table"));
        let pos_false = skel.find("(fun _ => False),").expect("non-call slot missing");
        let pos_zeta = skel
            .find("calleeSpec_zeta_first spec_zeta_first,")
            .expect("SymId 1 callee missing");
        let pos_alpha = skel
            .find("calleeSpec_alpha_second spec_alpha_second")
            .expect("SymId 2 callee missing");
        assert!(
            pos_false < pos_zeta && pos_zeta < pos_alpha,
            "SymId positional order must be preserved (0: non-call, 1: zeta_first, 2: alpha_second)"
        );
        // Shared lenses opens `MyPkg.Types`, not `MyPkg.Generated.Lenses`.
        assert!(skel.contains("public import MyPkg.Generated.Lenses"));
        assert!(skel.contains("MyPkg.Types"));
        assert!(!skel.contains("open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VDec.IR VDec.Lift VDec.Extract VDec.High MyPkg.Generated.Lenses"));
    }

    #[test]
    fn loop_inv_binds_zero_suffix_init_vars_region_lens_and_non_i64_state_types() {
        // Stateful loop with entry `blk0` (`[I64, I64]`) jumping to loop header `blk1` with mixed
        // `ParamTy::I64`, `ParamTy::I32`, `ParamTy::Flags` header params, `_0` initial-state
        // identifiers, and a `VDec.High.readFieldRW` unchanged struct-field clause.
        let (_mach, fn_hints) = dummy_mach_and_hints(&[0, 1], &[], vec![]);
        let mixed_state_ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![],
            allocas: vec![],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64, ParamTy::I64],
                    ops: vec![
                        Op::Pure(PureOp::Trunc64to32, vec![0]),
                        Op::Pure(PureOp::SubFlags64, vec![2, 1]),
                    ],
                    term: Term::Jump {
                        target: 1,
                        args: vec![3, 1, 0],
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![ParamTy::I64, ParamTy::I32, ParamTy::Flags],
                    ops: vec![Op::Store {
                        width: crate::decode::MemWidth::X64,
                        addr: 2,
                        val: 2,
                    }],
                    term: Term::CondBr {
                        cond: Cond::NeZero32(1),
                        t_bid: 1,
                        t_args: vec![2, 1, 0],
                        f_bid: 2,
                        f_args: vec![],
                    },
                },
                BasicBlock {
                    id: 2,
                    params: vec![],
                    ops: vec![],
                    term: Term::Ret(vec![]),
                },
            ],
        };
        let mut dwarf = DwarfHints::default();
        dwarf.param_names = vec!["ctr".into(), "rem".into()];
        let cfg = SkeletonConfig {
            namespace: "MyPkg.Proofs",
            decomp_import: "MyPkg.Proofs.AccumDecomp",
            atom_import: "MyPkg.Generated.Atoms",
            atom_expr: "accumAtom",
            fn_name: "accum",
            debug_name: ".text.accum",
            hints: &dwarf,
            pure_emitted: true,
            monadic_emitted: false,
            high_emitted: true,
            extra_imports: &[],
            extra_opens: &[],
            use_bv_oracle: false,
        };
        let hints = vec![SkeletonLoopInvHint {
            header_block: 1,
            state_var_names: vec!["ctr".into(), "rem".into(), "fl".into()],
            clauses: vec![
                SkeletonInvClause {
                    lean_prop: "ctr = ctr_0".into(),
                    z3_inductive: true,
                    requires_no_wrap: false,
                },
                SkeletonInvClause {
                    lean_prop: "rem ≤ rem_0".into(),
                    z3_inductive: true,
                    requires_no_wrap: false,
                },
                SkeletonInvClause {
                    lean_prop: "VDec.High.readFieldRW WidgetCounter.tagLens ro rw ctr = VDec.High.readFieldRW WidgetCounter.tagLens ro rw_0 ctr_0".into(),
                    z3_inductive: true,
                    requires_no_wrap: false,
                },
            ],
            measure_lean: Some("rem.toNat".into()),
            measure_z3_verified: true,
        }];

        // 1. With lenses emitted (`shared_lenses_import: Some(...)`): binds `ro`, `rw_0`, `ctr_0`, `rem_0`,
        //    `BitVec 32`, `PState`, `rw`, and includes `List RWRegion` in the stateful loop tuple.
        let ip_with_lenses = InterprocSkeletonHints {
            shared_lenses_import: Some("MyPkg.Generated.Lenses".into()),
            shared_lenses_namespace: Some("MyPkg.Generated.Lenses".into()),
            ..Default::default()
        };
        let skel_lenses = emit_proof_skeleton_full(
            &cfg,
            &mixed_state_ir,
            &fn_hints,
            None,
            true,
            false,
            Some(&dwarf),
            Some(&ip_with_lenses),
            &hints,
        );
        assert!(skel_lenses.contains("public import ProofLib.VDec.High.Lens"));
        assert!(skel_lenses.contains(
            "private def accumLoopInv_blk1 (ro : List ReadRegion) (rw_0 : List RWRegion) (ctr_0 : BitVec 64) (rem_0 : BitVec 32) (ctr : BitVec 64) (rem : BitVec 32) (fl : PState) (rw : List RWRegion) : Prop :="
        ));
        assert!(skel_lenses.contains(
            "private def accumLoopMeas_blk1 (ctr : BitVec 64) (rem : BitVec 32) (fl : PState) : Nat :="
        ));
        assert!(skel_lenses.contains(
            "let inv_blk1 : (BitVec 64 × BitVec 32 × PState × List RWRegion) → Prop :=\n    fun (ctr', rem', fl', rw') => accumLoopInv_blk1 [] rw ctr (rem.truncate 32) ctr' rem' fl' rw'"
        ));
        assert!(skel_lenses.contains(
            "let meas_blk1 : (BitVec 64 × BitVec 32 × PState × List RWRegion) → Nat :=\n    fun (ctr', rem', fl', _rw') => accumLoopMeas_blk1 ctr' rem' fl'"
        ));

        // 2. Without lenses emitted (`interproc = None`, no param struct lenses): omits `readFieldRW`
        //    from `accumLoopInv_blk1` so no unbound `WidgetCounter.tagLens` appears in Lean code.
        let skel_no_lenses = emit_proof_skeleton_full(
            &cfg,
            &mixed_state_ir,
            &fn_hints,
            None,
            true,
            false,
            Some(&dwarf),
            None,
            &hints,
        );
        assert!(skel_no_lenses.contains(
            "private def accumLoopInv_blk1 (ctr_0 : BitVec 64) (rem_0 : BitVec 32) (ctr : BitVec 64) (rem : BitVec 32) (fl : PState) : Prop :=\n  ctr = ctr_0 ∧\n  rem ≤ rem_0"
        ));
        assert!(skel_no_lenses.contains(
            "fun (ctr', rem', fl', _rw') => accumLoopInv_blk1 ctr (rem.truncate 32) ctr' rem' fl'"
        ));

        // 3. Monadic `MProgOk` with callees + lenses: binds `rw'` (not `_rw`) and passes `ro`/`rw_0`/`rw'`.
        let mut ip_mon = ip_with_lenses;
        ip_mon.callees = vec![SkeletonCalleeInfo {
            sym: "helper".into(),
            arg_count: 1,
            ret_count: 0,
            stack_need: 16,
            is_call: true,
            uses_sret: false,
        }];
        let skel_mon = emit_proof_skeleton_full(
            &cfg,
            &mixed_state_ir,
            &fn_hints,
            None,
            false,
            true,
            Some(&dwarf),
            Some(&ip_mon),
            &hints,
        );
        assert!(skel_mon.contains(
            "let inv_blk1 : (BitVec 64 × BitVec 32 × PState) → List RWRegion → SepProp :=\n    fun (ctr', rem', fl') rw' => ⌜accumLoopInv_blk1 (sepRegionsToMem (roOf rb)) (allocasToRWRegions ab accumIR.allocas 0 ++ rwIn rb) rb.x0 (rb.x1.truncate 32) ctr' rem' fl' rw'⌝"
        ));
    }

    #[test]
    fn emits_sret_callee_adapters_and_entry_hints() {
        let dwarf = DwarfHints::default();
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![],
            allocas: vec![32],
            blocks: vec![BasicBlock {
                id: 0,
                params: vec![ParamTy::I64],
                ops: vec![
                    Op::Pure(PureOp::AllocaAddr(0, 0), vec![]),
                    Op::Call {
                        sym: 0,
                        args: vec![0, 1],
                        ret_count: 0,
                vret_count: 0,
                    },
                ],
                term: Term::Ret(vec![]),
            }],
        };
        let cfg = SkeletonConfig {
            namespace: "MyPkg.Proofs",
            decomp_import: "MyPkg.Proofs.CallerDecomp",
            atom_import: "MyPkg.Generated.Atoms",
            atom_expr: "callerAtom",
            fn_name: "caller",
            debug_name: ".text.caller",
            hints: &dwarf,
            pure_emitted: false,
            monadic_emitted: true,
            high_emitted: false,
            extra_imports: &[],
            extra_opens: &[],
            use_bv_oracle: false,
        };

        // 1. Interproc stubs emit `abiCallSpecSret`, `OnlyArgsRetsSret`, and `calleeEntryOk_abi_sret`.
        let (_, fn_hints) = dummy_mach_and_hints(&[0], &[], vec![]);
        let ip = InterprocSkeletonHints {
            callees: vec![SkeletonCalleeInfo {
                sym: "make_record".into(),
                arg_count: 1,
                ret_count: 0,
                stack_need: 32,
                is_call: true,
                uses_sret: true,
            }],
            ..Default::default()
        };
        let skel_ip = emit_proof_skeleton_interproc(
            &cfg,
            &ir,
            &fn_hints,
            None,
            false,
            true,
            Some(&dwarf),
            Some(&ip),
        );
        assert!(
            skel_ip.contains("irSpec = abiCallSpecSret 1 0 spec ∧ OnlyArgsRetsSret 1 0 spec ∧ spec.stackNeed ≤ 32"),
            "expected sret calleeSpec adapter:\n{}",
            skel_ip
        );
        assert!(
            skel_ip.contains("calleeEntryOk_abi_sret (symId := 0) (symName := \"make_record\") (argCount := 1) (retCount := 0)"),
            "expected calleeEntryOk_abi_sret hint:\n{}",
            skel_ip
        );

        // 2. Non-interproc atom callee comment hints `calleeEntryOk_abi_sret_atom`.
        let sigs = vec![CallSig {
            sym_id: 0,
            target: TargetRef::Atom {
                id_expr: "makeRecordAtomId".into(),
                sec_off: 0,
            },
            arg_count: 1,
            ret_count: 0,
            varg_count: 0,
            vret_count: 0,
            uses_sret: true,
            sret_override: None,
        }];
        let (mach_atom, fn_hints_atom) = dummy_mach_and_hints(&[0], &[], sigs);
        let skel_atom = emit_proof_skeleton(&cfg, &mach_atom, &fn_hints_atom, &ir);
        assert!(
            skel_atom.contains("abiCallSpecSret") && skel_atom.contains("calleeEntryOk_abi_sret_atom"),
            "expected atom sret callee hint:\n{}",
            skel_atom
        );
    }
}
