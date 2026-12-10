// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Whole-crate interprocedural call-graph planner, SCC wave scheduler, pointer/stack summary
//! inference, monomorphized clone clustering, and declarative `decompile.toml` generator.

#![allow(dead_code)]

use crate::atoms::{
    ParsedCodeAtom, ParsedDataAtom, RelocKind, RodataStore, TargetRef, find_atom_with_exports,
    parse_atoms_str, parse_data_atoms_str, parse_export_offsets, parse_export_sym_map,
};
use crate::decode::{AtomicOp, CondCode, MemWidth};
use crate::dwarf::{DwarfFnSig, DwarfIndex};
use crate::dwarf_hints::{self, DwarfHints};
use crate::equiv_emit::{self, EquivFnMeta, EquivStrategy};
use crate::fn_lift::{self, CallSig, FnHints, FnMachCfg, IndirectSigs};
use crate::infer;
use crate::lift::{Cond, IrFn, Op, ParamTy, PureOp, Term};
use crate::llvm_oracle::{OracleIndex, ParamKind};
use crate::monadic_emit;
use crate::pure_emit;
use anyhow::{Context, Result};
use rust_obj2lean::untrusted_dwarf::DwarfObject;
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write as _;
use std::fs;
use std::hash::{Hash, Hasher};
use std::path::{Path, PathBuf};

/// Cap applied to `max_callee_stack` propagation inside recursive SCCs (16-byte aligned).
const RECURSIVE_STACK_CAP: usize = 4096;

/// Parsed contents of a single `*Atoms.lean` module for whole-crate planning.
#[derive(Debug, Clone)]
pub struct ParsedFile {
    pub code_atoms: Vec<ParsedCodeAtom>,
    pub data_atoms: Vec<ParsedDataAtom>,
    pub export_map: BTreeMap<String, String>,
    pub rodata: RodataStore,
    pub lean_dir: PathBuf,
}

impl ParsedFile {
    /// Parse an `*Atoms.lean` file from disk, resolving companion `.bin` `.rodata` slices
    /// relative to the file's parent directory.
    pub fn from_file(path: &Path) -> Result<Self> {
        let src = fs::read_to_string(path)
            .with_context(|| format!("failed to read `{}`", path.display()))?;
        let lean_dir = path.parent().unwrap_or_else(|| Path::new("."));
        Self::from_str(&src, lean_dir)
    }

    /// Parse an `*Atoms.lean` source string with companion `.bin` lookups rooted at `lean_dir`.
    pub fn from_str(src: &str, lean_dir: &Path) -> Result<Self> {
        let code_atoms = parse_atoms_str(src)?;
        let data_atoms = parse_data_atoms_str(src)?;
        let export_offsets = parse_export_offsets(src);
        let export_map = parse_export_sym_map(src);
        let rodata = RodataStore::from_parsed(&data_atoms, &export_offsets, lean_dir);
        Ok(Self {
            code_atoms,
            data_atoms,
            export_map,
            rodata,
            lean_dir: lean_dir.to_path_buf(),
        })
    }

    /// Construct a [`ParsedFile`] directly from already-parsed components.
    pub fn from_parts(
        code_atoms: Vec<ParsedCodeAtom>,
        export_map: BTreeMap<String, String>,
        rodata: RodataStore,
        lean_dir: PathBuf,
    ) -> Self {
        Self {
            code_atoms,
            data_atoms: Vec::new(),
            export_map,
            rodata,
            lean_dir,
        }
    }
}

/// Inferred memory-access and struct-type classification for one entry parameter.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub enum ParamAccessMode {
    Scalar,
    ReadOnlyPtr,
    ReadWritePtr,
    StructReadOnly(String),
    StructReadWrite(String),
}

impl ParamAccessMode {
    /// True if this parameter is dereferenced as a pointer (read or write).
    pub fn is_ptr(&self) -> bool {
        !matches!(self, ParamAccessMode::Scalar)
    }

    /// True if memory reachable through this parameter may be written.
    pub fn is_rw(&self) -> bool {
        matches!(
            self,
            ParamAccessMode::ReadWritePtr | ParamAccessMode::StructReadWrite(_)
        )
    }

    /// Associated struct type name, if known from DWARF or struct hints.
    pub fn struct_name(&self) -> Option<&str> {
        match self {
            ParamAccessMode::StructReadOnly(s) | ParamAccessMode::StructReadWrite(s) => {
                Some(s.as_str())
            }
            _ => None,
        }
    }

    /// Monotone lattice join combining `self` with an incoming access summary.
    pub fn join(&self, other: &Self) -> Self {
        let is_ptr = self.is_ptr() || other.is_ptr();
        if !is_ptr {
            return ParamAccessMode::Scalar;
        }
        let is_rw = self.is_rw() || other.is_rw();
        let sname = self.struct_name().or_else(|| other.struct_name());
        match (is_rw, sname) {
            (false, None) => ParamAccessMode::ReadOnlyPtr,
            (true, None) => ParamAccessMode::ReadWritePtr,
            (false, Some(s)) => ParamAccessMode::StructReadOnly(s.to_string()),
            (true, Some(s)) => ParamAccessMode::StructReadWrite(s.to_string()),
        }
    }

    /// Upgrade a pointer parameter with a DWARF / hint struct type, leaving scalars untouched.
    pub fn upgrade_struct(&mut self, struct_name: &str) {
        match self {
            ParamAccessMode::ReadOnlyPtr | ParamAccessMode::StructReadOnly(_) => {
                *self = ParamAccessMode::StructReadOnly(struct_name.to_string());
            }
            ParamAccessMode::ReadWritePtr | ParamAccessMode::StructReadWrite(_) => {
                *self = ParamAccessMode::StructReadWrite(struct_name.to_string());
            }
            ParamAccessMode::Scalar => {}
        }
    }

    /// Concise human-readable type annotation for Markdown reports.
    pub fn display_compact(&self) -> String {
        match self {
            ParamAccessMode::Scalar => "u64".to_string(),
            ParamAccessMode::ReadOnlyPtr => "&ro u64".to_string(),
            ParamAccessMode::ReadWritePtr => "&mut u64".to_string(),
            ParamAccessMode::StructReadOnly(s) => format!("&ro {}", s),
            ParamAccessMode::StructReadWrite(s) => format!("&mut {}", s),
        }
    }
}

/// Summary of one entry parameter of a planned function.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ParamSummary {
    pub index: usize,
    pub name: Option<String>,
    pub access: ParamAccessMode,
}

/// Summary of one direct call or tail-call edge from a planned function.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CalleeEdgeSummary {
    pub sym: String,
    pub target_atom: Option<String>,
    pub arg_count: usize,
    pub ret_count: usize,
    pub is_tail: bool,
}

/// Extraction effect tier for a planned atom.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum FnEffectClass {
    PureReg,
    PureRO,
    StateRW,
    Monadic,
    Unlifted(String),
}

impl FnEffectClass {
    pub fn is_lifted(&self) -> bool {
        !matches!(self, FnEffectClass::Unlifted(_))
    }

    pub fn label(&self) -> &'static str {
        match self {
            FnEffectClass::PureReg => "PureReg",
            FnEffectClass::PureRO => "PureRO",
            FnEffectClass::StateRW => "StateRW",
            FnEffectClass::Monadic => "Monadic",
            FnEffectClass::Unlifted(_) => "Unlifted",
        }
    }
}

/// Per-atom planning node in a whole-crate verification plan.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct FnPlanNode {
    pub atom_ident: String,
    pub debug_name: String,
    pub exported_syms: Vec<String>,
    pub insn_count: usize,
    pub frame_size: usize,
    pub max_callee_stack: usize,
    pub has_recursive_stack: bool,
    pub arg_count: usize,
    pub ret_count: usize,
    pub arg_regs: Vec<String>,
    pub ret_regs: Vec<String>,
    pub effect: FnEffectClass,
    pub has_allocas: bool,
    pub has_calls: bool,
    pub has_loops: bool,
    pub params: Vec<ParamSummary>,
    pub disjoint_rw_pairs: Vec<(usize, usize)>,
    pub callees: Vec<CalleeEdgeSummary>,
    pub scc_id: usize,
    pub wave: usize,
    pub clone_of: Option<String>,
}

/// Cluster of structurally isomorphic monomorphized clones deduplicated via `VDec-TV`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CloneCluster {
    pub canonical: String,
    pub members: Vec<String>,
    pub arg_count: usize,
    pub ret_count: usize,
    pub insn_count: usize,
    pub strategy_label: String,
    pub fingerprint: u64,
}

/// Family of non-identical generic monomorphizations sharing a base generic function stem
/// (candidates for parametric proof reuse via `ProofLib.VDec.Transfer.MonoReuse`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct GenericFamily {
    pub stem: String,
    pub canonical: String,
    pub members: Vec<String>,
    pub source: String,
    pub min_insns: usize,
    pub max_insns: usize,
}

/// One topological wave of condensed call-graph SCCs (leaves at wave 0).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct SccWave {
    pub wave: usize,
    pub scc_ids: Vec<usize>,
    pub atoms: Vec<String>,
    pub has_mutual_recursion: bool,
}

/// Complete whole-crate interprocedural plan and clone-deduplication summary.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CratePlan {
    pub atoms_path: String,
    pub total_atoms: usize,
    pub reachable_atoms: usize,
    pub pruned_atoms: Vec<String>,
    pub lifted_atoms: usize,
    pub unlifted_atoms: usize,
    pub nodes: BTreeMap<String, FnPlanNode>,
    pub waves: Vec<SccWave>,
    pub clone_clusters: Vec<CloneCluster>,
    pub deduplicated_clones: usize,
    pub generic_families: Vec<GenericFamily>,
    pub shared_structs: Vec<String>,
}

/// Configuration options for [`build_crate_plan`].
#[derive(Debug, Clone)]
pub struct PlanOptions<'a> {
    pub atoms_path: &'a Path,
    pub roots: &'a [String],
    pub dwarf_hints: Option<&'a DwarfHints>,
    pub dwarf_index: Option<&'a DwarfIndex>,
    pub oracle_index: Option<&'a OracleIndex>,
    pub max_block_insns: usize,
}

/// Configuration options for [`emit_planned_decompile_toml`].
#[derive(Debug, Clone)]
pub struct TomlPlanOptions<'a> {
    pub base_dir: &'a str,
    pub out_dir: &'a str,
    pub atoms: &'a str,
    pub atom_import: Option<&'a str>,
    pub shared_lenses: Option<&'a str>,
    pub emit_high: bool,
}

/// Lifted IR and auxiliary metadata retained per atom for interprocedural analysis and clustering.
#[derive(Debug, Clone)]
pub struct LiftedAtomArtifact {
    pub mach: FnMachCfg,
    pub hints: FnHints,
    pub ir: IrFn,
    pub dwarf_param_structs: BTreeMap<usize, String>,
    pub oracle_param_kinds: BTreeMap<usize, ParamKind>,
}

// ============================================================================
// Symbol & Target Resolution Helpers
// ============================================================================

fn strip_text_prefix(s: &str) -> Option<&str> {
    for prefix in &[
        ".text.unlikely.",
        ".text.startup.",
        ".text.hot.",
        ".text.",
    ] {
        if let Some(rest) = s.strip_prefix(prefix) {
            if !rest.is_empty() {
                return Some(rest);
            }
        }
    }
    None
}

fn target_display_name(target: &TargetRef) -> String {
    match target {
        TargetRef::Sym { name, .. } => name.clone(),
        TargetRef::Atom { id_expr, .. } => {
            let short = id_expr.rsplit('.').next().unwrap_or(id_expr);
            short.strip_suffix("AtomId").unwrap_or(short).to_string()
        }
    }
}

struct AtomLookup<'a> {
    by_ident: BTreeMap<String, &'a ParsedCodeAtom>,
    by_debug: BTreeMap<String, String>,
    export_map: &'a BTreeMap<String, String>,
}

impl<'a> AtomLookup<'a> {
    fn new(atoms: &'a [ParsedCodeAtom], export_map: &'a BTreeMap<String, String>) -> Self {
        let mut by_ident = BTreeMap::new();
        let mut by_debug = BTreeMap::new();
        for a in atoms {
            by_ident.insert(a.ident.clone(), a);
            if !a.debug_name.is_empty() {
                by_debug
                    .entry(a.debug_name.clone())
                    .or_insert_with(|| a.ident.clone());
                if let Some(stripped) = strip_text_prefix(&a.debug_name) {
                    by_debug
                        .entry(stripped.to_string())
                        .or_insert_with(|| a.ident.clone());
                }
            }
        }
        Self {
            by_ident,
            by_debug,
            export_map,
        }
    }

    fn resolve_target(&self, target: &TargetRef) -> Option<String> {
        match target {
            TargetRef::Atom { id_expr, sec_off } if *sec_off == 0 => {
                let short = id_expr.rsplit('.').next().unwrap_or(id_expr);
                let ident = short
                    .strip_suffix("AtomId")
                    .or_else(|| short.strip_suffix("Atom"))
                    .unwrap_or(short);
                self.by_ident.contains_key(ident).then(|| ident.to_string())
            }
            TargetRef::Sym { name, .. } => {
                if let Some(ident) = self.export_map.get(name) {
                    if self.by_ident.contains_key(ident) {
                        return Some(ident.clone());
                    }
                }
                if self.by_ident.contains_key(name) {
                    return Some(name.clone());
                }
                self.by_debug.get(name).cloned()
            }
            _ => None,
        }
    }
}

fn candidate_names_for_atom(atom: &ParsedCodeAtom, exported_syms: &[String]) -> Vec<String> {
    let mut names = Vec::new();
    for s in exported_syms {
        if !names.contains(s) {
            names.push(s.clone());
        }
    }
    if let Some(stripped) = strip_text_prefix(&atom.debug_name) {
        let s = stripped.to_string();
        if !names.contains(&s) {
            names.push(s);
        }
    }
    if !atom.debug_name.is_empty() && !names.contains(&atom.debug_name) {
        names.push(atom.debug_name.clone());
    }
    if !names.contains(&atom.ident) {
        names.push(atom.ident.clone());
    }
    names
}

// ============================================================================
// Single-Atom Lifting & Classification
// ============================================================================

struct AtomLiftOutcome {
    mach: FnMachCfg,
    hints: FnHints,
    ir: IrFn,
    entry_args: Vec<u8>,
    ret_regs: Vec<u8>,
    matched_dwarf: Option<DwarfFnSig>,
}

fn try_lift_atom(
    atom: &ParsedCodeAtom,
    bytes: &[u8],
    parsed: &ParsedFile,
    dwarf_index: &DwarfIndex,
    oracle_index: &OracleIndex,
    max_block_insns: usize,
) -> Result<AtomLiftOutcome> {
    let empty_indirect = IndirectSigs::default();
    let abi = infer::infer_fn_abi_with_oracle(
        atom,
        bytes,
        &parsed.code_atoms,
        &parsed.export_map,
        &parsed.rodata,
        &parsed.lean_dir,
        dwarf_index,
        oracle_index,
        None,
        None,
        &[],
        &empty_indirect,
        max_block_insns,
    )?;

    let attempt_lift = |entry_args: &[u8],
                        ret_regs: &[u8],
                        call_sigs: &[CallSig],
                        indirect_sigs: &IndirectSigs,
                        extra_noreturn: &BTreeSet<TargetRef>,
                        dwarf_locals: &[crate::dwarf::DwarfStackLocal]|
     -> Result<(FnMachCfg, FnHints, IrFn)> {
        let self_target = TargetRef::Atom {
            id_expr: format!("{}AtomId", atom.ident),
            sec_off: 0,
        };
        let self_sig = call_sigs
            .iter()
            .find(|cs| cs.target == self_target)
            .cloned()
            .unwrap_or_else(|| CallSig {
                sym_id: call_sigs.len(),
                target: self_target,
                arg_count: entry_args
                    .iter()
                    .copied()
                    .filter(|&r| r < 8)
                    .map(|r| r as usize + 1)
                    .max()
                    .unwrap_or(0),
                ret_count: ret_regs.len(),
                varg_count: 0,
                vret_count: 0,
                uses_sret: entry_args.contains(&8),
                sret_override: None,
            });
        let mut mach = fn_lift::build_fn_mach_cfg_with_self(
            bytes,
            &atom.relocs,
            call_sigs,
            indirect_sigs,
            max_block_insns,
            extra_noreturn,
            &parsed.rodata,
            Some(&self_sig),
        )?;
        let layout = fn_lift::infer_frame_layout_with_dwarf(&mach, 0, &[], dwarf_locals)?;
        let hints = fn_lift::compute_fn_hints_with_masks(&mut mach, layout, entry_args, ret_regs)?;
        let ir = fn_lift::lift_fn(&mach, &hints)?;
        Ok((mach, hints, ir))
    };

    let dwarf_locals = abi
        .matched_dwarf
        .as_ref()
        .map(|d| d.stack_locals.as_slice())
        .unwrap_or(&[]);

    let primary_err = match attempt_lift(
        &abi.entry_args,
        &abi.ret_regs,
        &abi.call_sigs,
        &abi.indirect_sigs,
        &abi.extra_noreturn,
        dwarf_locals,
    ) {
        Ok((mach, hints, ir)) => {
            return Ok(AtomLiftOutcome {
                mach,
                hints,
                ir,
                entry_args: abi.entry_args,
                ret_regs: abi.ret_regs,
                matched_dwarf: abi.matched_dwarf,
            });
        }
        Err(e) => e,
    };

    // Fallback: retry alternate return arities / entry arg prefixes when static inference
    // under-approximated a return register or sret register.
    let mut ret_candidates: Vec<Vec<u8>> = Vec::new();
    for cand in [vec![0u8], vec![], vec![0u8, 1u8]] {
        if cand != abi.ret_regs {
            ret_candidates.push(cand);
        }
    }
    for ret_cand in ret_candidates {
        if let Ok(alt_abi) = infer::infer_fn_abi_with_oracle(
            atom,
            bytes,
            &parsed.code_atoms,
            &parsed.export_map,
            &parsed.rodata,
            &parsed.lean_dir,
            dwarf_index,
            oracle_index,
            None,
            Some(ret_cand.clone()),
            &[],
            &empty_indirect,
            max_block_insns,
        ) {
            let locals = alt_abi
                .matched_dwarf
                .as_ref()
                .map(|d| d.stack_locals.as_slice())
                .unwrap_or(&[]);
            if let Ok((mach, hints, ir)) = attempt_lift(
                &alt_abi.entry_args,
                &alt_abi.ret_regs,
                &alt_abi.call_sigs,
                &alt_abi.indirect_sigs,
                &alt_abi.extra_noreturn,
                locals,
            ) {
                return Ok(AtomLiftOutcome {
                    mach,
                    hints,
                    ir,
                    entry_args: alt_abi.entry_args,
                    ret_regs: alt_abi.ret_regs,
                    matched_dwarf: alt_abi.matched_dwarf,
                });
            }
        }
    }

    Err(primary_err)
}

fn is_ir_cyclic(ir: &IrFn) -> bool {
    let n = ir.blocks.len();
    let mut out_deg = vec![0usize; n];
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (bi, blk) in ir.blocks.iter().enumerate() {
        match &blk.term {
            Term::Jump { target, .. } => {
                if *target < n {
                    out_deg[bi] += 1;
                    preds[*target].push(bi);
                }
            }
            Term::CondBr { t_bid, f_bid, .. } => {
                for &tgt in &[*t_bid, *f_bid] {
                    if tgt < n {
                        out_deg[bi] += 1;
                        preds[tgt].push(bi);
                    }
                }
            }
            Term::Switch { cases, .. } => {
                let mut seen = BTreeSet::new();
                for &(_, tgt, _) in cases {
                    if tgt < n && seen.insert(tgt) {
                        out_deg[bi] += 1;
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
    let mut q: VecDeque<usize> = (0..n).filter(|&i| out_deg[i] == 0).collect();
    let mut visited = 0usize;
    while let Some(v) = q.pop_front() {
        visited += 1;
        for &u in &preds[v] {
            out_deg[u] -= 1;
            if out_deg[u] == 0 {
                q.push_back(u);
            }
        }
    }
    visited != n
}

fn classify_ir_properties(ident: &str, ir: &IrFn) -> (FnEffectClass, bool, bool, bool) {
    let mut uses_mem = false;
    let mut uses_sym = false;
    let mut has_store = false;
    let mut has_allocas = !ir.allocas.is_empty();
    let mut has_calls = false;

    for blk in &ir.blocks {
        for op in &blk.ops {
            match op {
                Op::Pure(PureOp::AllocaAddr(_, _), _) => has_allocas = true,
                Op::Pure(PureOp::SymAddr(_, _), _) => uses_sym = true,
                Op::Pure(_, _) | Op::Undef64 => {}
                Op::Load { .. }
                | Op::LoadPair64 { .. }
                | Op::LoadD { .. }
                | Op::LoadQ { .. }
                | Op::LoadPairQ { .. }
                | Op::LoadVecN { .. }
                | Op::LoadAtomic { .. } => uses_mem = true,
                Op::Store { .. }
                | Op::StorePair64 { .. }
                | Op::StoreD { .. }
                | Op::StoreQ { .. }
                | Op::StorePairQ { .. }
                | Op::StoreVecN { .. }
                | Op::StoreAtomic { .. }
                | Op::AtomicRmw { .. }
                | Op::Cas { .. }
                | Op::Stxr { .. } => {
                    has_store = true;
                }
                Op::Call { .. } | Op::CallIndirect { .. } => has_calls = true,
            }
        }
        if matches!(
            blk.term,
            Term::TailCall { .. } | Term::TailCallIndirect { .. }
        ) {
            has_calls = true;
        }
    }

    let has_loops = is_ir_cyclic(ir);
    let effect = if pure_emit::emit_pure_section(ident, ir).is_ok() {
        let is_void = ir.ret_tys.is_empty();
        if has_store || is_void {
            FnEffectClass::StateRW
        } else if uses_mem || uses_sym {
            FnEffectClass::PureRO
        } else {
            FnEffectClass::PureReg
        }
    } else if monadic_emit::validate_monadic_ir(ir).is_ok() {
        FnEffectClass::Monadic
    } else {
        FnEffectClass::Monadic
    };

    (effect, has_allocas, has_calls, has_loops)
}

fn extract_lifted_callees(
    ir: &IrFn,
    mach: &FnMachCfg,
    lookup: &AtomLookup<'_>,
    reachable: &BTreeSet<String>,
) -> Vec<CalleeEdgeSummary> {
    let mut by_key: BTreeMap<(String, Option<String>, bool), (usize, usize)> = BTreeMap::new();
    let mut record = |sym_id: usize, arg_count: usize, ret_count: usize, is_tail: bool| {
        let target_opt = mach
            .sym_sigs
            .iter()
            .find(|s| s.sym_id == sym_id)
            .map(|s| &s.target);
        let sym = target_opt
            .map(target_display_name)
            .unwrap_or_else(|| format!("sym#{}", sym_id));
        let target_atom = target_opt
            .and_then(|t| lookup.resolve_target(t))
            .filter(|id| reachable.contains(id));
        by_key
            .entry((sym, target_atom, is_tail))
            .and_modify(|(a, r)| {
                *a = (*a).max(arg_count);
                *r = (*r).max(ret_count);
            })
            .or_insert((arg_count, ret_count));
    };

    for blk in &ir.blocks {
        for op in &blk.ops {
            if let Op::Call {
                sym,
                args,
                ret_count,
                ..
            } = op
            {
                record(*sym, args.len(), *ret_count, false);
            }
        }
        if let Term::TailCall { sym_id, args } = &blk.term {
            record(*sym_id, args.len(), ir.ret_tys.len(), true);
        }
    }

    by_key
        .into_iter()
        .map(
            |((sym, target_atom, is_tail), (arg_count, ret_count))| CalleeEdgeSummary {
                sym,
                target_atom,
                arg_count,
                ret_count,
                is_tail,
            },
        )
        .collect()
}

fn extract_raw_callees(
    atom: &ParsedCodeAtom,
    lookup: &AtomLookup<'_>,
    reachable: &BTreeSet<String>,
) -> Vec<CalleeEdgeSummary> {
    let mut by_key: BTreeSet<(String, Option<String>, bool)> = BTreeSet::new();
    for r in &atom.relocs {
        let is_tail = match r.kind {
            RelocKind::Call26 => false,
            RelocKind::Jump26 => true,
            _ => continue,
        };
        let Some(target) = &r.target else { continue };
        if fn_lift::is_noreturn_target(target) {
            continue;
        }
        let sym = target_display_name(target);
        let target_atom = lookup
            .resolve_target(target)
            .filter(|id| reachable.contains(id));
        by_key.insert((sym, target_atom, is_tail));
    }
    by_key
        .into_iter()
        .map(|(sym, target_atom, is_tail)| CalleeEdgeSummary {
            sym,
            target_atom,
            arg_count: 0,
            ret_count: 0,
            is_tail,
        })
        .collect()
}

// ============================================================================
// Deterministic Iterative Tarjan SCC & Wave Condensation
// ============================================================================

/// Compute Tarjan's strongly connected components iteratively in reverse topological order
/// (leaf/sink SCCs first, callers later) with deterministic sorted traversal.
fn compute_tarjan_sccs(nodes: &[String], adj: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let n = nodes.len();
    let mut index_counter = 0usize;
    let mut indices = vec![usize::MAX; n];
    let mut lowlink = vec![0usize; n];
    let mut on_stack = vec![false; n];
    let mut tarjan_stack: Vec<usize> = Vec::new();
    let mut sccs: Vec<Vec<usize>> = Vec::new();

    // Explicit DFS frame: `(vertex, next_edge_cursor)`.
    let mut dfs_stack: Vec<(usize, usize)> = Vec::new();

    for start in 0..n {
        if indices[start] != usize::MAX {
            continue;
        }
        indices[start] = index_counter;
        lowlink[start] = index_counter;
        index_counter += 1;
        tarjan_stack.push(start);
        on_stack[start] = true;
        dfs_stack.push((start, 0));

        while let Some((v, next_idx)) = dfs_stack.last_mut() {
            let v = *v;
            if *next_idx < adj[v].len() {
                let w = adj[v][*next_idx];
                *next_idx += 1;
                if indices[w] == usize::MAX {
                    indices[w] = index_counter;
                    lowlink[w] = index_counter;
                    index_counter += 1;
                    tarjan_stack.push(w);
                    on_stack[w] = true;
                    dfs_stack.push((w, 0));
                } else if on_stack[w] {
                    lowlink[v] = lowlink[v].min(indices[w]);
                }
            } else {
                dfs_stack.pop();
                if let Some(&(parent, _)) = dfs_stack.last() {
                    lowlink[parent] = lowlink[parent].min(lowlink[v]);
                }
                if lowlink[v] == indices[v] {
                    let mut comp = Vec::new();
                    while let Some(w) = tarjan_stack.pop() {
                        on_stack[w] = false;
                        comp.push(w);
                        if w == v {
                            break;
                        }
                    }
                    comp.sort_unstable();
                    sccs.push(comp);
                }
            }
        }
    }

    sccs
}

fn assign_scc_waves(nodes: &mut BTreeMap<String, FnPlanNode>) -> Vec<SccWave> {
    let atom_ids: Vec<String> = nodes.keys().cloned().collect();
    let id_to_idx: BTreeMap<String, usize> = atom_ids
        .iter()
        .enumerate()
        .map(|(i, id)| (id.clone(), i))
        .collect();
    let n = atom_ids.len();
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];

    for (u, id) in atom_ids.iter().enumerate() {
        let mut outs: BTreeSet<usize> = BTreeSet::new();
        for edge in &nodes[id].callees {
            if let Some(tgt) = &edge.target_atom {
                if let Some(&v) = id_to_idx.get(tgt) {
                    outs.insert(v);
                }
            }
        }
        adj[u] = outs.into_iter().collect();
    }

    // Tarjan returns SCCs in reverse topological order: leaves first, callers after.
    let raw_sccs = compute_tarjan_sccs(&atom_ids, &adj);
    let num_sccs = raw_sccs.len();
    let mut raw_scc_of = vec![0usize; n];
    for (sid, comp) in raw_sccs.iter().enumerate() {
        for &v in comp {
            raw_scc_of[v] = sid;
        }
    }

    let mut raw_wave = vec![0usize; num_sccs];
    for (sid, comp) in raw_sccs.iter().enumerate() {
        let mut max_dep: Option<usize> = None;
        for &u in comp {
            for &v in &adj[u] {
                let dep_sid = raw_scc_of[v];
                if dep_sid != sid {
                    let w = raw_wave[dep_sid];
                    max_dep = Some(max_dep.map_or(w, |cur| cur.max(w)));
                }
            }
        }
        raw_wave[sid] = match max_dep {
            None => 0,
            Some(w) => w + 1,
        };
    }

    // Deterministically re-index SCCs by `(wave, smallest_atom_ident)`.
    let mut ordered_sccs: Vec<(usize, String, Vec<usize>)> = raw_sccs
        .into_iter()
        .enumerate()
        .map(|(sid, comp)| {
            let min_name = atom_ids[comp[0]].clone();
            (raw_wave[sid], min_name, comp)
        })
        .collect();
    ordered_sccs.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));

    let max_wave = ordered_sccs.iter().map(|x| x.0).max().unwrap_or(0);
    let mut wave_sccs: Vec<Vec<usize>> = if ordered_sccs.is_empty() {
        Vec::new()
    } else {
        vec![Vec::new(); max_wave + 1]
    };
    let mut wave_atoms: Vec<Vec<String>> = if ordered_sccs.is_empty() {
        Vec::new()
    } else {
        vec![Vec::new(); max_wave + 1]
    };
    let mut wave_mutual: Vec<bool> = if ordered_sccs.is_empty() {
        Vec::new()
    } else {
        vec![false; max_wave + 1]
    };

    for (new_sid, (w, _, comp)) in ordered_sccs.into_iter().enumerate() {
        wave_sccs[w].push(new_sid);
        if comp.len() > 1 {
            wave_mutual[w] = true;
        }
        for v in comp {
            let ident = &atom_ids[v];
            if let Some(node) = nodes.get_mut(ident) {
                node.scc_id = new_sid;
                node.wave = w;
            }
            wave_atoms[w].push(ident.clone());
        }
    }

    let mut waves = Vec::with_capacity(wave_sccs.len());
    for w in 0..wave_sccs.len() {
        wave_sccs[w].sort_unstable();
        wave_atoms[w].sort();
        waves.push(SccWave {
            wave: w,
            scc_ids: std::mem::take(&mut wave_sccs[w]),
            atoms: std::mem::take(&mut wave_atoms[w]),
            has_mutual_recursion: wave_mutual[w],
        });
    }
    waves
}

// ============================================================================
// Interprocedural Pointer-Access, Struct, Disjointness, & Stack-Depth Inference
// ============================================================================

fn align16(n: usize) -> usize {
    (n.saturating_add(15)) & !15
}

fn well_known_external_param_access(sym: &str, arg_idx: usize) -> ParamAccessMode {
    let base = sym.strip_prefix("__").unwrap_or(sym);
    match base {
        "memcpy" | "memmove" | "strcpy" | "strncpy" | "strcat" | "strncat" | "memcpy_chk"
        | "memmove_chk" => match arg_idx {
            0 => ParamAccessMode::ReadWritePtr,
            1 => ParamAccessMode::ReadOnlyPtr,
            _ => ParamAccessMode::Scalar,
        },
        "memset" | "memset_chk" => {
            if arg_idx == 0 {
                ParamAccessMode::ReadWritePtr
            } else {
                ParamAccessMode::Scalar
            }
        }
        "memcmp" | "bcmp" | "strcmp" | "strncmp" => match arg_idx {
            0 | 1 => ParamAccessMode::ReadOnlyPtr,
            _ => ParamAccessMode::Scalar,
        },
        "strlen" | "strnlen" | "memchr" | "memrchr" | "strchr" | "strrchr" => {
            if arg_idx == 0 {
                ParamAccessMode::ReadOnlyPtr
            } else {
                ParamAccessMode::Scalar
            }
        }
        _ => ParamAccessMode::Scalar,
    }
}

fn pure_op_taint(p: &PureOp, args: &[usize], env: &[BTreeSet<usize>]) -> BTreeSet<usize> {
    let lookup = |db: usize| -> BTreeSet<usize> {
        env.len()
            .checked_sub(1 + db)
            .and_then(|i| env.get(i))
            .cloned()
            .unwrap_or_default()
    };
    match p {
        PureOp::Add64 | PureOp::Add32 => {
            let mut s = BTreeSet::new();
            for &db in args {
                s.extend(lookup(db));
            }
            s
        }
        PureOp::Sub64 | PureOp::Sub32 => args.first().map(|&db| lookup(db)).unwrap_or_default(),
        PureOp::Zext32to64
        | PureOp::Sext32to64
        | PureOp::Trunc64to32
        | PureOp::Zext8to32
        | PureOp::Zext16to32
        | PureOp::Sext8to32
        | PureOp::Sext16to32
        | PureOp::Zext8to64
        | PureOp::Zext16to64
        | PureOp::Sext8to64
        | PureOp::Sext16to64 => args.first().map(|&db| lookup(db)).unwrap_or_default(),
        PureOp::And64 | PureOp::Or64 | PureOp::Bic64 => {
            let mut s = BTreeSet::new();
            for &db in args {
                s.extend(lookup(db));
            }
            s
        }
        PureOp::Csel64(_) | PureOp::Csel32(_) => {
            let mut s = BTreeSet::new();
            for &db in args.iter().take(2) {
                s.extend(lookup(db));
            }
            s
        }
        _ => BTreeSet::new(),
    }
}

struct IntraProcParamSummary {
    local_access: Vec<ParamAccessMode>,
    /// Intra-crate call flows: `(callee_atom_ident, caller_param_idx, callee_arg_idx)`.
    intra_flows: Vec<(String, usize, usize)>,
}

fn analyze_intraproc_param_taints(
    ir: &IrFn,
    mach: &FnMachCfg,
    lookup: &AtomLookup<'_>,
    reachable_atoms: &BTreeSet<String>,
) -> IntraProcParamSummary {
    let num_params = ir.params.len();
    let num_blocks = ir.blocks.len();
    let mut local_access = vec![ParamAccessMode::Scalar; num_params];
    let mut intra_flows: BTreeSet<(String, usize, usize)> = BTreeSet::new();

    if num_blocks == 0 || ir.entry >= num_blocks {
        return IntraProcParamSummary {
            local_access,
            intra_flows: Vec::new(),
        };
    }

    let mut blk_taints: Vec<Vec<BTreeSet<usize>>> = ir
        .blocks
        .iter()
        .map(|b| vec![BTreeSet::new(); b.params.len()])
        .collect();
    let mut reachable = vec![false; num_blocks];
    reachable[ir.entry] = true;
    for (i, slot) in blk_taints[ir.entry].iter_mut().enumerate() {
        if i < num_params {
            slot.insert(i);
        }
    }

    let step_block = |bi: usize, init: &[BTreeSet<usize>]| -> Vec<BTreeSet<usize>> {
        let blk = &ir.blocks[bi];
        let mut env: Vec<BTreeSet<usize>> = init.to_vec();
        for op in &blk.ops {
            match op {
                Op::Pure(p, args) => {
                    let t = pure_op_taint(p, args, &env);
                    env.push(t);
                }
                Op::Undef64
                | Op::Load { .. }
                | Op::LoadD { .. }
                | Op::LoadQ { .. }
                | Op::LoadAtomic { .. }
                | Op::AtomicRmw { .. }
                | Op::Cas { .. }
                | Op::Stxr { .. } => env.push(BTreeSet::new()),
                Op::LoadPair64 { .. } | Op::LoadPairQ { .. } => {
                    env.push(BTreeSet::new());
                    env.push(BTreeSet::new());
                }
                Op::LoadVecN { n, .. } => {
                    for _ in 0..*n {
                        env.push(BTreeSet::new());
                    }
                }
                Op::Call { ret_count, .. } | Op::CallIndirect { ret_count, .. } => {
                    for _ in 0..*ret_count {
                        env.push(BTreeSet::new());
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
        env
    };

    // Fixed-point taint propagation across CFG edges.
    loop {
        let mut changed = false;
        for bi in 0..num_blocks {
            if !reachable[bi] {
                continue;
            }
            let env = step_block(bi, &blk_taints[bi]);
            let mut propagate_edge = |tgt: usize, edge_args: &[usize]| {
                if tgt >= num_blocks {
                    return;
                }
                if !reachable[tgt] {
                    reachable[tgt] = true;
                    changed = true;
                }
                for (k, &db) in edge_args.iter().enumerate() {
                    if k >= blk_taints[tgt].len() {
                        break;
                    }
                    if let Some(src_idx) = env.len().checked_sub(1 + db) {
                        if let Some(src_set) = env.get(src_idx) {
                            for &p in src_set {
                                if blk_taints[tgt][k].insert(p) {
                                    changed = true;
                                }
                            }
                        }
                    }
                }
            };
            match &ir.blocks[bi].term {
                Term::Jump { target, args } => propagate_edge(*target, args),
                Term::CondBr {
                    t_bid,
                    t_args,
                    f_bid,
                    f_args,
                    ..
                } => {
                    propagate_edge(*t_bid, t_args);
                    propagate_edge(*f_bid, f_args);
                }
                Term::Switch { cases, .. } => {
                    for (_, tgt, cargs) in cases {
                        propagate_edge(*tgt, cargs);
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

    // Final scan over reachable blocks to collect loads, stores, and call argument flows.
    let lookup_taint = |env: &[BTreeSet<usize>], db: usize| -> Vec<usize> {
        env.len()
            .checked_sub(1 + db)
            .and_then(|i| env.get(i))
            .map(|s| s.iter().copied().collect())
            .unwrap_or_default()
    };

    for bi in 0..num_blocks {
        if !reachable[bi] {
            continue;
        }
        let blk = &ir.blocks[bi];
        let mut env: Vec<BTreeSet<usize>> = blk_taints[bi].clone();

        let mut record_call_args = |sym_id: usize,
                                    args: &[usize],
                                    cur_env: &[BTreeSet<usize>],
                                    local_access: &mut [ParamAccessMode]| {
            let target_opt = mach
                .sym_sigs
                .iter()
                .find(|s| s.sym_id == sym_id)
                .map(|s| &s.target);
            let callee_atom = target_opt
                .and_then(|t| lookup.resolve_target(t))
                .filter(|id| reachable_atoms.contains(id));
            let sym_name = target_opt.map(target_display_name);

            for (callee_arg_idx, &arg_db) in args.iter().enumerate() {
                for caller_param in lookup_taint(cur_env, arg_db) {
                    if caller_param >= num_params {
                        continue;
                    }
                    if let Some(ref callee_id) = callee_atom {
                        intra_flows.insert((callee_id.clone(), caller_param, callee_arg_idx));
                    } else if let Some(ref sym) = sym_name {
                        let ext = well_known_external_param_access(sym, callee_arg_idx);
                        if ext.is_ptr() {
                            local_access[caller_param] = local_access[caller_param].join(&ext);
                        }
                    }
                }
            }
        };

        for op in &blk.ops {
            match op {
                Op::Pure(p, args) => {
                    let t = pure_op_taint(p, args, &env);
                    env.push(t);
                }
                Op::Undef64 => env.push(BTreeSet::new()),
                Op::Load { addr, .. }
                | Op::LoadD { addr }
                | Op::LoadQ { addr }
                | Op::LoadAtomic { addr, .. } => {
                    for p in lookup_taint(&env, *addr) {
                        if p < num_params {
                            local_access[p] = local_access[p].join(&ParamAccessMode::ReadOnlyPtr);
                        }
                    }
                    env.push(BTreeSet::new());
                }
                Op::LoadPair64 { addr } | Op::LoadPairQ { addr } => {
                    for p in lookup_taint(&env, *addr) {
                        if p < num_params {
                            local_access[p] = local_access[p].join(&ParamAccessMode::ReadOnlyPtr);
                        }
                    }
                    env.push(BTreeSet::new());
                    env.push(BTreeSet::new());
                }
                Op::LoadVecN { n, addr, .. } => {
                    for p in lookup_taint(&env, *addr) {
                        if p < num_params {
                            local_access[p] = local_access[p].join(&ParamAccessMode::ReadOnlyPtr);
                        }
                    }
                    for _ in 0..*n {
                        env.push(BTreeSet::new());
                    }
                }
                Op::Store { addr, .. }
                | Op::StoreD { addr, .. }
                | Op::StoreQ { addr, .. }
                | Op::StorePair64 { addr, .. }
                | Op::StorePairQ { addr, .. }
                | Op::StoreVecN { addr, .. }
                | Op::StoreAtomic { addr, .. } => {
                    for p in lookup_taint(&env, *addr) {
                        if p < num_params {
                            local_access[p] = local_access[p].join(&ParamAccessMode::ReadWritePtr);
                        }
                    }
                }
                Op::AtomicRmw { addr, .. } | Op::Cas { addr, .. } | Op::Stxr { addr, .. } => {
                    for p in lookup_taint(&env, *addr) {
                        if p < num_params {
                            local_access[p] = local_access[p].join(&ParamAccessMode::ReadWritePtr);
                        }
                    }
                    env.push(BTreeSet::new());
                }
                Op::Call {
                    sym,
                    args,
                    ret_count,
                    vret_count,
                } => {
                    record_call_args(*sym, args, &env, &mut local_access);
                    for _ in 0..(*ret_count + *vret_count) {
                        env.push(BTreeSet::new());
                    }
                }
                Op::CallIndirect {
                    ret_count,
                    vret_count,
                    ..
                } => {
                    for _ in 0..(*ret_count + *vret_count) {
                        env.push(BTreeSet::new());
                    }
                }
            }
        }
        if let Term::TailCall { sym_id, args } = &blk.term {
            record_call_args(*sym_id, args, &env, &mut local_access);
        }
    }

    IntraProcParamSummary {
        local_access,
        intra_flows: intra_flows.into_iter().collect(),
    }
}

/// Propagate pointer-access modes, DWARF struct types, disjointness pairs, and `max_callee_stack`
/// bottom-up across condensed SCC waves (`wave 0` → `max_wave`).
pub fn infer_interproc_summaries(
    nodes: &mut BTreeMap<String, FnPlanNode>,
    waves: &[SccWave],
    lifted: &BTreeMap<String, LiftedAtomArtifact>,
    code_atoms: &[ParsedCodeAtom],
    export_map: &BTreeMap<String, String>,
) {
    let lookup = AtomLookup::new(code_atoms, export_map);
    let reachable_set: BTreeSet<String> = nodes.keys().cloned().collect();

    let is_oracle_non_ptr = |ident: &str, p_idx: usize| -> bool {
        lifted
            .get(ident)
            .and_then(|a| a.oracle_param_kinds.get(&p_idx))
            .is_some_and(|k| *k != ParamKind::Pointer)
    };

    // 1. Run intra-procedural base taint analysis on every lifted atom.
    let mut flows_by_atom: BTreeMap<String, Vec<(String, usize, usize)>> = BTreeMap::new();
    for (ident, art) in lifted {
        let intra = analyze_intraproc_param_taints(&art.ir, &art.mach, &lookup, &reachable_set);
        if let Some(node) = nodes.get_mut(ident) {
            for (i, acc) in intra.local_access.into_iter().enumerate() {
                if is_oracle_non_ptr(ident, i) {
                    continue;
                }
                if let Some(p) = node.params.get_mut(i) {
                    p.access = p.access.join(&acc);
                }
            }
            for (&p_idx, sname) in &art.dwarf_param_structs {
                if is_oracle_non_ptr(ident, p_idx) {
                    continue;
                }
                if let Some(p) = node.params.get_mut(p_idx) {
                    p.access.upgrade_struct(sname);
                }
            }
        }
        flows_by_atom.insert(ident.clone(), intra.intra_flows);
    }

    // Group atoms by `scc_id` for fixed-point iteration inside each SCC.
    let mut scc_members: BTreeMap<usize, Vec<String>> = BTreeMap::new();
    for (ident, node) in nodes.iter() {
        scc_members
            .entry(node.scc_id)
            .or_default()
            .push(ident.clone());
    }
    for members in scc_members.values_mut() {
        members.sort();
    }

    // 2. Propagate parameter access summaries & stack depths bottom-up across waves.
    for wave in waves {
        for &sid in &wave.scc_ids {
            let Some(members) = scc_members.get(&sid) else {
                continue;
            };
            let member_set: BTreeSet<&str> = members.iter().map(String::as_str).collect();

            // Fixed-point pointer-access propagation inside this SCC.
            loop {
                let mut changed = false;
                for caller_id in members {
                    let Some(flows) = flows_by_atom.get(caller_id) else {
                        continue;
                    };
                    let mut updates: Vec<(usize, ParamAccessMode)> = Vec::new();
                    for (callee_id, caller_p, callee_p) in flows {
                        if let Some(callee_node) = nodes.get(callee_id) {
                            if let Some(callee_param) = callee_node.params.get(*callee_p) {
                                if callee_param.access.is_ptr() {
                                    updates.push((*caller_p, callee_param.access.clone()));
                                }
                            }
                        }
                    }
                    if let Some(caller_node) = nodes.get_mut(caller_id) {
                        for (caller_p, incoming) in updates {
                            if is_oracle_non_ptr(caller_id, caller_p) {
                                continue;
                            }
                            if let Some(p) = caller_node.params.get_mut(caller_p) {
                                let joined = p.access.join(&incoming);
                                if joined != p.access {
                                    p.access = joined;
                                    changed = true;
                                }
                            }
                        }
                        if let Some(art) = lifted.get(caller_id) {
                            for (&p_idx, sname) in &art.dwarf_param_structs {
                                if is_oracle_non_ptr(caller_id, p_idx) {
                                    continue;
                                }
                                if let Some(p) = caller_node.params.get_mut(p_idx) {
                                    let before = p.access.clone();
                                    p.access.upgrade_struct(sname);
                                    if p.access != before {
                                        changed = true;
                                    }
                                }
                            }
                        }
                    }
                }
                if !changed {
                    break;
                }
            }

            // Stack-depth propagation inside this SCC.
            let has_internal_cycle = members.len() > 1
                || members.iter().any(|m| {
                    nodes[m]
                        .callees
                        .iter()
                        .any(|c| c.target_atom.as_deref() == Some(m.as_str()))
                });

            if !has_internal_cycle {
                for caller_id in members {
                    let mut req = 0usize;
                    let mut has_rec = false;
                    for edge in &nodes[caller_id].callees {
                        if let Some(callee_id) = &edge.target_atom {
                            if let Some(callee) = nodes.get(callee_id) {
                                let need = align16(callee.frame_size.saturating_add(callee.max_callee_stack));
                                req = req.max(need);
                                if callee.has_recursive_stack {
                                    has_rec = true;
                                }
                            }
                        }
                    }
                    if let Some(node) = nodes.get_mut(caller_id) {
                        node.max_callee_stack = req;
                        node.has_recursive_stack = has_rec;
                    }
                }
            } else {
                // Bounded fixed-point for mutually or directly recursive SCCs.
                let mut ext_max = 0usize;
                let mut scc_frame_sum = 0usize;
                for caller_id in members {
                    scc_frame_sum = scc_frame_sum.saturating_add(nodes[caller_id].frame_size);
                    for edge in &nodes[caller_id].callees {
                        if let Some(callee_id) = &edge.target_atom {
                            if !member_set.contains(callee_id.as_str()) {
                                if let Some(callee) = nodes.get(callee_id) {
                                    let need = align16(
                                        callee.frame_size.saturating_add(callee.max_callee_stack),
                                    );
                                    ext_max = ext_max.max(need);
                                }
                            }
                        }
                    }
                }
                let bounded = align16(ext_max.saturating_add(scc_frame_sum)).min(RECURSIVE_STACK_CAP);
                for caller_id in members {
                    if let Some(node) = nodes.get_mut(caller_id) {
                        node.max_callee_stack = align16(bounded);
                        node.has_recursive_stack = true;
                    }
                }
            }
        }
    }

    // 3. Populate `disjoint_rw_pairs` for every node, gating on pointer parameters when
    //    `OracleIndex` provides exact LLVM `ParamKind` metadata.
    for (ident, node) in nodes.iter_mut() {
        let mut pairs = Vec::new();
        let n = node.params.len();
        for i in 0..n {
            if is_oracle_non_ptr(ident, i) {
                continue;
            }
            for j in (i + 1)..n {
                if is_oracle_non_ptr(ident, j) {
                    continue;
                }
                let a = &node.params[i].access;
                let b = &node.params[j].access;
                if a.is_ptr() && b.is_ptr() && (a.is_rw() || b.is_rw()) {
                    pairs.push((i, j));
                }
            }
        }
        node.disjoint_rw_pairs = pairs;
    }
}

// ============================================================================
// Canonical IR Normalization & Monomorphized Clone Clustering
// ============================================================================

/// Deterministic 64-bit FNV-1a hasher (stable across runs, platforms, and Rust versions).
struct Fnv64Hasher(u64);

impl Default for Fnv64Hasher {
    fn default() -> Self {
        Self(0xcbf2_9ce4_8422_2325)
    }
}

impl Hasher for Fnv64Hasher {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 ^= b as u64;
            self.0 = self.0.wrapping_mul(0x0000_0100_0000_01b3);
        }
    }
}

fn param_ty_tag(t: ParamTy) -> u8 {
    match t {
        ParamTy::I32 => 0,
        ParamTy::I64 => 1,
        ParamTy::V128 => 2,
        ParamTy::Flags => 3,
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct CanonPureOp(PureOp);

impl Hash for CanonPureOp {
    fn hash<H: Hasher>(&self, state: &mut H) {
        let disc = std::mem::discriminant(&self.0);
        disc.hash(state);
        match &self.0 {
            PureOp::Const32(v) => {
                1u8.hash(state);
                v.hash(state);
            }
            PureOp::Const64(v) => {
                2u8.hash(state);
                v.hash(state);
            }
            PureOp::Const128(v) => {
                3u8.hash(state);
                v.hash(state);
            }
            PureOp::AllocaAddr(id, off) => {
                4u8.hash(state);
                id.hash(state);
                off.hash(state);
            }
            PureOp::SymAddr(id, off) => {
                5u8.hash(state);
                id.hash(state);
                off.hash(state);
            }
            PureOp::Shl32Imm(a) => {
                6u8.hash(state);
                a.hash(state);
            }
            PureOp::Shl64Imm(a) => {
                7u8.hash(state);
                a.hash(state);
            }
            PureOp::Lsr32Imm(a) => {
                8u8.hash(state);
                a.hash(state);
            }
            PureOp::Lsr64Imm(a) => {
                9u8.hash(state);
                a.hash(state);
            }
            PureOp::Asr32Imm(a) => {
                10u8.hash(state);
                a.hash(state);
            }
            PureOp::Asr64Imm(a) => {
                11u8.hash(state);
                a.hash(state);
            }
            PureOp::Ubfm32(r, s) => {
                12u8.hash(state);
                r.hash(state);
                s.hash(state);
            }
            PureOp::Ubfm64(r, s) => {
                13u8.hash(state);
                r.hash(state);
                s.hash(state);
            }
            PureOp::Sbfm32(r, s) => {
                14u8.hash(state);
                r.hash(state);
                s.hash(state);
            }
            PureOp::Sbfm64(r, s) => {
                15u8.hash(state);
                r.hash(state);
                s.hash(state);
            }
            PureOp::Bfm32(r, s) => {
                16u8.hash(state);
                r.hash(state);
                s.hash(state);
            }
            PureOp::Bfm64(r, s) => {
                17u8.hash(state);
                r.hash(state);
                s.hash(state);
            }
            PureOp::Extr32(l) => {
                18u8.hash(state);
                l.hash(state);
            }
            PureOp::Extr64(l) => {
                19u8.hash(state);
                l.hash(state);
            }
            PureOp::Csel32(c) => {
                20u8.hash(state);
                c.hash(state);
            }
            PureOp::Csel64(c) => {
                21u8.hash(state);
                c.hash(state);
            }
            PureOp::Csinc32(c) => {
                22u8.hash(state);
                c.hash(state);
            }
            PureOp::Csinc64(c) => {
                23u8.hash(state);
                c.hash(state);
            }
            PureOp::Csinv32(c) => {
                24u8.hash(state);
                c.hash(state);
            }
            PureOp::Csinv64(c) => {
                25u8.hash(state);
                c.hash(state);
            }
            PureOp::Csneg32(c) => {
                26u8.hash(state);
                c.hash(state);
            }
            PureOp::Csneg64(c) => {
                27u8.hash(state);
                c.hash(state);
            }
            PureOp::Ccmp32(c, nzcv) => {
                28u8.hash(state);
                c.hash(state);
                nzcv.hash(state);
            }
            PureOp::Ccmp64(c, nzcv) => {
                29u8.hash(state);
                c.hash(state);
                nzcv.hash(state);
            }
            PureOp::Ccmn32(c, nzcv) => {
                30u8.hash(state);
                c.hash(state);
                nzcv.hash(state);
            }
            PureOp::Ccmn64(c, nzcv) => {
                31u8.hash(state);
                c.hash(state);
                nzcv.hash(state);
            }
            PureOp::Add32 => 32u8.hash(state),
            PureOp::Add64 => 33u8.hash(state),
            PureOp::Sub32 => 34u8.hash(state),
            PureOp::Sub64 => 35u8.hash(state),
            PureOp::Adc32 => 36u8.hash(state),
            PureOp::Adc64 => 37u8.hash(state),
            PureOp::Sbc32 => 38u8.hash(state),
            PureOp::Sbc64 => 39u8.hash(state),
            PureOp::Mul32 => 40u8.hash(state),
            PureOp::Mul64 => 41u8.hash(state),
            PureOp::Madd32 => 42u8.hash(state),
            PureOp::Madd64 => 43u8.hash(state),
            PureOp::Msub32 => 44u8.hash(state),
            PureOp::Msub64 => 45u8.hash(state),
            PureOp::Umaddl => 46u8.hash(state),
            PureOp::Umsubl => 47u8.hash(state),
            PureOp::Smaddl => 48u8.hash(state),
            PureOp::Smsubl => 49u8.hash(state),
            PureOp::Umulh => 50u8.hash(state),
            PureOp::Smulh => 51u8.hash(state),
            PureOp::Udiv32 => 52u8.hash(state),
            PureOp::Udiv64 => 53u8.hash(state),
            PureOp::Sdiv32 => 54u8.hash(state),
            PureOp::Sdiv64 => 55u8.hash(state),
            PureOp::AddFlags32 => 56u8.hash(state),
            PureOp::AddFlags64 => 57u8.hash(state),
            PureOp::SubFlags32 => 58u8.hash(state),
            PureOp::SubFlags64 => 59u8.hash(state),
            PureOp::AdcFlags32 => 60u8.hash(state),
            PureOp::AdcFlags64 => 61u8.hash(state),
            PureOp::SbcFlags32 => 62u8.hash(state),
            PureOp::SbcFlags64 => 63u8.hash(state),
            PureOp::And32 => 64u8.hash(state),
            PureOp::And64 => 65u8.hash(state),
            PureOp::Or32 => 66u8.hash(state),
            PureOp::Or64 => 67u8.hash(state),
            PureOp::Xor32 => 68u8.hash(state),
            PureOp::Xor64 => 69u8.hash(state),
            PureOp::Bic32 => 70u8.hash(state),
            PureOp::Bic64 => 71u8.hash(state),
            PureOp::Orn32 => 72u8.hash(state),
            PureOp::Orn64 => 73u8.hash(state),
            PureOp::Eon32 => 74u8.hash(state),
            PureOp::Eon64 => 75u8.hash(state),
            PureOp::Not32 => 76u8.hash(state),
            PureOp::Not64 => 77u8.hash(state),
            PureOp::AndFlags32 => 78u8.hash(state),
            PureOp::AndFlags64 => 79u8.hash(state),
            PureOp::Shl32 => 80u8.hash(state),
            PureOp::Shl64 => 81u8.hash(state),
            PureOp::Lsr32 => 82u8.hash(state),
            PureOp::Lsr64 => 83u8.hash(state),
            PureOp::Asr32 => 84u8.hash(state),
            PureOp::Asr64 => 85u8.hash(state),
            PureOp::Ror32 => 86u8.hash(state),
            PureOp::Ror64 => 87u8.hash(state),
            PureOp::Rbit32 => 88u8.hash(state),
            PureOp::Rbit64 => 89u8.hash(state),
            PureOp::Rev32 => 90u8.hash(state),
            PureOp::Rev64 => 91u8.hash(state),
            PureOp::Rev16_32 => 92u8.hash(state),
            PureOp::Rev16_64 => 93u8.hash(state),
            PureOp::Rev32_64 => 94u8.hash(state),
            PureOp::Clz32 => 95u8.hash(state),
            PureOp::Clz64 => 96u8.hash(state),
            PureOp::Cls32 => 97u8.hash(state),
            PureOp::Cls64 => 98u8.hash(state),
            PureOp::Zext32to64 => 99u8.hash(state),
            PureOp::Sext32to64 => 100u8.hash(state),
            PureOp::Trunc64to32 => 101u8.hash(state),
            PureOp::Zext8to32 => 102u8.hash(state),
            PureOp::Zext16to32 => 103u8.hash(state),
            PureOp::Sext8to32 => 104u8.hash(state),
            PureOp::Sext16to32 => 105u8.hash(state),
            PureOp::Zext8to64 => 106u8.hash(state),
            PureOp::Zext16to64 => 107u8.hash(state),
            PureOp::Sext8to64 => 108u8.hash(state),
            PureOp::Sext16to64 => 109u8.hash(state),
            PureOp::Dup8b => 110u8.hash(state),
            PureOp::Cmeq8b => 111u8.hash(state),
            PureOp::CmltZero8b => 112u8.hash(state),
            PureOp::Umaxv8b => 113u8.hash(state),
            PureOp::Fmov64FromD => 114u8.hash(state),
            PureOp::Fmov32FromS => 115u8.hash(state),
            PureOp::FmovDFrom64 => 116u8.hash(state),
            PureOp::FmovSFrom32 => 117u8.hash(state),
            PureOp::Fmov64FromHiD => 118u8.hash(state),
            PureOp::FmovHiDFrom64 => 119u8.hash(state),
            PureOp::SimdThreeSame { q, u, size, opc } => {
                120u8.hash(state);
                (q, u, size, opc).hash(state);
            }
            PureOp::SimdTwoRegMisc { q, u, size, opc } => {
                121u8.hash(state);
                (q, u, size, opc).hash(state);
            }
            PureOp::SimdImmShift {
                q,
                op,
                immh,
                immb,
                opc,
            } => {
                122u8.hash(state);
                (q, op, immh, immb, opc).hash(state);
            }
            PureOp::SimdModImmRmw {
                q,
                op,
                immb,
                opc,
                rn,
            } => {
                123u8.hash(state);
                (q, op, immb, opc, rn).hash(state);
            }
            PureOp::SimdInsDup { q, op, imm5, imm4 } => {
                124u8.hash(state);
                (q, op, imm5, imm4).hash(state);
            }
            PureOp::SimdAcrossLanes { q, u, size, opc } => {
                125u8.hash(state);
                (q, u, size, opc).hash(state);
            }
            PureOp::SimdPermute { q, size, opc } => {
                126u8.hash(state);
                (q, size, opc).hash(state);
            }
            PureOp::SimdExt { q, imm4 } => {
                127u8.hash(state);
                (q, imm4).hash(state);
            }
            PureOp::SimdTbl { q, len, is_tbx } => {
                128u8.hash(state);
                (q, len, is_tbx).hash(state);
            }
            PureOp::SimdThreeDiff { q, u, size, opc } => {
                129u8.hash(state);
                (q, u, size, opc).hash(state);
            }
            PureOp::SimdDupScalar { imm5 } => {
                130u8.hash(state);
                imm5.hash(state);
            }
            PureOp::SimdAddpScalar => 131u8.hash(state),
            PureOp::SimdShlScalar { shift } => {
                132u8.hash(state);
                shift.hash(state);
            }
            PureOp::SimdPmull { q, is64 } => {
                133u8.hash(state);
                (q, is64).hash(state);
            }
            PureOp::SimdReplicate { q, w } => {
                134u8.hash(state);
                (q, w).hash(state);
            }
            PureOp::SimdSetLane { esize, idx } => {
                135u8.hash(state);
                (esize, idx).hash(state);
            }
            PureOp::SimdGetLane { esize, idx } => {
                136u8.hash(state);
                (esize, idx).hash(state);
            }
            PureOp::SimdDeinterleave {
                q,
                size,
                selem,
                s_idx,
            } => {
                137u8.hash(state);
                (q, size, selem, s_idx).hash(state);
            }
            PureOp::SimdInterleave { q, size, selem, k } => {
                138u8.hash(state);
                (q, size, selem, k).hash(state);
            }
            PureOp::SimdLd4rLane { q, size, s } => {
                139u8.hash(state);
                (q, size, s).hash(state);
            }
            PureOp::SimdPackSingle { w, idx } => {
                140u8.hash(state);
                (*w as u8, idx).hash(state);
            }
            PureOp::SimdSetLaneFromChunk { w, idx, s } => {
                141u8.hash(state);
                (*w as u8, idx, s).hash(state);
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum CanonCallee {
    SelfRec,
    IntraAtom(String),
    External(String),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum CanonOp {
    Pure(CanonPureOp, Vec<usize>),
    SymAddr {
        sym_id: usize,
        target: CanonCallee,
        offset: i64,
    },
    Undef64,
    Load {
        width: MemWidth,
        signed: bool,
        out64: bool,
        addr: usize,
    },
    LoadD {
        addr: usize,
    },
    LoadQ {
        addr: usize,
    },
    LoadPair64 {
        addr: usize,
    },
    LoadPairQ {
        addr: usize,
    },
    LoadVecN {
        q: bool,
        n: usize,
        addr: usize,
    },
    Store {
        width: MemWidth,
        addr: usize,
        val: usize,
    },
    StoreD {
        addr: usize,
        val: usize,
    },
    StoreQ {
        addr: usize,
        val: usize,
    },
    StorePair64 {
        addr: usize,
        val1: usize,
        val2: usize,
    },
    StorePairQ {
        addr: usize,
        val1: usize,
        val2: usize,
    },
    StoreVecN {
        q: bool,
        addr: usize,
        vals: Vec<usize>,
    },
    LoadAtomic {
        width: MemWidth,
        out64: bool,
        addr: usize,
    },
    StoreAtomic {
        width: MemWidth,
        addr: usize,
        val: usize,
    },
    AtomicRmw {
        op: AtomicOp,
        width: MemWidth,
        out64: bool,
        addr: usize,
        val: usize,
    },
    Cas {
        width: MemWidth,
        out64: bool,
        addr: usize,
        cmp: usize,
        new_val: usize,
    },
    Stxr {
        width: MemWidth,
        addr: usize,
        val: usize,
    },
    Call {
        sym_id: usize,
        callee: CanonCallee,
        args: Vec<usize>,
        ret_count: usize,
    },
    CallIndirect {
        target: usize,
        args: Vec<usize>,
        ret_count: usize,
        is_sret: bool,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum CanonCond {
    Flags(CondCode, usize),
    EqZero32(usize),
    NeZero32(usize),
    EqZero64(usize),
    NeZero64(usize),
    BitZero64(usize, u8),
    BitOne64(usize, u8),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum CanonTerm {
    Jump {
        target: usize,
        args: Vec<usize>,
    },
    CondBr {
        cond: CanonCond,
        t_bid: usize,
        t_args: Vec<usize>,
        f_bid: usize,
        f_args: Vec<usize>,
    },
    Ret(Vec<usize>),
    TailCall {
        sym_id: usize,
        callee: CanonCallee,
        args: Vec<usize>,
    },
    CallNoRet {
        sym: usize,
        callee: CanonCallee,
        args: Vec<usize>,
    },
    TailCallIndirect {
        target: usize,
        args: Vec<usize>,
    },
    Switch {
        scrut: usize,
        cases: Vec<(u64, usize, Vec<usize>)>,
    },
    Unreachable,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct CanonBlock {
    params: Vec<u8>,
    ops: Vec<CanonOp>,
    term: CanonTerm,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct CanonIr {
    params: Vec<u8>,
    ret_tys: Vec<u8>,
    allocas: Vec<usize>,
    blocks: Vec<CanonBlock>,
}

impl CanonIr {
    fn fingerprint(&self) -> u64 {
        let mut h = Fnv64Hasher::default();
        self.hash(&mut h);
        h.finish()
    }
}

fn canonicalize_ir(
    self_ident: &str,
    ir: &IrFn,
    mach: &FnMachCfg,
    lookup: &AtomLookup<'_>,
    nodes: &BTreeMap<String, FnPlanNode>,
) -> CanonIr {
    let n = ir.blocks.len();
    // 1. Canonical DFS block order starting at `ir.entry`.
    let mut dfs_order: Vec<usize> = Vec::new();
    let mut old_to_new: BTreeMap<usize, usize> = BTreeMap::new();
    if ir.entry < n {
        let mut stack: Vec<usize> = vec![ir.entry];
        while let Some(bid) = stack.pop() {
            if bid >= n || old_to_new.contains_key(&bid) {
                continue;
            }
            let new_id = dfs_order.len();
            old_to_new.insert(bid, new_id);
            dfs_order.push(bid);
            // Push successors in reverse order so DFS visits primary branch first.
            match &ir.blocks[bid].term {
                Term::Jump { target, .. } => stack.push(*target),
                Term::CondBr { t_bid, f_bid, .. } => {
                    stack.push(*f_bid);
                    stack.push(*t_bid);
                }
                Term::Switch { cases, .. } => {
                    for &(_, tgt, _) in cases.iter().rev() {
                        stack.push(tgt);
                    }
                }
                Term::Ret(_)
                | Term::TailCall { .. }
                | Term::CallNoRet { .. }
                | Term::TailCallIndirect { .. }
                | Term::Unreachable => {}
            }
        }
    }

    let resolve_callee = |sym_id: usize| -> CanonCallee {
        let Some(sig) = mach.sym_sigs.iter().find(|s| s.sym_id == sym_id) else {
            return CanonCallee::External(format!("sym#{}", sym_id));
        };
        if let Some(atom_id) = lookup.resolve_target(&sig.target) {
            if atom_id == self_ident {
                return CanonCallee::SelfRec;
            }
            if let Some(node) = nodes.get(&atom_id) {
                let canon_id = node.clone_of.clone().unwrap_or(atom_id);
                return CanonCallee::IntraAtom(canon_id);
            }
        }
        CanonCallee::External(target_display_name(&sig.target))
    };

    let to_ssa = |env_len: usize, db: usize| -> usize {
        env_len.checked_sub(1 + db).unwrap_or(usize::MAX)
    };

    let mut blocks = Vec::with_capacity(dfs_order.len());
    for old_bid in dfs_order {
        let blk = &ir.blocks[old_bid];
        let mut env_len = blk.params.len();
        let mut ops = Vec::with_capacity(blk.ops.len());

        for op in &blk.ops {
            let cop = match op {
                Op::Pure(PureOp::SymAddr(sid, off), _) => {
                    env_len += 1;
                    CanonOp::SymAddr {
                        sym_id: *sid,
                        target: resolve_callee(*sid),
                        offset: *off,
                    }
                }
                Op::Pure(p, args) => {
                    let norm_args: Vec<usize> = args.iter().map(|&db| to_ssa(env_len, db)).collect();
                    env_len += 1;
                    CanonOp::Pure(CanonPureOp(p.clone()), norm_args)
                }
                Op::Undef64 => {
                    env_len += 1;
                    CanonOp::Undef64
                }
                Op::Load {
                    width,
                    signed,
                    out64,
                    addr,
                } => {
                    let a = to_ssa(env_len, *addr);
                    env_len += 1;
                    CanonOp::Load {
                        width: *width,
                        signed: *signed,
                        out64: *out64,
                        addr: a,
                    }
                }
                Op::LoadD { addr } => {
                    let a = to_ssa(env_len, *addr);
                    env_len += 1;
                    CanonOp::LoadD { addr: a }
                }
                Op::LoadQ { addr } => {
                    let a = to_ssa(env_len, *addr);
                    env_len += 1;
                    CanonOp::LoadQ { addr: a }
                }
                Op::LoadPair64 { addr } => {
                    let a = to_ssa(env_len, *addr);
                    env_len += 2;
                    CanonOp::LoadPair64 { addr: a }
                }
                Op::LoadPairQ { addr } => {
                    let a = to_ssa(env_len, *addr);
                    env_len += 2;
                    CanonOp::LoadPairQ { addr: a }
                }
                Op::LoadVecN { q, n, addr } => {
                    let a = to_ssa(env_len, *addr);
                    env_len += *n;
                    CanonOp::LoadVecN {
                        q: *q,
                        n: *n,
                        addr: a,
                    }
                }
                Op::Store { width, addr, val } => CanonOp::Store {
                    width: *width,
                    addr: to_ssa(env_len, *addr),
                    val: to_ssa(env_len, *val),
                },
                Op::StoreD { addr, val } => CanonOp::StoreD {
                    addr: to_ssa(env_len, *addr),
                    val: to_ssa(env_len, *val),
                },
                Op::StoreQ { addr, val } => CanonOp::StoreQ {
                    addr: to_ssa(env_len, *addr),
                    val: to_ssa(env_len, *val),
                },
                Op::StorePair64 { addr, val1, val2 } => CanonOp::StorePair64 {
                    addr: to_ssa(env_len, *addr),
                    val1: to_ssa(env_len, *val1),
                    val2: to_ssa(env_len, *val2),
                },
                Op::StorePairQ { addr, val1, val2 } => CanonOp::StorePairQ {
                    addr: to_ssa(env_len, *addr),
                    val1: to_ssa(env_len, *val1),
                    val2: to_ssa(env_len, *val2),
                },
                Op::StoreVecN { q, addr, vals } => CanonOp::StoreVecN {
                    q: *q,
                    addr: to_ssa(env_len, *addr),
                    vals: vals.iter().map(|v| to_ssa(env_len, *v)).collect(),
                },
                Op::LoadAtomic {
                    width,
                    out64,
                    addr,
                } => {
                    let a = to_ssa(env_len, *addr);
                    env_len += 1;
                    CanonOp::LoadAtomic {
                        width: *width,
                        out64: *out64,
                        addr: a,
                    }
                }
                Op::StoreAtomic { width, addr, val } => CanonOp::StoreAtomic {
                    width: *width,
                    addr: to_ssa(env_len, *addr),
                    val: to_ssa(env_len, *val),
                },
                Op::AtomicRmw {
                    op,
                    width,
                    out64,
                    addr,
                    val,
                } => {
                    let a = to_ssa(env_len, *addr);
                    let v = to_ssa(env_len, *val);
                    env_len += 1;
                    CanonOp::AtomicRmw {
                        op: *op,
                        width: *width,
                        out64: *out64,
                        addr: a,
                        val: v,
                    }
                }
                Op::Cas {
                    width,
                    out64,
                    addr,
                    cmp,
                    new_val,
                } => {
                    let a = to_ssa(env_len, *addr);
                    let c = to_ssa(env_len, *cmp);
                    let nv = to_ssa(env_len, *new_val);
                    env_len += 1;
                    CanonOp::Cas {
                        width: *width,
                        out64: *out64,
                        addr: a,
                        cmp: c,
                        new_val: nv,
                    }
                }
                Op::Stxr { width, addr, val } => {
                    let a = to_ssa(env_len, *addr);
                    let v = to_ssa(env_len, *val);
                    env_len += 1;
                    CanonOp::Stxr {
                        width: *width,
                        addr: a,
                        val: v,
                    }
                }
                Op::Call {
                    sym,
                    args,
                    ret_count,
                    vret_count,
                } => {
                    let norm_args: Vec<usize> = args.iter().map(|&db| to_ssa(env_len, db)).collect();
                    env_len += *ret_count + *vret_count;
                    CanonOp::Call {
                        sym_id: *sym,
                        callee: resolve_callee(*sym),
                        args: norm_args,
                        ret_count: *ret_count + *vret_count,
                    }
                }
                Op::CallIndirect {
                    target,
                    args,
                    ret_count,
                    is_sret,
                    vret_count,
                    ..
                } => {
                    let t = to_ssa(env_len, *target);
                    let norm_args: Vec<usize> = args.iter().map(|&db| to_ssa(env_len, db)).collect();
                    env_len += *ret_count + *vret_count;
                    CanonOp::CallIndirect {
                        target: t,
                        args: norm_args,
                        ret_count: *ret_count + *vret_count,
                        is_sret: *is_sret,
                    }
                }
            };
            ops.push(cop);
        }

        let norm_bid = |b: usize| old_to_new.get(&b).copied().unwrap_or(usize::MAX);
        let norm_args = |xs: &[usize]| -> Vec<usize> {
            xs.iter().map(|&db| to_ssa(env_len, db)).collect()
        };
        let term = match &blk.term {
            Term::Jump { target, args } => CanonTerm::Jump {
                target: norm_bid(*target),
                args: norm_args(args),
            },
            Term::CondBr {
                cond,
                t_bid,
                t_args,
                f_bid,
                f_args,
            } => {
                let c = match cond {
                    Cond::Flags(cc, db) => CanonCond::Flags(*cc, to_ssa(env_len, *db)),
                    Cond::EqZero32(db) => CanonCond::EqZero32(to_ssa(env_len, *db)),
                    Cond::NeZero32(db) => CanonCond::NeZero32(to_ssa(env_len, *db)),
                    Cond::EqZero64(db) => CanonCond::EqZero64(to_ssa(env_len, *db)),
                    Cond::NeZero64(db) => CanonCond::NeZero64(to_ssa(env_len, *db)),
                    Cond::BitZero64(db, bit) => CanonCond::BitZero64(to_ssa(env_len, *db), *bit),
                    Cond::BitOne64(db, bit) => CanonCond::BitOne64(to_ssa(env_len, *db), *bit),
                };
                CanonTerm::CondBr {
                    cond: c,
                    t_bid: norm_bid(*t_bid),
                    t_args: norm_args(t_args),
                    f_bid: norm_bid(*f_bid),
                    f_args: norm_args(f_args),
                }
            }
            Term::Ret(vals) => CanonTerm::Ret(norm_args(vals)),
            Term::TailCall { sym_id, args } => CanonTerm::TailCall {
                sym_id: *sym_id,
                callee: resolve_callee(*sym_id),
                args: norm_args(args),
            },
            Term::CallNoRet { sym, args } => CanonTerm::CallNoRet {
                sym: *sym,
                callee: resolve_callee(*sym),
                args: norm_args(args),
            },
            Term::TailCallIndirect { target, args, .. } => CanonTerm::TailCallIndirect {
                target: to_ssa(env_len, *target),
                args: norm_args(args),
            },
            Term::Switch { scrut, cases } => CanonTerm::Switch {
                scrut: to_ssa(env_len, *scrut),
                cases: cases
                    .iter()
                    .map(|(k, tgt, cargs)| (*k, norm_bid(*tgt), norm_args(cargs)))
                    .collect(),
            },
            Term::Unreachable => CanonTerm::Unreachable,
        };

        blocks.push(CanonBlock {
            params: blk.params.iter().map(|&t| param_ty_tag(t)).collect(),
            ops,
            term,
        });
    }

    CanonIr {
        params: ir.params.iter().map(|&t| param_ty_tag(t)).collect(),
        ret_tys: ir.ret_tys.iter().map(|&t| param_ty_tag(t)).collect(),
        allocas: ir.allocas.clone(),
        blocks,
    }
}

fn strategy_label(strategy: &EquivStrategy) -> &'static str {
    match strategy {
        EquivStrategy::AcyclicPure { .. } => "AcyclicPure",
        EquivStrategy::LicmHoist(_) => "LicmHoist",
        EquivStrategy::LoopUnroll { .. } => "LoopUnroll",
        EquivStrategy::CalleeInline { .. } => "CalleeInline",
        EquivStrategy::LockstepLoop { .. } => "LockstepLoop",
        EquivStrategy::StructuralMProg { .. } => "StructuralMProg",
    }
}

/// Group structurally isomorphic lifted atoms into monomorphized clone clusters wave-by-wave,
/// marking deduplicated members with `node.clone_of = Some(canonical)` and validating pairs
/// against [`equiv_emit::analyze_equiv_pair`].
pub fn cluster_monomorphized_clones(
    nodes: &mut BTreeMap<String, FnPlanNode>,
    waves: &[SccWave],
    lifted: &BTreeMap<String, LiftedAtomArtifact>,
    code_atoms: &[ParsedCodeAtom],
    export_map: &BTreeMap<String, String>,
) -> Vec<CloneCluster> {
    let lookup = AtomLookup::new(code_atoms, export_map);
    let mut clusters: Vec<CloneCluster> = Vec::new();

    for wave in waves {
        // Bucket by deterministic 64-bit fingerprint, then verify exact `CanonIr` equality.
        let mut buckets: BTreeMap<u64, Vec<(CanonIr, Vec<String>)>> = BTreeMap::new();
        for ident in &wave.atoms {
            let Some(art) = lifted.get(ident) else {
                continue;
            };
            let canon = canonicalize_ir(ident, &art.ir, &art.mach, &lookup, nodes);
            let fp = canon.fingerprint();
            let entry = buckets.entry(fp).or_default();
            if let Some((_, group)) = entry.iter_mut().find(|(existing, _)| *existing == canon) {
                group.push(ident.clone());
            } else {
                entry.push((canon, vec![ident.clone()]));
            }
        }

        for (fp, groups) in buckets {
            for (_, mut group) in groups {
                if group.len() < 2 {
                    continue;
                }
                group.sort_by(|a, b| {
                    let wa = nodes[a].wave;
                    let wb = nodes[b].wave;
                    wa.cmp(&wb).then_with(|| a.cmp(b))
                });
                let canonical = group[0].clone();
                let canon_art = &lifted[&canonical];
                let canonicalize_meta_sigs =
                    |mut meta: EquivFnMeta| -> EquivFnMeta {
                        for sig in &mut meta.sym_sigs {
                            if let Some(atom_id) = lookup.resolve_target(&sig.target)
                                && let Some(node) = nodes.get(&atom_id)
                            {
                                let canon_callee =
                                    node.clone_of.clone().unwrap_or_else(|| atom_id.clone());
                                sig.target = TargetRef::Sym {
                                    name: canon_callee,
                                    weak: false,
                                };
                            }
                        }
                        meta
                    };
                let canon_meta = canonicalize_meta_sigs(EquivFnMeta::from_lifted(
                    &canonical,
                    format!("{}Atom", canonical),
                    &canon_art.mach,
                    &canon_art.hints,
                    &canon_art.ir,
                ));

                let mut valid_members = Vec::new();
                let mut chosen_strategy: Option<String> = None;
                for member in group.into_iter().skip(1) {
                    let mem_art = &lifted[&member];
                    let mem_meta = canonicalize_meta_sigs(EquivFnMeta::from_lifted(
                        &member,
                        format!("{}Atom", member),
                        &mem_art.mach,
                        &mem_art.hints,
                        &mem_art.ir,
                    ));
                    if let Ok(analysis) = equiv_emit::analyze_equiv_pair(
                        &canon_art.ir,
                        &canon_meta,
                        &mem_art.ir,
                        &mem_meta,
                    ) {
                        if matches!(analysis.strategy, EquivStrategy::CalleeInline { .. }) {
                            continue;
                        }
                        if chosen_strategy.is_none() {
                            chosen_strategy = Some(strategy_label(&analysis.strategy).to_string());
                        }
                        valid_members.push(member);
                    }
                }

                if valid_members.is_empty() {
                    continue;
                }
                valid_members.sort();
                for m in &valid_members {
                    if let Some(node) = nodes.get_mut(m) {
                        node.clone_of = Some(canonical.clone());
                    }
                }
                let cnode = &nodes[&canonical];
                clusters.push(CloneCluster {
                    canonical,
                    members: valid_members,
                    arg_count: cnode.arg_count,
                    ret_count: cnode.ret_count,
                    insn_count: cnode.insn_count,
                    strategy_label: chosen_strategy
                        .unwrap_or_else(|| "StructuralMProg".to_string()),
                    fingerprint: fp,
                });
            }
        }
    }

    clusters.sort_by(|a, b| a.canonical.cmp(&b.canonical));
    clusters
}

// ============================================================================
// Whole-Crate Planning Entry Point
// ============================================================================

/// Build a whole-crate verification plan from a parsed `*Atoms.lean` file:
/// 1. Pre-lift call-graph reachability pruning from `opts.roots` (if non-empty),
/// 2. Batch lifting of every reachable atom,
/// 3. Deterministic iterative Tarjan SCC condensation into topological waves,
/// 4. Bottom-up interprocedural RO/RW/struct/stack-depth summary inference, and
/// 5. Monomorphized clone clustering validated against `equiv_emit`.
pub fn build_crate_plan(parsed: &ParsedFile, opts: &PlanOptions<'_>) -> Result<CratePlan> {
    build_crate_plan_with_dwarf_object(parsed, opts, None)
}

/// Convenience wrapper loading `opts.atoms_path` from disk before running [`build_crate_plan`].
pub fn plan_atoms_file(opts: &PlanOptions<'_>) -> Result<CratePlan> {
    let parsed = ParsedFile::from_file(opts.atoms_path)?;
    build_crate_plan(&parsed, opts)
}

/// Variant of [`build_crate_plan`] that also extracts per-function DWARF parameter names and
/// struct layouts from a loaded [`DwarfObject`].
pub fn build_crate_plan_with_dwarf_object(
    parsed: &ParsedFile,
    opts: &PlanOptions<'_>,
    dwarf_obj: Option<&DwarfObject>,
) -> Result<CratePlan> {
    let lookup = AtomLookup::new(&parsed.code_atoms, &parsed.export_map);
    let total_atoms = parsed.code_atoms.len();

    // Reverse index: atom_ident -> sorted exported symbol names.
    let mut exported_syms_by_atom: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (sym, ident) in &parsed.export_map {
        exported_syms_by_atom
            .entry(ident.clone())
            .or_default()
            .push(sym.clone());
    }
    for syms in exported_syms_by_atom.values_mut() {
        syms.sort();
        syms.dedup();
    }

    // 1. Pre-lift raw direct call-edge extraction for fast reachability pruning.
    let mut raw_adj: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for atom in &parsed.code_atoms {
        let mut callees: BTreeSet<String> = BTreeSet::new();
        for r in &atom.relocs {
            if !matches!(r.kind, RelocKind::Call26 | RelocKind::Jump26) {
                continue;
            }
            let Some(target) = &r.target else { continue };
            if fn_lift::is_noreturn_target(target) {
                continue;
            }
            if let Some(callee_ident) = lookup.resolve_target(target) {
                callees.insert(callee_ident);
            }
        }
        raw_adj.insert(atom.ident.clone(), callees.into_iter().collect());
    }

    let (reachable, pruned_atoms): (BTreeSet<String>, Vec<String>) = if opts.roots.is_empty() {
        let all: BTreeSet<String> = parsed.code_atoms.iter().map(|a| a.ident.clone()).collect();
        (all, Vec::new())
    } else {
        let mut queue: VecDeque<String> = VecDeque::new();
        let mut seen: BTreeSet<String> = BTreeSet::new();
        for root in opts.roots {
            let found = find_atom_with_exports(&parsed.code_atoms, &parsed.export_map, root)
                .with_context(|| format!("failed to resolve --roots entry `{}`", root))?;
            if seen.insert(found.ident.clone()) {
                queue.push_back(found.ident.clone());
            }
        }
        while let Some(cur) = queue.pop_front() {
            if let Some(nexts) = raw_adj.get(&cur) {
                for nxt in nexts {
                    if seen.insert(nxt.clone()) {
                        queue.push_back(nxt.clone());
                    }
                }
            }
        }
        let mut pruned: Vec<String> = parsed
            .code_atoms
            .iter()
            .filter(|a| !seen.contains(&a.ident))
            .map(|a| a.ident.clone())
            .collect();
        pruned.sort();
        (seen, pruned)
    };

    // 2. Collect shared structs from global `dwarf_hints` and optional `DwarfObject`.
    let mut shared_struct_set: BTreeSet<String> = BTreeSet::new();
    if let Some(dh) = opts.dwarf_hints {
        for (sname, sh) in &dh.structs {
            if sh.has_scalar_lens_field() {
                shared_struct_set.insert(sname.clone());
            }
        }
        for sname in dh.param_structs.values() {
            shared_struct_set.insert(sname.clone());
        }
    }
    if let Some(obj) = dwarf_obj {
        for layout in obj.layouts.values() {
            if layout.kind == "union" {
                continue;
            }
            if let Some(sh) = dwarf_hints::dwarf_layout_to_struct_hint(layout, &obj.layouts) {
                if sh.has_scalar_lens_field() {
                    shared_struct_set.insert(sh.name);
                }
            }
        }
    }

    // 3. Batch-lift every reachable atom.
    let empty_dwarf = DwarfIndex::default();
    let dwarf_idx = opts.dwarf_index.unwrap_or(&empty_dwarf);
    let empty_oracle = OracleIndex::default();
    let oracle_idx = opts.oracle_index.unwrap_or(&empty_oracle);
    let mut nodes: BTreeMap<String, FnPlanNode> = BTreeMap::new();
    let mut lifted_artifacts: BTreeMap<String, LiftedAtomArtifact> = BTreeMap::new();
    let mut lifted_atoms = 0usize;
    let mut unlifted_atoms = 0usize;

    for atom in &parsed.code_atoms {
        if !reachable.contains(&atom.ident) {
            continue;
        }
        let exported_syms = exported_syms_by_atom
            .get(&atom.ident)
            .cloned()
            .unwrap_or_default();
        let cands = candidate_names_for_atom(atom, &exported_syms);
        let cand_refs: Vec<&str> = cands.iter().map(String::as_str).collect();

        // Resolve per-function DWARF hints if a `DwarfObject` was supplied.
        let per_fn_hints =
            dwarf_obj.map(|obj| dwarf_hints::hints_from_dwarf_object(obj, &cand_refs, &[]));
        let mut param_struct_map: BTreeMap<usize, String> = BTreeMap::new();
        if let Some(global_dh) = opts.dwarf_hints {
            for (&idx, sname) in &global_dh.param_structs {
                param_struct_map.insert(idx, sname.clone());
            }
        }
        if let Some(ref fdh) = per_fn_hints {
            for (&idx, sname) in &fdh.param_structs {
                param_struct_map.insert(idx, sname.clone());
                shared_struct_set.insert(sname.clone());
            }
        }

        let bytes = match atom.load_bytes(&parsed.lean_dir) {
            Ok(bs) => bs,
            Err(e) => {
                unlifted_atoms += 1;
                let callees = extract_raw_callees(atom, &lookup, &reachable);
                let has_calls = !callees.is_empty();
                nodes.insert(
                    atom.ident.clone(),
                    FnPlanNode {
                        atom_ident: atom.ident.clone(),
                        debug_name: atom.debug_name.clone(),
                        exported_syms,
                        insn_count: 0,
                        frame_size: 0,
                        max_callee_stack: 0,
                        has_recursive_stack: false,
                        arg_count: 0,
                        ret_count: 0,
                        arg_regs: Vec::new(),
                        ret_regs: Vec::new(),
                        effect: FnEffectClass::Unlifted(shorten_error(&e.to_string())),
                        has_allocas: false,
                        has_calls,
                        has_loops: false,
                        params: Vec::new(),
                        disjoint_rw_pairs: Vec::new(),
                        callees,
                        scc_id: 0,
                        wave: 0,
                        clone_of: None,
                    },
                );
                continue;
            }
        };
        let insn_count = bytes.len() / 4;

        match try_lift_atom(
            atom,
            &bytes,
            parsed,
            dwarf_idx,
            oracle_idx,
            opts.max_block_insns,
        ) {
            Ok(outcome) => {
                lifted_atoms += 1;
                let matched_oracle = oracle_idx.lookup_fn(&cand_refs);
                let mut oracle_param_kinds: BTreeMap<usize, ParamKind> = BTreeMap::new();
                let (effect, has_allocas, has_calls, has_loops) =
                    classify_ir_properties(&atom.ident, &outcome.ir);
                let callees =
                    extract_lifted_callees(&outcome.ir, &outcome.mach, &lookup, &reachable);
                let arg_count = outcome.ir.params.len();
                let ret_count = outcome.ir.ret_tys.len();
                let arg_regs: Vec<String> = (0..arg_count)
                    .map(|i| {
                        outcome
                            .entry_args
                            .get(i)
                            .map(|r| format!("x{}", r))
                            .unwrap_or_else(|| format!("x{}", i))
                    })
                    .collect();
                let ret_regs: Vec<String> = (0..ret_count)
                    .map(|i| {
                        outcome
                            .ret_regs
                            .get(i)
                            .map(|r| format!("x{}", r))
                            .unwrap_or_else(|| format!("x{}", i))
                    })
                    .collect();

                let mut params = Vec::with_capacity(arg_count);
                for i in 0..arg_count {
                    let reg_idx = outcome.entry_args.get(i).copied().unwrap_or(i as u8);
                    if let Some(ll_fn) = matched_oracle {
                        if let Some(kind) = ll_fn.param_kind_for_reg(reg_idx) {
                            oracle_param_kinds.insert(i, kind.clone());
                        }
                    }
                    let name = per_fn_hints
                        .as_ref()
                        .and_then(|h| h.param_names.get(i))
                        .filter(|s| !s.is_empty())
                        .cloned()
                        .or_else(|| {
                            outcome.matched_dwarf.as_ref().and_then(|d| {
                                d.arg_names
                                    .iter()
                                    .find(|(r, _)| *r == reg_idx)
                                    .map(|(_, n)| n.clone())
                            })
                        })
                        .or_else(|| {
                            matched_oracle.and_then(|ll_fn| {
                                ll_fn.param_for_reg(reg_idx).and_then(|p| {
                                    p.name.as_ref().filter(|n| {
                                        !n.is_empty() && !n.chars().all(|c| c.is_ascii_digit())
                                    })
                                })
                                .cloned()
                            })
                        })
                        .or_else(|| {
                            opts.dwarf_hints
                                .and_then(|h| h.param_names.get(i))
                                .filter(|s| !s.is_empty())
                                .cloned()
                        });
                    params.push(ParamSummary {
                        index: i,
                        name,
                        access: ParamAccessMode::Scalar,
                    });
                }

                let frame_size = outcome.hints.layout.frame_size;
                nodes.insert(
                    atom.ident.clone(),
                    FnPlanNode {
                        atom_ident: atom.ident.clone(),
                        debug_name: atom.debug_name.clone(),
                        exported_syms,
                        insn_count,
                        frame_size,
                        max_callee_stack: 0,
                        has_recursive_stack: false,
                        arg_count,
                        ret_count,
                        arg_regs,
                        ret_regs,
                        effect,
                        has_allocas,
                        has_calls,
                        has_loops,
                        params,
                        disjoint_rw_pairs: Vec::new(),
                        callees,
                        scc_id: 0,
                        wave: 0,
                        clone_of: None,
                    },
                );
                lifted_artifacts.insert(
                    atom.ident.clone(),
                    LiftedAtomArtifact {
                        mach: outcome.mach,
                        hints: outcome.hints,
                        ir: outcome.ir,
                        dwarf_param_structs: param_struct_map,
                        oracle_param_kinds,
                    },
                );
            }
            Err(e) => {
                unlifted_atoms += 1;
                let callees = extract_raw_callees(atom, &lookup, &reachable);
                let has_calls = !callees.is_empty();
                nodes.insert(
                    atom.ident.clone(),
                    FnPlanNode {
                        atom_ident: atom.ident.clone(),
                        debug_name: atom.debug_name.clone(),
                        exported_syms,
                        insn_count,
                        frame_size: 0,
                        max_callee_stack: 0,
                        has_recursive_stack: false,
                        arg_count: 0,
                        ret_count: 0,
                        arg_regs: Vec::new(),
                        ret_regs: Vec::new(),
                        effect: FnEffectClass::Unlifted(shorten_error(&e.to_string())),
                        has_allocas: false,
                        has_calls,
                        has_loops: false,
                        params: Vec::new(),
                        disjoint_rw_pairs: Vec::new(),
                        callees,
                        scc_id: 0,
                        wave: 0,
                        clone_of: None,
                    },
                );
            }
        }
    }

    // 4. Tarjan SCC condensation into deterministic topological waves.
    let waves = assign_scc_waves(&mut nodes);

    // 5. Bottom-up interprocedural pointer-access, struct, disjointness, & stack inference.
    infer_interproc_summaries(
        &mut nodes,
        &waves,
        &lifted_artifacts,
        &parsed.code_atoms,
        &parsed.export_map,
    );

    // 6. Monomorphized clone clustering validated against `equiv_emit`.
    let clone_clusters = cluster_monomorphized_clones(
        &mut nodes,
        &waves,
        &lifted_artifacts,
        &parsed.code_atoms,
        &parsed.export_map,
    );
    let deduplicated_clones: usize = clone_clusters.iter().map(|c| c.members.len()).sum();

    // 7. Parametric generic monomorphization family grouping (non-clone instantiations sharing
    //    a base generic stem via LLVM/MIR oracle, demangled name, or Rust mangling).
    let generic_families = cluster_generic_families(
        &nodes,
        &parsed.code_atoms,
        &parsed.export_map,
        opts.oracle_index,
    );

    Ok(CratePlan {
        atoms_path: opts.atoms_path.display().to_string(),
        total_atoms,
        reachable_atoms: nodes.len(),
        pruned_atoms,
        lifted_atoms,
        unlifted_atoms,
        nodes,
        waves,
        clone_clusters,
        deduplicated_clones,
        generic_families,
        shared_structs: shared_struct_set.into_iter().collect(),
    })
}

/// Strip balanced `<...>` generic argument lists (including `::<...>`) and trailing Rust
/// `::h<16hex>` disambiguator hashes from a demangled function path.
fn strip_generic_args(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    let chars: Vec<char> = raw.chars().collect();
    let mut i = 0usize;
    let mut depth = 0usize;
    while i < chars.len() {
        if depth == 0 && i + 2 < chars.len() && chars[i] == ':' && chars[i + 1] == ':' && chars[i + 2] == '<' {
            depth = 1;
            i += 3;
            continue;
        }
        match chars[i] {
            '<' => {
                depth += 1;
                i += 1;
            }
            '>' if depth > 0 => {
                depth -= 1;
                i += 1;
            }
            c if depth == 0 => {
                out.push(c);
                i += 1;
            }
            _ => {
                i += 1;
            }
        }
    }
    let trimmed = out.trim();
    if let Some((prefix, hash)) = trimmed.rsplit_once("::h") {
        if hash.len() == 16 && hash.chars().all(|c| c.is_ascii_hexdigit()) {
            return prefix.to_string();
        }
    }
    trimmed.to_string()
}

/// Strip ELF `.text.` section prefixes emitted in `CodeAtom.debugName` (e.g. `.text._RINv...`,
/// `.text.unlikely._ZN...`).
fn strip_text_section_prefix(s: &str) -> &str {
    for pfx in [
        ".text.unlikely.",
        ".text.hot.",
        ".text.cold.",
        ".text.startup.",
        ".text.exit.",
        ".text.",
    ] {
        if let Some(rest) = s.strip_prefix(pfx) {
            return rest;
        }
    }
    s
}

/// Extract a canonical generic function stem `(stem, source)` for a single atom from:
/// 1. LLVM/MIR compiler oracle (`MirFunction.raw_path`),
/// 2. Demangled `debug_name` / export names containing `<...>` generic arguments,
/// 3. Rust v0 (`_RI...`), Rust legacy (`_ZN...17h<hex>E`), or C++ Itanium (`_Z...`) mangled
///    generic/template symbols demangled via `rust_obj2lean`.
fn extract_generic_stem(
    atom: &ParsedCodeAtom,
    export_names: &[String],
    oracle_index: Option<&OracleIndex>,
) -> Option<(String, &'static str)> {
    let clean_dn = strip_text_section_prefix(atom.debug_name.as_str());
    // 1. Prefer MIR generic path from compiler oracle sidecar when available.
    if let Some(oracle) = oracle_index {
        let mut cands: Vec<&str> = Vec::new();
        if !clean_dn.is_empty() {
            cands.push(clean_dn);
        }
        for exp in export_names {
            cands.push(exp.as_str());
        }
        cands.push(atom.ident.as_str());
        for cand in cands {
            if let Some(mir_fn) = oracle.lookup_mir(cand) {
                let stem = strip_generic_args(&mir_fn.raw_path);
                if !stem.is_empty() {
                    return Some((stem, "llvm-oracle"));
                }
            }
        }
    }

    // 2. Demangled debug name or export name containing generic angle brackets `<...>`.
    if !clean_dn.is_empty() && clean_dn.contains('<') && clean_dn.contains('>') {
        let stem = strip_generic_args(clean_dn);
        if !stem.is_empty() && stem != clean_dn {
            return Some((stem, "demangled-stem"));
        }
    }
    for exp in export_names {
        let ce = strip_text_section_prefix(exp);
        if ce.contains('<') && ce.contains('>') {
            let stem = strip_generic_args(ce);
            if !stem.is_empty() && stem != ce {
                return Some((stem, "demangled-stem"));
            }
        }
    }

    // 3. Rust v0 (`_RI...`), Rust legacy (`_ZN...17h<16hex>E`), or C++ Itanium templates (`_Z...`).
    let mut mangled_cands: Vec<&str> = export_names
        .iter()
        .map(|s| strip_text_section_prefix(s.as_str()))
        .collect();
    if !clean_dn.is_empty() {
        mangled_cands.push(clean_dn);
    }
    for sym in mangled_cands {
        if sym.starts_with("_RI") {
            let demangled = rust_obj2lean::trusted_extractor::demangle_rust_symbol(sym);
            if demangled != sym {
                let stem = strip_generic_args(&demangled);
                if !stem.is_empty() {
                    return Some((stem, "rust-v0"));
                }
            }
        }
        if sym.starts_with("_ZN") {
            let demangled = rust_obj2lean::trusted_extractor::demangle_rust_symbol(sym);
            let is_rust_legacy_hashed = sym.ends_with('E')
                && sym.len() >= 20
                && sym[sym.len() - 20..sym.len() - 1].starts_with("17h")
                && sym[sym.len() - 17..sym.len() - 1]
                    .chars()
                    .all(|c| c.is_ascii_hexdigit());
            if demangled != sym && (is_rust_legacy_hashed || demangled.contains('<')) {
                let stem = strip_generic_args(&demangled);
                if !stem.is_empty() {
                    return Some((stem, "rust-legacy"));
                }
            }
        }
        if let Some(cpp_short) =
            rust_obj2lean::untrusted_atoms::cxx_demangle::demangle_cpp_short(sym)
        {
            if cpp_short.contains('<') && cpp_short.contains('>') {
                let stem = strip_generic_args(&cpp_short);
                if !stem.is_empty() && stem != cpp_short {
                    return Some((stem, "cpp-template"));
                }
            }
        }
    }

    None
}

/// Group lifted, non-`clone_of` atoms that share a generic function stem into parametric
/// [`GenericFamily`] entries (for `ProofLib.VDec.Transfer.MonoReuse` proof sharing).
pub fn cluster_generic_families(
    nodes: &BTreeMap<String, FnPlanNode>,
    code_atoms: &[ParsedCodeAtom],
    export_map: &BTreeMap<String, String>,
    oracle_index: Option<&OracleIndex>,
) -> Vec<GenericFamily> {
    let mut exports_by_ident: BTreeMap<&str, Vec<String>> = BTreeMap::new();
    for (exp, ident) in export_map {
        exports_by_ident
            .entry(ident.as_str())
            .or_default()
            .push(exp.clone());
    }
    for v in exports_by_ident.values_mut() {
        v.sort();
    }

    let atom_by_ident: BTreeMap<&str, &ParsedCodeAtom> = code_atoms
        .iter()
        .map(|a| (a.ident.as_str(), a))
        .collect();

    let mut groups: BTreeMap<String, (&'static str, Vec<String>)> = BTreeMap::new();
    for (ident, node) in nodes {
        if !node.effect.is_lifted() || node.clone_of.is_some() {
            continue;
        }
        let Some(&atom) = atom_by_ident.get(ident.as_str()) else {
            continue;
        };
        let exps = exports_by_ident
            .get(ident.as_str())
            .map(Vec::as_slice)
            .unwrap_or(&[]);
        if let Some((stem, source)) = extract_generic_stem(atom, exps, oracle_index) {
            let entry = groups.entry(stem).or_insert_with(|| (source, Vec::new()));
            entry.1.push(ident.clone());
        }
    }

    let mut families = Vec::new();
    for (stem, (source, mut idents)) in groups {
        if idents.len() < 2 {
            continue;
        }
        idents.sort_by(|a, b| {
            let na = &nodes[a];
            let nb = &nodes[b];
            na.wave
                .cmp(&nb.wave)
                .then_with(|| na.insn_count.cmp(&nb.insn_count))
                .then_with(|| a.cmp(b))
        });
        let min_insns = idents
            .iter()
            .map(|id| nodes[id].insn_count)
            .min()
            .unwrap_or(0);
        let max_insns = idents
            .iter()
            .map(|id| nodes[id].insn_count)
            .max()
            .unwrap_or(0);
        let canonical = idents.remove(0);
        families.push(GenericFamily {
            stem,
            canonical,
            members: idents,
            source: source.to_string(),
            min_insns,
            max_insns,
        });
    }
    families
}

fn shorten_error(msg: &str) -> String {
    let first = msg.lines().next().unwrap_or(msg).trim();
    if first.len() > 140 {
        format!("{}...", &first[..137])
    } else {
        first.to_string()
    }
}

// ============================================================================
// Output Formatters (Markdown, JSON, Planned `decompile.toml`)
// ============================================================================

fn format_params_cell(node: &FnPlanNode) -> String {
    if node.params.is_empty() {
        return "—".to_string();
    }
    let parts: Vec<String> = node
        .params
        .iter()
        .map(|p| {
            let reg = node
                .arg_regs
                .get(p.index)
                .map(String::as_str)
                .unwrap_or("x?");
            let ty = p.access.display_compact();
            match &p.name {
                Some(nm) if !nm.is_empty() => format!("{} ({}): {}", reg, nm, ty),
                _ => format!("{}: {}", reg, ty),
            }
        })
        .collect();
    parts.join(", ")
}

fn format_callees_cell(node: &FnPlanNode) -> String {
    if node.callees.is_empty() {
        return "—".to_string();
    }
    let parts: Vec<String> = node
        .callees
        .iter()
        .map(|c| {
            let base = c.target_atom.as_deref().unwrap_or(c.sym.as_str());
            if c.is_tail {
                format!("`{}` (tail)", base)
            } else {
                format!("`{}`", base)
            }
        })
        .collect();
    parts.join(", ")
}

/// Format a [`CratePlan`] as a concise Markdown summary with crate stats, topological wave
/// schedule, interprocedural parameter summaries, and monomorphized clone clusters.
pub fn format_plan_markdown(plan: &CratePlan) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "# Whole-Crate Verification Plan\n");
    let _ = writeln!(out, "## Crate Summary\n");
    let _ = writeln!(out, "| Metric | Value |");
    let _ = writeln!(out, "| --- | --- |");
    let _ = writeln!(out, "| Atoms | `{}` |", plan.atoms_path);
    let _ = writeln!(out, "| Total Atoms | `{}` |", plan.total_atoms);
    let _ = writeln!(out, "| Reachable Atoms | `{}` |", plan.reachable_atoms);
    let _ = writeln!(out, "| Pruned Atoms | `{}` |", plan.pruned_atoms.len());
    let _ = writeln!(out, "| Lifted Atoms | `{}` |", plan.lifted_atoms);
    let _ = writeln!(out, "| Unlifted Atoms | `{}` |", plan.unlifted_atoms);
    let _ = writeln!(out, "| Topological Waves | `{}` |", plan.waves.len());
    let _ = writeln!(
        out,
        "| Clone Clusters | `{}` (`{}` proofs deduplicated via `VDec-TV`) |",
        plan.clone_clusters.len(),
        plan.deduplicated_clones
    );
    if !plan.generic_families.is_empty() {
        let extra_insts: usize = plan.generic_families.iter().map(|f| f.members.len()).sum();
        let _ = writeln!(
            out,
            "| Generic Families | `{}` (`{}` sibling instantiations for `MonoReuse`) |",
            plan.generic_families.len(),
            extra_insts
        );
    }
    if !plan.shared_structs.is_empty() {
        let _ = writeln!(
            out,
            "| Shared Structs | `{}` ({}) |",
            plan.shared_structs.len(),
            plan.shared_structs
                .iter()
                .map(|s| format!("`{}`", s))
                .collect::<Vec<_>>()
                .join(", ")
        );
    }

    let _ = writeln!(out, "\n## Topological Wave Schedule\n");
    let _ = writeln!(
        out,
        "| Wave | SCC | Atom | Insns | Effect | Stack (Frame / Callee) | Params | Callees | Clone Of |"
    );
    let _ = writeln!(out, "| ---: | ---: | --- | ---: | --- | --- | --- | --- | --- |");

    for w in &plan.waves {
        let wave_label = if w.has_mutual_recursion {
            format!("{} (rec)", w.wave)
        } else {
            w.wave.to_string()
        };
        for ident in &w.atoms {
            let Some(node) = plan.nodes.get(ident) else {
                continue;
            };
            let stack_cell = format!("{}B / {}B", node.frame_size, node.max_callee_stack);
            let mut params_cell = format_params_cell(node);
            if !node.disjoint_rw_pairs.is_empty() {
                let pairs: Vec<String> = node
                    .disjoint_rw_pairs
                    .iter()
                    .map(|(i, j)| format!("({},{})", i, j))
                    .collect();
                let _ = write!(params_cell, " [disj: {}]", pairs.join(" "));
            }
            let clone_cell = match &node.clone_of {
                Some(c) => format!("`{}`", c),
                None => "—".to_string(),
            };
            let _ = writeln!(
                out,
                "| {} | {} | `{}` | {} | `{}` | {} | {} | {} | {} |",
                wave_label,
                node.scc_id,
                node.atom_ident,
                node.insn_count,
                node.effect.label(),
                stack_cell,
                params_cell,
                format_callees_cell(node),
                clone_cell
            );
        }
    }

    if !plan.clone_clusters.is_empty() {
        let _ = writeln!(out, "\n## Monomorphized Clone Clusters\n");
        let _ = writeln!(
            out,
            "| Canonical | Deduplicated Clones | Args/Rets | Insns | Strategy | Fingerprint |"
        );
        let _ = writeln!(out, "| --- | --- | --- | ---: | --- | --- |");
        for c in &plan.clone_clusters {
            let members = c
                .members
                .iter()
                .map(|m| format!("`{}`", m))
                .collect::<Vec<_>>()
                .join(", ");
            let _ = writeln!(
                out,
                "| `{}` | {} | {}/{} | {} | `{}` | `0x{:016x}` |",
                c.canonical,
                members,
                c.arg_count,
                c.ret_count,
                c.insn_count,
                c.strategy_label,
                c.fingerprint
            );
        }
    }

    if !plan.generic_families.is_empty() {
        let _ = writeln!(out, "\n## Parametric Generic Monomorphization Families\n");
        let _ = writeln!(
            out,
            "| Generic Stem | Canonical | Sibling Instantiations | Insns Range | Source |"
        );
        let _ = writeln!(out, "| --- | --- | --- | --- | --- |");
        for f in &plan.generic_families {
            let members = f
                .members
                .iter()
                .map(|m| format!("`{}`", m))
                .collect::<Vec<_>>()
                .join(", ");
            let _ = writeln!(
                out,
                "| `{}` | `{}` | {} | {}–{} | `{}` |",
                f.stem, f.canonical, members, f.min_insns, f.max_insns, f.source
            );
        }
    }

    if !plan.pruned_atoms.is_empty() {
        let _ = writeln!(
            out,
            "\n## Pruned Unreachable Atoms ({})\n",
            plan.pruned_atoms.len()
        );
        let listed = plan
            .pruned_atoms
            .iter()
            .map(|a| format!("`{}`", a))
            .collect::<Vec<_>>()
            .join(", ");
        let _ = writeln!(out, "{}", listed);
    }

    out
}

/// Serialize a [`CratePlan`] as clean, deterministic pretty-printed JSON.
pub fn format_plan_json(plan: &CratePlan) -> String {
    serde_json::to_string_pretty(plan)
        .unwrap_or_else(|e| format!("{{\"error\": \"{}\"}}", e))
}

fn escape_toml_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out
}

fn default_shared_lenses_filename(atoms_path: &str) -> String {
    let p = Path::new(atoms_path);
    let stem = p
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("Crate");
    let prefix = stem.strip_suffix("Atoms").unwrap_or(stem);
    let prefix = if prefix.is_empty() { "Crate" } else { prefix };
    format!("{}Lenses.lean", prefix)
}

fn default_stem_key(atom: &str) -> String {
    let trimmed = atom.strip_suffix("Atom").unwrap_or(atom);
    let mut upper = String::new();
    let mut cap_next = true;
    for ch in trimmed.chars() {
        if ch.is_ascii_alphanumeric() {
            if cap_next {
                upper.push(ch.to_ascii_uppercase());
                cap_next = false;
            } else {
                upper.push(ch);
            }
        } else {
            cap_next = true;
        }
    }
    if upper.is_empty() {
        "Fn".to_string()
    } else {
        upper
    }
}

/// Emit a ready-to-run `decompile.toml` configuration ordered by SCC wave, with interprocedural
/// `max_callee_stack`, `emit_monadic`, `param_structs`, optional `shared_lenses`, and automatic
/// `[[equiv]]` entries for every deduplicated monomorphized clone.
pub fn emit_planned_decompile_toml(plan: &CratePlan, opts: &TomlPlanOptions<'_>) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "# Auto-generated whole-crate decompilation plan");
    let _ = writeln!(out, "base_dir = \"{}\"", escape_toml_str(opts.base_dir));
    let _ = writeln!(out, "out_dir = \"{}\"", escape_toml_str(opts.out_dir));
    let _ = writeln!(out, "atoms = \"{}\"", escape_toml_str(opts.atoms));
    let resolved_atom_import: Option<String> = opts
        .atom_import
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty())
        .or_else(|| crate::infer::infer_lean_module(Path::new(&plan.atoms_path)).ok());
    if let Some(ai) = resolved_atom_import.as_deref() {
        let _ = writeln!(out, "atom_import = \"{}\"", escape_toml_str(ai));
    }
    let _ = writeln!(out, "emit_high = {}", opts.emit_high);

    let shared_lenses: Option<String> = opts
        .shared_lenses
        .map(|s| s.to_string())
        .or_else(|| {
            if !plan.shared_structs.is_empty() {
                Some(default_shared_lenses_filename(&plan.atoms_path))
            } else {
                None
            }
        });
    if let Some(sl) = shared_lenses {
        let _ = writeln!(out, "shared_lenses = \"{}\"", escape_toml_str(&sl));
    }

    let mut monadic_equiv_atoms: BTreeSet<&str> = BTreeSet::new();
    for cluster in &plan.clone_clusters {
        if cluster.strategy_label != "AcyclicPure" {
            monadic_equiv_atoms.insert(cluster.canonical.as_str());
            for member in &cluster.members {
                monadic_equiv_atoms.insert(member.as_str());
            }
        }
    }

    let mut seen_out_files: BTreeSet<String> = BTreeSet::new();

    for wave in &plan.waves {
        let mut wave_emitted_hdr = false;
        for ident in &wave.atoms {
            let Some(node) = plan.nodes.get(ident) else {
                continue;
            };
            if !node.effect.is_lifted() {
                continue;
            }
            if !wave_emitted_hdr {
                let rec_note = if wave.has_mutual_recursion {
                    " (mutual recursion)"
                } else {
                    ""
                };
                let _ = writeln!(out, "\n# Wave {}{}", wave.wave, rec_note);
                wave_emitted_hdr = true;
            }
            let _ = writeln!(out, "[[fn]]");
            let _ = writeln!(out, "atom = \"{}\"", escape_toml_str(&node.atom_ident));
            let _ = writeln!(
                out,
                "atom_expr = \"{}Atom\"",
                escape_toml_str(&node.atom_ident)
            );
            let _ = writeln!(out, "fn_name = \"{}\"", escape_toml_str(&node.atom_ident));

            let stem = default_stem_key(&node.atom_ident);
            let default_out = if stem.ends_with("Decomp") {
                format!("{}.lean", stem)
            } else {
                format!("{}Decomp.lean", stem)
            };
            let out_file = if seen_out_files.insert(default_out.clone()) {
                default_out
            } else {
                let mut suffix = 2usize;
                loop {
                    let cand = format!("{}{}Decomp.lean", stem, suffix);
                    if seen_out_files.insert(cand.clone()) {
                        break cand;
                    }
                    suffix += 1;
                }
            };
            let _ = writeln!(out, "out = \"{}\"", escape_toml_str(&out_file));

            if node.max_callee_stack > 0 && !node.has_recursive_stack {
                let _ = writeln!(out, "max_callee_stack = {}", align16(node.max_callee_stack));
            }
            if node.effect == FnEffectClass::Monadic
                || monadic_equiv_atoms.contains(node.atom_ident.as_str())
            {
                let _ = writeln!(out, "emit_monadic = true");
            }
            let param_structs: Vec<String> = node
                .params
                .iter()
                .filter_map(|p| {
                    p.access
                        .struct_name()
                        .map(|sname| format!("{}:{}", p.index, sname))
                })
                .collect();
            if !param_structs.is_empty() {
                let quoted: Vec<String> = param_structs
                    .iter()
                    .map(|s| format!("\"{}\"", escape_toml_str(s)))
                    .collect();
                let _ = writeln!(out, "param_structs = [{}]", quoted.join(", "));
            }
        }
    }

    if !plan.clone_clusters.is_empty() {
        let _ = writeln!(
            out,
            "\n# Monomorphized clone equivalence certificates ({} proofs deduplicated)",
            plan.deduplicated_clones
        );
        for cluster in &plan.clone_clusters {
            let z3_eligible = plan.nodes.get(&cluster.canonical).is_some_and(|n| {
                matches!(n.effect, FnEffectClass::PureReg | FnEffectClass::PureRO)
            });
            for member in &cluster.members {
                let _ = writeln!(out, "[[equiv]]");
                let _ = writeln!(
                    out,
                    "src_atom = \"{}\"",
                    escape_toml_str(&cluster.canonical)
                );
                let _ = writeln!(out, "bin_atom = \"{}\"", escape_toml_str(member));
                if z3_eligible {
                    let _ = writeln!(out, "z3_check = true");
                }
            }
        }
    }

    if !plan.generic_families.is_empty() {
        let extra_insts: usize = plan.generic_families.iter().map(|f| f.members.len()).sum();
        let _ = writeln!(
            out,
            "\n# Parametric generic monomorphization families ({} families, {} sibling instantiations; reuse via ProofLib.VDec.Transfer.MonoReuse)",
            plan.generic_families.len(),
            extra_insts
        );
        for f in &plan.generic_families {
            let _ = writeln!(
                out,
                "#   {} [{}]: canonical = {}, siblings = [{}]",
                f.stem,
                f.source,
                f.canonical,
                f.members.join(", ")
            );
        }
    }

    out
}

// ============================================================================
// Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::atoms::{AtomBytesSource, ParsedReloc};
    use crate::config::{self, DecompileConfig};
    use crate::dwarf_hints::{FieldHint, StructHint};

    fn words_to_bytes(words: &[u32]) -> Vec<u8> {
        let mut bs = Vec::with_capacity(words.len() * 4);
        for &w in words {
            bs.extend_from_slice(&w.to_le_bytes());
        }
        bs
    }

    fn mk_atom(ident: &str, words: &[u32], relocs: Vec<ParsedReloc>) -> ParsedCodeAtom {
        let has_relocs = !relocs.is_empty();
        ParsedCodeAtom {
            ident: ident.to_string(),
            debug_name: format!(".text.{}", ident),
            namespace: Some("TestCrate".to_string()),
            bytes: AtomBytesSource::Inline(words_to_bytes(words)),
            relocs,
            has_relocs,
        }
    }

    fn call_reloc(offset: usize, sym: &str) -> ParsedReloc {
        ParsedReloc {
            offset,
            kind: RelocKind::Call26,
            target: Some(TargetRef::Sym {
                name: sym.to_string(),
                weak: false,
            }),
            addend: 0,
        }
    }

    #[test]
    fn tarjan_scc_waves_mutual_recursion_and_root_pruning() {
        // Graph:
        //   entry_fn -> mut_a
        //   mut_a <-> mut_b (2-node mutual recursion SCC)
        //   mut_b -> leaf_inc
        //   dead_helper (unreachable from entry_fn)
        //
        // leaf_inc(x0): add x0, x0, #1 ; ret
        let leaf_inc = mk_atom("leaf_inc", &[0x9100_0400, 0xd65f_03c0], vec![]);
        // mut_b(x0): stp x29, x30, [sp, #-16]! ; bl leaf_inc ; bl mut_a ; ldp x29, x30, [sp], #16 ; ret
        let mut_b = mk_atom(
            "mut_b",
            &[
                0xa9bf_7bfd,
                0x9400_0000,
                0x9400_0000,
                0xa8c1_7bfd,
                0xd65f_03c0,
            ],
            vec![call_reloc(4, "leaf_inc"), call_reloc(8, "mut_a")],
        );
        // mut_a(x0): stp x29, x30, [sp, #-16]! ; bl mut_b ; ldp x29, x30, [sp], #16 ; ret
        let mut_a = mk_atom(
            "mut_a",
            &[0xa9bf_7bfd, 0x9400_0000, 0xa8c1_7bfd, 0xd65f_03c0],
            vec![call_reloc(4, "mut_b")],
        );
        // entry_fn(x0): stp x29, x30, [sp, #-16]! ; bl mut_a ; ldp x29, x30, [sp], #16 ; ret
        let entry_fn = mk_atom(
            "entry_fn",
            &[0xa9bf_7bfd, 0x9400_0000, 0xa8c1_7bfd, 0xd65f_03c0],
            vec![call_reloc(4, "mut_a")],
        );
        // dead_helper(x0): add x0, x0, #7 ; ret
        let dead_helper = mk_atom("dead_helper", &[0x9100_1c00, 0xd65f_03c0], vec![]);

        let mut exports = BTreeMap::new();
        for name in ["leaf_inc", "mut_a", "mut_b", "entry_fn", "dead_helper"] {
            exports.insert(name.to_string(), name.to_string());
        }
        let parsed = ParsedFile::from_parts(
            vec![entry_fn, mut_a, mut_b, leaf_inc, dead_helper],
            exports,
            RodataStore::default(),
            PathBuf::from("."),
        );

        let roots = vec!["entry_fn".to_string()];
        let opts = PlanOptions {
            atoms_path: Path::new("Generated/TestCrateAtoms.lean"),
            roots: &roots,
            dwarf_hints: None,
            dwarf_index: None,
            oracle_index: None,
            max_block_insns: 64,
        };
        let plan = build_crate_plan(&parsed, &opts).expect("plan should build");

        assert_eq!(plan.total_atoms, 5);
        assert_eq!(plan.reachable_atoms, 4);
        assert_eq!(plan.pruned_atoms, vec!["dead_helper".to_string()]);
        assert_eq!(plan.lifted_atoms, 4);
        assert_eq!(plan.unlifted_atoms, 0);
        assert_eq!(plan.waves.len(), 3);

        // Wave 0: leaf_inc
        assert_eq!(plan.waves[0].wave, 0);
        assert_eq!(plan.waves[0].atoms, vec!["leaf_inc".to_string()]);
        assert!(!plan.waves[0].has_mutual_recursion);

        // Wave 1: {mut_a, mut_b} in one mutually recursive SCC
        assert_eq!(plan.waves[1].wave, 1);
        assert_eq!(
            plan.waves[1].atoms,
            vec!["mut_a".to_string(), "mut_b".to_string()]
        );
        assert!(plan.waves[1].has_mutual_recursion);
        assert_eq!(plan.nodes["mut_a"].scc_id, plan.nodes["mut_b"].scc_id);

        // Wave 2: entry_fn
        assert_eq!(plan.waves[2].wave, 2);
        assert_eq!(plan.waves[2].atoms, vec!["entry_fn".to_string()]);
        assert!(!plan.waves[2].has_mutual_recursion);

        // Markdown & JSON output smoke check.
        let md = format_plan_markdown(&plan);
        assert!(md.contains("1 (rec)"));
        assert!(md.contains("dead_helper"));
        let json = format_plan_json(&plan);
        let val: serde_json::Value = serde_json::from_str(&json).expect("valid JSON");
        assert_eq!(val["reachable_atoms"], 4);
        assert_eq!(val["pruned_atoms"][0], "dead_helper");
    }

    #[test]
    fn interproc_pointer_struct_disjoint_and_stack_propagation_3_levels() {
        // 3-level call chain:
        //   top(x0: &mut Widget, x1: &ro u64, x2: u64)  frame=32
        //     -> mid(x0, x1, x2)                        frame=16
        //          -> leaf_write(x0, x1, x2)            frame=16
        //               ldr x3, [x1]
        //               add x3, x3, x2
        //               str x3, [x0]
        //               ret
        let leaf_write = mk_atom(
            "leaf_write",
            &[
                0xa9bf_7bfd, // stp x29, x30, [sp, #-16]!
                0xf940_0023, // ldr x3, [x1]
                0x8b02_0063, // add x3, x3, x2
                0xf900_0003, // str x3, [x0]
                0xa8c1_7bfd, // ldp x29, x30, [sp], #16
                0xd65f_03c0, // ret
            ],
            vec![],
        );
        let mid = mk_atom(
            "mid",
            &[
                0xa9bf_7bfd, // stp x29, x30, [sp, #-16]!
                0x9400_0000, // bl leaf_write
                0xa8c1_7bfd, // ldp x29, x30, [sp], #16
                0xd65f_03c0, // ret
            ],
            vec![call_reloc(4, "leaf_write")],
        );
        let top = mk_atom(
            "top",
            &[
                0xa9be_7bfd, // stp x29, x30, [sp, #-32]!
                0x9400_0000, // bl mid
                0xa8c2_7bfd, // ldp x29, x30, [sp], #32
                0xd65f_03c0, // ret
            ],
            vec![call_reloc(4, "mid")],
        );

        let mut exports = BTreeMap::new();
        for name in ["leaf_write", "mid", "top"] {
            exports.insert(name.to_string(), name.to_string());
        }
        let parsed = ParsedFile::from_parts(
            vec![top, mid, leaf_write],
            exports,
            RodataStore::default(),
            PathBuf::from("."),
        );

        // Provide a DWARF struct hint mapping parameter 0 to `Widget`.
        let mut dh = DwarfHints::default();
        dh.param_names = vec!["dst".to_string(), "src".to_string(), "delta".to_string()];
        dh.structs.insert(
            "Widget".to_string(),
            StructHint {
                name: "Widget".to_string(),
                size: 16,
                fields: vec![
                    FieldHint {
                        name: "val".to_string(),
                        offset: 0,
                        size: 8,
                    },
                    FieldHint {
                        name: "tag".to_string(),
                        offset: 8,
                        size: 8,
                    },
                ],
            },
        );
        dh.param_structs.insert(0, "Widget".to_string());

        let opts = PlanOptions {
            atoms_path: Path::new("Generated/WidgetAtoms.lean"),
            roots: &[],
            dwarf_hints: Some(&dh),
            dwarf_index: None,
            oracle_index: None,
            max_block_insns: 64,
        };
        let plan = build_crate_plan(&parsed, &opts).expect("plan should succeed");

        assert_eq!(plan.shared_structs, vec!["Widget".to_string()]);
        assert_eq!(plan.waves.len(), 3);
        assert_eq!(plan.nodes["leaf_write"].wave, 0);
        assert_eq!(plan.nodes["mid"].wave, 1);
        assert_eq!(plan.nodes["top"].wave, 2);

        // Verify pointer/struct propagation all the way up from leaf_write -> mid -> top.
        for name in ["leaf_write", "mid", "top"] {
            let n = &plan.nodes[name];
            assert_eq!(n.params.len(), 3, "{name} should have 3 params");
            assert_eq!(
                n.params[0].access,
                ParamAccessMode::StructReadWrite("Widget".to_string()),
                "{name} param 0"
            );
            assert_eq!(
                n.params[1].access,
                ParamAccessMode::ReadOnlyPtr,
                "{name} param 1"
            );
            assert_eq!(n.params[2].access, ParamAccessMode::Scalar, "{name} param 2");
            assert_eq!(n.disjoint_rw_pairs, vec![(0, 1)], "{name} disjoint pairs");
        }

        // Verify bottom-up 16-byte aligned stack depth propagation:
        //   leaf_write: frame=16, max_callee_stack=0
        //   mid:        frame=16, max_callee_stack=16
        //   top:        frame=32, max_callee_stack=32 (16 + 16)
        assert_eq!(plan.nodes["leaf_write"].frame_size, 16);
        assert_eq!(plan.nodes["leaf_write"].max_callee_stack, 0);
        assert_eq!(plan.nodes["mid"].frame_size, 16);
        assert_eq!(plan.nodes["mid"].max_callee_stack, 16);
        assert_eq!(plan.nodes["top"].frame_size, 32);
        assert_eq!(plan.nodes["top"].max_callee_stack, 32);

        // Verify TOML includes `shared_lenses`, `max_callee_stack`, `emit_monadic`, `param_structs`.
        let toml_str = emit_planned_decompile_toml(
            &plan,
            &TomlPlanOptions {
                base_dir: "../..",
                out_dir: "Generated/VDec",
                atoms: "Generated/WidgetAtoms.lean",
                atom_import: None,
                shared_lenses: None,
                emit_high: true,
            },
        );
        assert!(toml_str.contains("shared_lenses = \"WidgetLenses.lean\""));
        assert!(toml_str.contains("max_callee_stack = 16"));
        assert!(toml_str.contains("max_callee_stack = 32"));
        assert!(toml_str.contains("emit_monadic = true"));
        assert!(toml_str.contains("param_structs = [\"0:Widget\"]"));
        let cfg: DecompileConfig =
            toml::from_str(&toml_str).expect("emitted TOML with shared_lenses must deserialize");
        let batch = config::resolve_config(
            cfg,
            Path::new("Pkg/Proofs/Build/decompile.toml"),
            None,
        )
        .expect("config::resolve_config must accept shared_lenses TOML");
        assert!(batch.shared_lenses.is_some());
        assert_eq!(batch.targets.len(), 3);
    }

    #[test]
    fn monomorphized_clone_clustering_and_resolvable_decompile_toml() {
        // 3 structurally identical monomorphized clones (same loop summing 64-bit elements):
        //   mov x2, #0              ; 0xd280_0002
        //   cbz x1, +16             ; 0xb400_0081  (target = +20 -> mov x0, x2)
        // loop (+8):
        //   ldr x3, [x0], #8        ; 0xf840_8403
        //   add x2, x2, x3          ; 0x8b03_0042
        //   subs x1, x1, #1         ; 0xf100_0421
        //   cbnz x1, -12            ; 0xb5ff_ffa1  (target = +8)
        // done (+20): wait: 4 + 16 = 20? Let's check exact byte offsets:
        //   0:  mov x2, #0
        //   4:  cbz x1, +20         ; 0xb400_00a1  (4 + 20 = 24)
        //   8:  ldr x3, [x0], #8
        //   12: add x2, x2, x3
        //   16: subs x1, x1, #1
        //   20: cbnz x1, -12        ; 0xb5ff_ffa1  (20 - 12 = 8)
        //   24: mov x0, x2          ; 0xaa02_03e0
        //   28: ret                 ; 0xd65f_03c0
        let sum_loop_words: &[u32] = &[
            0xd280_0002,
            0xb400_00a1,
            0xf840_8403,
            0x8b03_0042,
            0xf100_0421,
            0xb5ff_ffa1,
            0xaa02_03e0,
            0xd65f_03c0,
        ];
        // Semantically distinct function: subtracts instead of adds (`sub x2, x2, x3`).
        let diff_loop_words: &[u32] = &[
            0xd280_0002,
            0xb400_00a1,
            0xf840_8403,
            0xcb03_0042, // sub x2, x2, x3
            0xf100_0421,
            0xb5ff_ffa1,
            0xaa02_03e0,
            0xd65f_03c0,
        ];

        let vec_u64_sum = mk_atom("vec_u64_sum", sum_loop_words, vec![]);
        let vec_usize_sum = mk_atom("vec_usize_sum", sum_loop_words, vec![]);
        let vec_ptr_sum = mk_atom("vec_ptr_sum", sum_loop_words, vec![]);
        let vec_u64_diff = mk_atom("vec_u64_diff", diff_loop_words, vec![]);

        let mut exports = BTreeMap::new();
        for name in ["vec_u64_sum", "vec_usize_sum", "vec_ptr_sum", "vec_u64_diff"] {
            exports.insert(name.to_string(), name.to_string());
        }
        let parsed = ParsedFile::from_parts(
            vec![vec_u64_sum, vec_usize_sum, vec_ptr_sum, vec_u64_diff],
            exports,
            RodataStore::default(),
            PathBuf::from("."),
        );

        let opts = PlanOptions {
            atoms_path: Path::new("Generated/SliceOpsAtoms.lean"),
            roots: &[],
            dwarf_hints: None,
            dwarf_index: None,
            oracle_index: None,
            max_block_insns: 64,
        };
        let plan = build_crate_plan(&parsed, &opts).expect("plan should build");

        assert_eq!(plan.lifted_atoms, 4);
        assert_eq!(plan.clone_clusters.len(), 1);
        assert_eq!(plan.deduplicated_clones, 2);

        let cluster = &plan.clone_clusters[0];
        assert_eq!(cluster.canonical, "vec_ptr_sum");
        assert_eq!(
            cluster.members,
            vec!["vec_u64_sum".to_string(), "vec_usize_sum".to_string()]
        );
        assert_eq!(cluster.arg_count, 2);
        assert_eq!(cluster.ret_count, 1);
        assert_eq!(cluster.insn_count, 8);
        assert_eq!(cluster.strategy_label, "LockstepLoop");

        assert_eq!(plan.nodes["vec_ptr_sum"].clone_of, None);
        assert_eq!(
            plan.nodes["vec_u64_sum"].clone_of.as_deref(),
            Some("vec_ptr_sum")
        );
        assert_eq!(
            plan.nodes["vec_usize_sum"].clone_of.as_deref(),
            Some("vec_ptr_sum")
        );
        assert_eq!(plan.nodes["vec_u64_diff"].clone_of, None);

        // Verify pointer analysis marked x0 as ReadOnlyPtr and x1 as Scalar on the sum loop.
        assert_eq!(
            plan.nodes["vec_ptr_sum"].params[0].access,
            ParamAccessMode::ReadOnlyPtr
        );
        assert_eq!(
            plan.nodes["vec_ptr_sum"].params[1].access,
            ParamAccessMode::Scalar
        );

        // Emit `decompile.toml` and verify it parses and resolves cleanly via `config::resolve_config`.
        let toml_str = emit_planned_decompile_toml(
            &plan,
            &TomlPlanOptions {
                base_dir: "../..",
                out_dir: "Generated/VDec",
                atoms: "Generated/SliceOpsAtoms.lean",
                atom_import: None,
                shared_lenses: None,
                emit_high: true,
            },
        );
        let cfg: DecompileConfig =
            toml::from_str(&toml_str).expect("emitted TOML must deserialize into DecompileConfig");
        let batch = config::resolve_config(
            cfg,
            Path::new("Pkg/Proofs/Build/decompile.toml"),
            None,
        )
        .expect("config::resolve_config must accept planned TOML");

        assert_eq!(batch.targets.len(), 4);
        assert_eq!(batch.equiv_targets.len(), 2);
        assert_eq!(batch.equiv_targets[0].src_atom, "vec_ptr_sum");
        assert_eq!(batch.equiv_targets[0].bin_atom, "vec_u64_sum");
        assert!(batch.equiv_targets[0].z3_check);
        assert_eq!(batch.equiv_targets[1].src_atom, "vec_ptr_sum");
        assert_eq!(batch.equiv_targets[1].bin_atom, "vec_usize_sum");
        assert!(batch.equiv_targets[1].z3_check);
    }

    #[test]
    fn cascading_wave_clones_and_swapped_tail_call_pointer_propagation() {
        // Wave 0: two structurally identical leaf writers + one distinct leaf reader
        //   leaf_store_a / leaf_store_b: str x1, [x0] ; ret
        let store_words: &[u32] = &[0xf900_0001, 0xd65f_03c0];
        let leaf_store_a = mk_atom("leaf_store_a", store_words, vec![]);
        let leaf_store_b = mk_atom("leaf_store_b", store_words, vec![]);

        // Wave 1: two callers that swap (x0, x1) before tail-calling their respective leaf clone:
        //   mov x2, x0 ; mov x0, x1 ; mov x1, x2 ; b leaf_store_{a,b}
        let swap_tail_words: &[u32] = &[
            0xaa00_03e2, // mov x2, x0
            0xaa01_03e0, // mov x0, x1
            0xaa02_03e1, // mov x1, x2
            0x1400_0000, // b <reloc>
        ];
        let tail_reloc = |sym: &str| ParsedReloc {
            offset: 12,
            kind: RelocKind::Jump26,
            target: Some(TargetRef::Sym {
                name: sym.to_string(),
                weak: false,
            }),
            addend: 0,
        };
        let wrap_a = mk_atom("wrap_a", swap_tail_words, vec![tail_reloc("leaf_store_a")]);
        let wrap_b = mk_atom("wrap_b", swap_tail_words, vec![tail_reloc("leaf_store_b")]);

        let mut exports = BTreeMap::new();
        for name in ["leaf_store_a", "leaf_store_b", "wrap_a", "wrap_b"] {
            exports.insert(name.to_string(), name.to_string());
        }
        let parsed = ParsedFile::from_parts(
            vec![leaf_store_a, leaf_store_b, wrap_a, wrap_b],
            exports,
            RodataStore::default(),
            PathBuf::from("."),
        );

        let opts = PlanOptions {
            atoms_path: Path::new("Generated/TailOpsAtoms.lean"),
            roots: &[],
            dwarf_hints: None,
            dwarf_index: None,
            oracle_index: None,
            max_block_insns: 64,
        };
        let plan = build_crate_plan(&parsed, &opts).expect("plan should build");

        // Swapped arguments mean wrap_a/wrap_b pass their x1 as callee's x0 (RW ptr) and x0 as scalar.
        for w in ["wrap_a", "wrap_b"] {
            let n = &plan.nodes[w];
            assert_eq!(n.wave, 1);
            assert_eq!(n.params.len(), 2);
            assert_eq!(n.params[0].access, ParamAccessMode::Scalar);
            assert_eq!(n.params[1].access, ParamAccessMode::ReadWritePtr);
            assert!(n.callees.iter().all(|c| c.is_tail));
        }

        // Both wave-0 leaves AND wave-1 wrappers cluster cleanly as `StructuralMProg` (never `CalleeInline`)!
        assert_eq!(plan.clone_clusters.len(), 2);
        assert_eq!(plan.deduplicated_clones, 2);
        assert_eq!(
            plan.nodes["leaf_store_b"].clone_of.as_deref(),
            Some("leaf_store_a")
        );
        assert_eq!(plan.nodes["wrap_b"].clone_of.as_deref(), Some("wrap_a"));
        for cluster in &plan.clone_clusters {
            assert_eq!(
                cluster.strategy_label, "StructuralMProg",
                "cluster {} must classify as StructuralMProg, not CalleeInline",
                cluster.canonical
            );
        }

        // Planned `decompile.toml` must emit `emit_monadic = true` for `StateRW` clone clusters
        // (`leaf_store_a`/`leaf_store_b`) whose `[[equiv]]` cert uses `*Monadic`.
        let toml_out = emit_planned_decompile_toml(
            &plan,
            &TomlPlanOptions {
                base_dir: "../..",
                out_dir: "Generated/VDec",
                atoms: "Generated/TailOpsAtoms.lean",
                atom_import: None,
                shared_lenses: None,
                emit_high: true,
            },
        );
        let cfg: DecompileConfig = toml::from_str(&toml_out).expect("planned TOML must parse");
        let batch = config::resolve_config(
            cfg,
            Path::new("Pkg/Proofs/Build/decompile.toml"),
            None,
        )
        .expect("config::resolve_config must accept planned TOML");
        for atom_name in ["leaf_store_a", "leaf_store_b", "wrap_a", "wrap_b"] {
            let t = batch
                .targets
                .iter()
                .find(|t| t.atom == atom_name)
                .unwrap_or_else(|| panic!("missing target {}", atom_name));
            assert!(
                t.emit_monadic,
                "target {} participates in non-AcyclicPure clone cluster and must set emit_monadic = true",
                atom_name
            );
        }
    }

    #[test]
    fn sym_addr_distinct_globals_do_not_false_cluster() {
        // adrp x0, <sym> ; add x0, x0, :lo12:<sym> ; ldr x0, [x0] ; ret
        let words: &[u32] = &[
            0x9000_0000, // adrp x0, #0
            0x9100_0000, // add x0, x0, #0
            0xf940_0000, // ldr x0, [x0]
            0xd65f_03c0, // ret
        ];
        let sym_relocs = |sym: &str| {
            vec![
                ParsedReloc {
                    offset: 0,
                    kind: RelocKind::AdrpHi21,
                    target: Some(TargetRef::Sym {
                        name: sym.to_string(),
                        weak: false,
                    }),
                    addend: 0,
                },
                ParsedReloc {
                    offset: 4,
                    kind: RelocKind::AddLo12,
                    target: Some(TargetRef::Sym {
                        name: sym.to_string(),
                        weak: false,
                    }),
                    addend: 0,
                },
            ]
        };
        let load_a1 = mk_atom("load_tbl_a1", words, sym_relocs("g_table_a"));
        let load_a2 = mk_atom("load_tbl_a2", words, sym_relocs("g_table_a"));
        let load_b = mk_atom("load_tbl_b", words, sym_relocs("g_table_b"));

        let mut exports = BTreeMap::new();
        for name in ["load_tbl_a1", "load_tbl_a2", "load_tbl_b"] {
            exports.insert(name.to_string(), name.to_string());
        }
        let parsed = ParsedFile::from_parts(
            vec![load_a1, load_a2, load_b],
            exports,
            RodataStore::default(),
            PathBuf::from("."),
        );
        let opts = PlanOptions {
            atoms_path: Path::new("Generated/TablesAtoms.lean"),
            roots: &[],
            dwarf_hints: None,
            dwarf_index: None,
            oracle_index: None,
            max_block_insns: 64,
        };
        let plan = build_crate_plan(&parsed, &opts).expect("plan should build");

        // Same-global pair (`g_table_a`) clusters cleanly; distinct-global (`g_table_b`) does NOT!
        assert_eq!(plan.clone_clusters.len(), 1);
        assert_eq!(plan.clone_clusters[0].canonical, "load_tbl_a1");
        assert_eq!(plan.clone_clusters[0].members, vec!["load_tbl_a2".to_string()]);
        assert_eq!(plan.nodes["load_tbl_b"].clone_of, None);
    }

    #[test]
    fn oracle_param_kinds_gate_disjoint_rw_pairs_against_size_t_params() {
        use crate::llvm_oracle::{OracleIndex, parse_ll};

        // `copy_at(ptr dst, ptr src, size_t off)`:
        //   add x9, x1, x2   // 0x8b02_0029
        //   ldr x10, [x9]    // 0xf940_012a
        //   add x11, x0, x2  // 0x8b02_000b
        //   str x10, [x11]   // 0xf900_016a
        //   ret              // 0xd65f_03c0
        let words = &[
            0x8b02_0029u32,
            0xf940_012a,
            0x8b02_000b,
            0xf900_016a,
            0xd65f_03c0,
        ];
        let copy_atom = mk_atom("copy_at", words, vec![]);
        let mut exports = BTreeMap::new();
        exports.insert("copy_at".to_string(), "copy_at".to_string());
        let parsed = ParsedFile::from_parts(
            vec![copy_atom],
            exports,
            RodataStore::default(),
            PathBuf::from("."),
        );

        // Without oracle: `off` (`x2`) is tainted by `add x11, x0, x2`, so bogus `(0, 2)` and `(1, 2)` appear.
        let opts_no_oracle = PlanOptions {
            atoms_path: Path::new("Generated/CopyAtoms.lean"),
            roots: &[],
            dwarf_hints: None,
            dwarf_index: None,
            oracle_index: None,
            max_block_insns: 64,
        };
        let plan_raw = build_crate_plan(&parsed, &opts_no_oracle).unwrap();
        assert!(plan_raw.nodes["copy_at"].disjoint_rw_pairs.contains(&(0, 2)));

        // With LLVM oracle: `x2` is `i64 %off` (`ParamKind::Integer(64)`), so only `(0, 1)` is emitted!
        let mut oracle = OracleIndex::default();
        oracle.merge_ll(parse_ll(
            "define void @copy_at(ptr noalias %dst, ptr readonly %src, i64 %off) { entry:\n ret void\n }\n",
        ));
        let opts_oracle = PlanOptions {
            atoms_path: Path::new("Generated/CopyAtoms.lean"),
            roots: &[],
            dwarf_hints: None,
            dwarf_index: None,
            oracle_index: Some(&oracle),
            max_block_insns: 64,
        };
        let plan_oracle = build_crate_plan(&parsed, &opts_oracle).unwrap();
        let node = &plan_oracle.nodes["copy_at"];
        assert_eq!(node.disjoint_rw_pairs, vec![(0, 1)]);
        assert_eq!(node.params[2].access, ParamAccessMode::Scalar);
        assert_eq!(node.params[2].name.as_deref(), Some("off"));
    }

    #[test]
    fn generic_families_group_non_clone_monomorphizations_across_demangled_legacy_and_oracle() {
        use crate::llvm_oracle::{OracleIndex, parse_mir};

        // Two non-identical monomorphizations (`add x0, x0, #1` vs `add x0, x0, #3`) sharing a
        // demangled generic stem (`my_crate::Codec::decode::<...>`):
        let words_a = &[0x9100_0400u32, 0xd65f_03c0]; // add x0, x0, #1; ret
        let words_b = &[0x9100_0c00u32, 0xd65f_03c0]; // add x0, x0, #3; ret
        let words_c = &[0x9100_1400u32, 0xd65f_03c0]; // add x0, x0, #5; ret
        let words_d = &[0x9100_1c00u32, 0xd65f_03c0]; // add x0, x0, #7; ret

        let mut a1 = mk_atom("decode_n2", words_a, vec![]);
        a1.debug_name = "my_crate::Codec::decode::<2, false>::h0123456789abcdef".to_string();
        let mut a2 = mk_atom("decode_n6", words_b, vec![]);
        a2.debug_name = "my_crate::Codec::decode::<6, true>::hfedcba9876543210".to_string();
        // Exact clone of `decode_n2`: must be deduplicated into `clone_clusters`, NOT `generic_families`.
        let mut a1_clone = mk_atom("decode_n2_dup", words_a, vec![]);
        a1_clone.debug_name =
            "my_crate::Codec::decode::<2, false>::h1111111111111111".to_string();

        // Two legacy Rust mangled instantiations sharing base path with distinct hashes:
        let b1 = mk_atom("legacy_mix_1", words_c, vec![]);
        let b2 = mk_atom("legacy_mix_2", words_d, vec![]);

        let mut exports = BTreeMap::new();
        exports.insert("decode_n2".to_string(), "decode_n2".to_string());
        exports.insert("decode_n6".to_string(), "decode_n6".to_string());
        exports.insert("decode_n2_dup".to_string(), "decode_n2_dup".to_string());
        exports.insert(
            "_ZN8my_crate10mix_stream17h0011223344556677E".to_string(),
            "legacy_mix_1".to_string(),
        );
        exports.insert(
            "_ZN8my_crate10mix_stream17h8899aabbccddeeffE".to_string(),
            "legacy_mix_2".to_string(),
        );

        let parsed = ParsedFile::from_parts(
            vec![a1, a2, a1_clone, b1, b2],
            exports,
            RodataStore::default(),
            PathBuf::from("."),
        );
        let opts = PlanOptions {
            atoms_path: Path::new("Generated/CodecAtoms.lean"),
            roots: &[],
            dwarf_hints: None,
            dwarf_index: None,
            oracle_index: None,
            max_block_insns: 64,
        };
        let plan = build_crate_plan(&parsed, &opts).unwrap();

        // Exact clone is deduplicated in `clone_clusters`:
        assert_eq!(plan.clone_clusters.len(), 1);
        assert_eq!(plan.deduplicated_clones, 1);

        // Two parametric generic families discovered (`my_crate::Codec::decode` and `my_crate::mix_stream`):
        assert_eq!(plan.generic_families.len(), 2, "{:?}", plan.generic_families);
        let f_dec = plan
            .generic_families
            .iter()
            .find(|f| f.stem == "my_crate::Codec::decode")
            .expect("expected demangled generic family");
        assert_eq!(f_dec.source, "demangled-stem");
        assert_eq!(f_dec.canonical, "decode_n2");
        assert_eq!(f_dec.members, vec!["decode_n6".to_string()]);

        let f_leg = plan
            .generic_families
            .iter()
            .find(|f| f.stem == "my_crate::mix_stream")
            .expect("expected Rust legacy generic family");
        assert_eq!(f_leg.source, "rust-legacy");
        assert_eq!(f_leg.canonical, "legacy_mix_1");
        assert_eq!(f_leg.members, vec!["legacy_mix_2".to_string()]);

        // Verify Markdown, JSON, and planned `decompile.toml` surface the generic families:
        let md = format_plan_markdown(&plan);
        assert!(md.contains("Parametric Generic Monomorphization Families"));
        assert!(md.contains("`my_crate::Codec::decode`"));
        assert!(md.contains("`my_crate::mix_stream`"));
        let json = format_plan_json(&plan);
        assert!(json.contains("\"generic_families\""));
        let toml = emit_planned_decompile_toml(
            &plan,
            &TomlPlanOptions {
                base_dir: ".",
                out_dir: "Generated/VDec",
                atoms: "Generated/CodecAtoms.lean",
                atom_import: None,
                shared_lenses: None,
                emit_high: true,
            },
        );
        assert!(toml.contains("ProofLib.VDec.Transfer.MonoReuse"));
        assert!(toml.contains("my_crate::Codec::decode"));

        // Oracle MIR stem takes precedence over raw v0/legacy names:
        let mut oracle = OracleIndex::default();
        oracle.merge_mir(parse_mir(
            "fn my_lib::process(_1: u64) -> u64 {\n  bb0: { return; }\n}\n",
        ));
        let mut m1 = mk_atom("m_inst1", words_a, vec![]);
        m1.debug_name = ".text._RINvCs1234_6my_lib7processNtB2_5AlphaEB2_".to_string();
        let mut m2 = mk_atom("m_inst2", words_b, vec![]);
        m2.debug_name = ".text.unlikely._RINvCs1234_6my_lib7processNtB2_4BetaEB2_".to_string();
        let mut exp2 = BTreeMap::new();
        exp2.insert("m_inst1".to_string(), "m_inst1".to_string());
        exp2.insert("m_inst2".to_string(), "m_inst2".to_string());
        let parsed2 = ParsedFile::from_parts(
            vec![m1, m2],
            exp2,
            RodataStore::default(),
            PathBuf::from("."),
        );
        let opts2 = PlanOptions {
            atoms_path: Path::new("Generated/MirAtoms.lean"),
            roots: &[],
            dwarf_hints: None,
            dwarf_index: None,
            oracle_index: Some(&oracle),
            max_block_insns: 64,
        };
        let plan2 = build_crate_plan(&parsed2, &opts2).unwrap();
        assert_eq!(plan2.generic_families.len(), 1);
        assert_eq!(plan2.generic_families[0].stem, "my_lib::process");
        assert_eq!(plan2.generic_families[0].source, "llvm-oracle");

        // Without oracle, Rust v0 `_RI` generic fallback still groups them by full demangled stem:
        let opts2_no_oracle = PlanOptions {
            atoms_path: Path::new("Generated/MirAtoms.lean"),
            roots: &[],
            dwarf_hints: None,
            dwarf_index: None,
            oracle_index: None,
            max_block_insns: 64,
        };
        let plan2_v0 = build_crate_plan(&parsed2, &opts2_no_oracle).unwrap();
        assert_eq!(plan2_v0.generic_families.len(), 1);
        assert_eq!(plan2_v0.generic_families[0].stem, "my_lib::process");
        assert_eq!(plan2_v0.generic_families[0].source, "rust-v0");
    }

    #[test]
    fn emit_planned_decompile_toml_populates_vdec_out_dir_import_expr_fn_name_and_out() {
        let words = [0x9100_0400u32, 0xd65f_03c0]; // add x0, x0, #1; ret
        // Two atoms whose CamelCase stems collide (`alpha_fn` vs `alphaFn`).
        let a1 = mk_atom("alpha_fn", &words, vec![]);
        let a2 = mk_atom("alphaFn", &words, vec![]);
        let mut exports = BTreeMap::new();
        exports.insert("alpha_fn".to_string(), "alpha_fn".to_string());
        exports.insert("alphaFn".to_string(), "alphaFn".to_string());
        let parsed = ParsedFile::from_parts(
            vec![a1, a2],
            exports,
            RodataStore::default(),
            PathBuf::from("."),
        );
        let opts = PlanOptions {
            atoms_path: Path::new("Pkg/Generated/AlphaAtoms.lean"),
            roots: &[],
            dwarf_hints: None,
            dwarf_index: None,
            oracle_index: None,
            max_block_insns: 64,
        };
        let plan = build_crate_plan(&parsed, &opts).unwrap();
        let toml_str = emit_planned_decompile_toml(
            &plan,
            &TomlPlanOptions {
                base_dir: ".",
                out_dir: "../../Generated/VDec",
                atoms: "../../Generated/AlphaAtoms.lean",
                atom_import: Some("Pkg.Generated.AlphaAtoms"),
                shared_lenses: None,
                emit_high: true,
            },
        );
        assert!(toml_str.contains("out_dir = \"../../Generated/VDec\""));
        assert!(toml_str.contains("atom_import = \"Pkg.Generated.AlphaAtoms\""));
        assert!(toml_str.contains("atom_expr = \"alpha_fnAtom\""));
        assert!(toml_str.contains("fn_name = \"alpha_fn\""));
        assert!(toml_str.contains("out = \"AlphaFnDecomp.lean\""));
        assert!(toml_str.contains("atom_expr = \"alphaFnAtom\""));
        assert!(toml_str.contains("fn_name = \"alphaFn\""));
        assert!(toml_str.contains("out = \"AlphaFn2Decomp.lean\""));

        let cfg: DecompileConfig =
            toml::from_str(&toml_str).expect("emitted TOML must deserialize cleanly");
        let batch = config::resolve_config(
            cfg,
            Path::new("Pkg/Proofs/Build/decompile.toml"),
            None,
        )
        .expect("resolve_config must accept emitted TOML");
        assert_eq!(batch.targets.len(), 2);
        assert_eq!(
            batch.targets[0].atom_import.as_deref(),
            Some("Pkg.Generated.AlphaAtoms")
        );
        assert!(
            batch
                .targets
                .iter()
                .all(|t| t.out.to_string_lossy().contains("Generated/VDec/"))
        );
    }

    #[test]
    fn plan_toml_omits_max_callee_stack_for_recursive_and_callers_of_recursive() {
        // Four atoms, each with a 32-byte stack frame:
        // - `leaf_acyclic`: returns x0
        // - `caller_acyclic`: calls `leaf_acyclic` (should emit `max_callee_stack = 32`)
        // - `rec_self`: self-recursive (`bl rec_self`) -> must omit `max_callee_stack`
        // - `caller_of_rec`: calls `rec_self` -> must omit `max_callee_stack`
        let leaf_words = [
            0xa9be_7bfdu32, // stp x29, x30, [sp, #-32]!
            0xa8c2_7bfd,    // ldp x29, x30, [sp], #32
            0xd65f_03c0,    // ret
        ];
        let call_words = [
            0xa9be_7bfdu32, // 0x00: stp x29, x30, [sp, #-32]!
            0x9400_0000,    // 0x04: bl <target>
            0xa8c2_7bfd,    // 0x08: ldp x29, x30, [sp], #32
            0xd65f_03c0,    // 0x0c: ret
        ];
        let rec_words = [
            0xa9be_7bfdu32, // 0x00: stp x29, x30, [sp, #-32]!
            0xb400_0060,    // 0x04: cbz x0, +0x0c (-> 0x10)
            0xd100_0400,    // 0x08: sub x0, x0, #1
            0x9400_0000,    // 0x0c: bl rec_self
            0xa8c2_7bfd,    // 0x10: ldp x29, x30, [sp], #32
            0xd65f_03c0,    // 0x14: ret
        ];
        let call_reloc = |off: usize, target_id: &str| {
            vec![ParsedReloc {
                offset: off,
                kind: RelocKind::Call26,
                target: Some(TargetRef::Atom {
                    id_expr: target_id.to_string(),
                    sec_off: 0,
                }),
                addend: 0,
            }]
        };

        let leaf_acyclic = mk_atom("leaf_acyclic", &leaf_words, vec![]);
        let caller_acyclic = mk_atom("caller_acyclic", &call_words, call_reloc(0x04, "leaf_acyclicAtomId"));
        let rec_self = mk_atom("rec_self", &rec_words, call_reloc(0x0c, "rec_selfAtomId"));
        let caller_of_rec = mk_atom("caller_of_rec", &call_words, call_reloc(0x04, "rec_selfAtomId"));

        let mut exports = BTreeMap::new();
        for name in ["leaf_acyclic", "caller_acyclic", "rec_self", "caller_of_rec"] {
            exports.insert(name.to_string(), name.to_string());
        }
        let parsed = ParsedFile::from_parts(
            vec![leaf_acyclic, caller_acyclic, rec_self, caller_of_rec],
            exports,
            RodataStore::default(),
            PathBuf::from("."),
        );
        let opts = PlanOptions {
            atoms_path: Path::new("Generated/RecStackAtoms.lean"),
            roots: &[],
            dwarf_hints: None,
            dwarf_index: None,
            oracle_index: None,
            max_block_insns: 64,
        };
        let plan = build_crate_plan(&parsed, &opts).expect("plan should build");
        assert!(!plan.nodes["leaf_acyclic"].has_recursive_stack);
        assert!(!plan.nodes["caller_acyclic"].has_recursive_stack);
        assert!(plan.nodes["rec_self"].has_recursive_stack);
        assert!(plan.nodes["caller_of_rec"].has_recursive_stack);

        let toml_out = emit_planned_decompile_toml(
            &plan,
            &TomlPlanOptions {
                base_dir: "../..",
                out_dir: "Generated/VDec",
                atoms: "Generated/RecStackAtoms.lean",
                atom_import: None,
                shared_lenses: None,
                emit_high: true,
            },
        );
        let cfg: DecompileConfig = toml::from_str(&toml_out).expect("planned TOML must parse");
        let by_atom: BTreeMap<&str, &crate::config::FnTargetConfig> = cfg
            .targets
            .iter()
            .map(|t| (t.atom.as_str(), t))
            .collect();
        assert_eq!(by_atom["caller_acyclic"].max_callee_stack, Some(32));
        assert_eq!(by_atom["rec_self"].max_callee_stack, None);
        assert_eq!(by_atom["caller_of_rec"].max_callee_stack, None);
    }
}
