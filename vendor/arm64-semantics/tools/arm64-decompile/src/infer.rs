// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Automatic CLI & ABI inference for `arm64-decompile`.
//!
//! Eliminates repetitive CLI boilerplate by inferring:
//! - `--atom-import` from `--atoms <path>` (repo-root-relative Lean module path),
//! - `--namespace` from `--out <path>` (falling back to `VDec.Decompiled` for stdout),
//! - `--args` (entry argument registers `x0..x7` + `x8` sret) from DWARF + backward upward-exposed
//!   liveness,
//! - `--ret` (return registers `[]`, `[x0]`, `[x0, x1]`) from DWARF + forward must-defined +
//!   dead-under-void write analysis,
//! - `--call-sig` (`.call26` / `.jump26` callee `(args, rets)`) from CLI overrides → DWARF →
//!   same-`*Atoms.lean` inter-procedural analysis → well-known C/libc table → caller-site dataflow,
//! - `--indirect-sig` (`blr` / tail `br`) from CLI overrides → caller-site dataflow.

use crate::atoms::{ParsedCodeAtom, RelocKind, RodataStore, TargetRef};
use crate::cfg;
use crate::decode::{
    AddrMode, BitfieldOp, Instr, LogicalOp, MemWidth, MoveWideOp, Reg, RegWidth, ShiftType,
};
use crate::dwarf::{DwarfFnSig, DwarfIndex};
use crate::fn_lift::{self, CallSig, FnMachCfg, FnMachInst, IndirectSigs, RelocExpect};
use crate::llvm_oracle::{LlFunction, OracleIndex};
use anyhow::{Result, bail};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::path::{Component, Path, PathBuf};

/// Provenance tag explaining how an inferred parameter was determined.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InferSource {
    Cli,
    LlvmOracle,
    Dwarf,
    DwarfAndStatic,
    SameAtoms,
    Builtin,
    Static,
}

impl fmt::Display for InferSource {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            InferSource::Cli => write!(f, "CLI"),
            InferSource::LlvmOracle => write!(f, "LLVM oracle"),
            InferSource::Dwarf => write!(f, "DWARF"),
            InferSource::DwarfAndStatic => write!(f, "DWARF + static"),
            InferSource::SameAtoms => write!(f, "same-file atom"),
            InferSource::Builtin => write!(f, "builtin libc"),
            InferSource::Static => write!(f, "static"),
        }
    }
}

/// Complete resolved ABI & provenance for `--mode fn` (or `--mode leaf`).
#[derive(Debug, Clone)]
pub struct ResolvedAbi {
    pub entry_args: Vec<u8>,
    pub entry_vargs: Vec<u8>,
    pub args_source: InferSource,
    pub ret_regs: Vec<u8>,
    pub ret_vregs: Vec<u8>,
    pub ret_source: InferSource,
    pub call_sigs: Vec<CallSig>,
    pub call_sig_sources: BTreeMap<TargetRef, InferSource>,
    pub indirect_sigs: IndirectSigs,
    pub inferred_blr: BTreeMap<usize, (usize, usize)>,
    pub inferred_tail_br: BTreeMap<usize, usize>,
    pub extra_noreturn: BTreeSet<TargetRef>,
    /// Targets with explicit user `--call-sig` overrides that suppress heuristic
    /// `is_noreturn_target` pruning (unless also listed in user `--noreturn`).
    pub override_returning: BTreeSet<TargetRef>,
    pub matched_dwarf: Option<DwarfFnSig>,
    pub matched_oracle: Option<LlFunction>,
    pub varargs_fixed_args: Option<usize>,
}

// ============================================================================
// Path → Lean module inference
// ============================================================================

fn normalize_path(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for c in path.components() {
        match c {
            Component::CurDir => {}
            Component::ParentDir => {
                if !out.pop() {
                    out.push(c);
                }
            }
            other => out.push(other),
        }
    }
    out
}

fn find_repo_root(start: &Path) -> Option<PathBuf> {
    let mut git_root: Option<PathBuf> = None;
    for anc in start.ancestors() {
        let has_lake = anc.join("lakefile.lean").is_file() || anc.join("lakefile.toml").is_file();
        if has_lake && (anc.join("Arm64").is_dir() || anc.join(".git").exists()) {
            return Some(anc.to_path_buf());
        }
        if git_root.is_none() && anc.join(".git").exists() {
            git_root = Some(anc.to_path_buf());
        }
    }
    git_root
}

/// Derive a Lean 4 dotted module/namespace name from a `.lean` file path.
///
/// Resolves `path` against the nearest repository root (or uses the relative path directly when
/// outside a repository), strips `.lean`, and joins normal path segments with `.`.
pub fn infer_lean_module(path: &Path) -> Result<String> {
    let rel_path = if path.is_absolute() {
        let norm = normalize_path(path);
        if let Some(root) = find_repo_root(&norm) {
            norm.strip_prefix(&root).unwrap_or(&norm).to_path_buf()
        } else if let Some(stem) = norm.file_stem() {
            PathBuf::from(stem)
        } else {
            bail!("cannot infer Lean module name from `{}`", path.display());
        }
    } else {
        let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
        let norm_rel = normalize_path(path);
        let first_under_cwd = norm_rel
            .components()
            .find_map(|c| match c {
                Component::Normal(s) => Some(cwd.join(s)),
                _ => None,
            })
            .is_some_and(|p| p.exists());
        let abs = normalize_path(&cwd.join(&norm_rel));
        if (abs.exists() || first_under_cwd)
            && let Some(root) = find_repo_root(&abs)
        {
            abs.strip_prefix(&root)
                .map(Path::to_path_buf)
                .unwrap_or(norm_rel)
        } else {
            norm_rel
        }
    };

    let no_ext = rel_path.with_extension("");
    let mut segments: Vec<String> = no_ext
        .components()
        .filter_map(|c| match c {
            Component::Normal(s) => s.to_str().map(str::to_string),
            _ => None,
        })
        .collect();
    // Hidden directories (such as a Lake `srcDir` like `.GeneratedLean`) are never valid Lean 4
    // dotted module segments; strip any prefix up through the last dot-prefixed component.
    if let Some(dot_idx) = segments.iter().rposition(|s| s.starts_with('.')) {
        segments.drain(..=dot_idx);
    }
    if segments.is_empty() {
        bail!(
            "cannot infer Lean module name from `{}`; pass `--atom-import` / `--namespace` explicitly",
            path.display()
        );
    }
    Ok(segments.join("."))
}

// ============================================================================
// Well-known C / POSIX / compiler-rt external callee table
// ============================================================================

/// Return `(arg_count, ret_count)` for Rust global allocator shim symbols
/// (`__rust_alloc`, `___rust_alloc`, `__rdl_alloc`, `__rg_alloc`, and their
/// `dealloc` / `realloc` / `alloc_zeroed` counterparts), stripping optional
/// `.text.*` section prefixes, demangling Rust v0/legacy mangled shim names
/// (e.g. `_RNvCs..._7___rustc12___rust_alloc`), and stripping leading underscores.
fn well_known_rust_alloc_sig(sym: &str) -> Option<(usize, usize)> {
    let sym = strip_text_prefix(sym).unwrap_or(sym);
    let match_tail = |s: &str| match s.trim_start_matches('_') {
        "rust_alloc" | "rust_alloc_zeroed" | "rdl_alloc" | "rdl_alloc_zeroed" | "rg_alloc"
        | "rg_alloc_zeroed" => Some((2, 1)),
        "rust_dealloc" | "rdl_dealloc" | "rg_dealloc" => Some((3, 0)),
        "rust_realloc" | "rdl_realloc" | "rg_realloc" => Some((4, 1)),
        _ => None,
    };
    if let Some(sig) = match_tail(sym) {
        return Some(sig);
    }
    if sym.starts_with("_R") || sym.starts_with("_ZN") {
        let demangled = rust_obj2lean::trusted_extractor::demangle_rust_symbol(sym);
        if let Some(tail) = demangled.rsplit("::").next() {
            if let Some(sig) = match_tail(tail) {
                return Some(sig);
            }
        }
    }
    None
}

/// Return `(arg_count, ret_count)` for well-known standard C / POSIX / runtime symbols.
pub fn well_known_callee_sig(sym: &str) -> Option<(usize, usize)> {
    let sym = strip_text_prefix(sym).unwrap_or(sym);
    if let Some(sig) = well_known_rust_alloc_sig(sym) {
        return Some(sig);
    }
    let base = sym.strip_prefix("__").unwrap_or(sym);
    match sym {
        "memcpy" | "memmove" | "memset" | "memcmp" | "bcmp" | "memchr" | "memrchr"
        | "strncpy" | "strncat" | "strncmp" | "read" | "write" | "pread" | "pwrite" => Some((3, 1)),
        "strlen" | "malloc" | "strdup" | "atoi" | "atol" | "atoll" | "abs" | "labs" | "llabs"
        | "tolower" | "toupper" | "isalpha" | "isdigit" | "isalnum" | "isspace" | "isxdigit"
        | "close" => Some((1, 1)),
        "strnlen" | "strcmp" | "strcpy" | "strcat" | "strchr" | "strrchr" | "strstr"
        | "strspn" | "strcspn" | "strpbrk" | "calloc" | "realloc" | "strndup" => Some((2, 1)),
        "free" => Some((1, 0)),
        "abort" => Some((0, 0)),
        "exit" | "_exit" | "_Exit" | "quick_exit" => Some((1, 0)),
        "__assert_fail" | "qsort" => Some((4, 0)),
        "bsearch" => Some((5, 1)),
        _ => match base {
            "memcpy_chk" | "memmove_chk" | "memset_chk" => Some((4, 1)),
            _ => None,
        },
    }
}

// ============================================================================
// GPR read/write helpers for lightweight static dataflow on `FnMachCfg`
// ============================================================================

fn push_gpr(out: &mut Vec<u8>, r: Reg) {
    if let Reg::Gpr(idx) = r {
        if idx < 31 {
            out.push(idx);
        }
    }
}

fn addr_gpr_reads(addr: AddrMode, reads: &mut Vec<u8>, writes: &mut Vec<u8>) {
    match addr {
        AddrMode::Offset(rn, _) | AddrMode::UnscaledOffset(rn, _) => push_gpr(reads, rn),
        AddrMode::PreIndex(rn, _) | AddrMode::PostIndex(rn, _) => {
            push_gpr(reads, rn);
            push_gpr(writes, rn);
        }
        AddrMode::RegOffset(rn, rm, _, _) => {
            push_gpr(reads, rn);
            push_gpr(reads, rm);
        }
    }
}

/// Collect `(gpr_reads, gpr_writes, is_call, has_side_effect)` for one `FnMachInst`.
fn inst_gpr_effects(mi: &FnMachInst) -> (Vec<u8>, Vec<u8>, bool, bool) {
    let mut reads = Vec::new();
    let mut writes = Vec::new();
    match &mi.reloc {
        RelocExpect::Call26 {
            arg_count,
            ret_count,
            ..
        }
        | RelocExpect::Call26Sret {
            arg_count,
            ret_count,
            ..
        }
        | RelocExpect::SelfCall {
            arg_count,
            ret_count,
            ..
        } => {
            if matches!(
                mi.reloc,
                RelocExpect::Call26Sret { .. } | RelocExpect::SelfCall { is_sret: true, .. }
            ) {
                reads.push(8);
            }
            for i in 0..(*arg_count).min(8) {
                reads.push(i as u8);
            }
            for i in 0..=18u8 {
                writes.push(i);
            }
            writes.push(30);
            let _ = ret_count;
            (reads, writes, true, true)
        }
        RelocExpect::Jump26 { arg_count, .. }
        | RelocExpect::Jump26Sret { arg_count, .. }
        | RelocExpect::SelfTailCall { arg_count, .. } => {
            if matches!(
                mi.reloc,
                RelocExpect::Jump26Sret { .. } | RelocExpect::SelfTailCall { is_sret: true, .. }
            ) {
                reads.push(8);
            }
            for i in 0..(*arg_count).min(8) {
                reads.push(i as u8);
            }
            (reads, writes, false, true)
        }
        RelocExpect::Blr {
            arg_count, is_sret, ..
        } => {
            if let Instr::Blr(rn) = mi.inst {
                push_gpr(&mut reads, rn);
            }
            if *is_sret {
                reads.push(8);
            }
            for i in 0..(*arg_count).min(8) {
                reads.push(i as u8);
            }
            for i in 0..=18u8 {
                writes.push(i);
            }
            writes.push(30);
            (reads, writes, true, true)
        }
        RelocExpect::TailBr { arg_count, .. } => {
            if let Instr::Br(rn) = mi.inst {
                push_gpr(&mut reads, rn);
            }
            for i in 0..(*arg_count).min(8) {
                reads.push(i as u8);
            }
            (reads, writes, false, true)
        }
        RelocExpect::AdrpAdd { rd, .. } | RelocExpect::GotPair { rd, .. } => {
            if *rd < 31 {
                writes.push(*rd);
            }
            (reads, writes, false, false)
        }
        RelocExpect::AdrpPage { rd, .. } | RelocExpect::AdrGotPage { rd, .. } => {
            push_gpr(&mut writes, *rd);
            (reads, writes, false, false)
        }
        RelocExpect::AddLo12 { rd, rn, .. } | RelocExpect::Ld64GotLo12 { rt: rd, rn, .. } => {
            push_gpr(&mut reads, *rn);
            push_gpr(&mut writes, *rd);
            (reads, writes, false, false)
        }
        RelocExpect::LdstLo12 { .. } => match mi.inst {
            Instr::Ldr { rt, addr, .. } => {
                addr_gpr_reads(addr, &mut reads, &mut writes);
                push_gpr(&mut writes, rt);
                (reads, writes, false, false)
            }
            Instr::Str { rt, addr, .. } => {
                addr_gpr_reads(addr, &mut reads, &mut writes);
                push_gpr(&mut reads, rt);
                (reads, writes, false, true)
            }
            Instr::LdrSimd { addr, .. } => {
                addr_gpr_reads(addr, &mut reads, &mut writes);
                (reads, writes, false, false)
            }
            Instr::StrSimd { addr, .. } => {
                addr_gpr_reads(addr, &mut reads, &mut writes);
                (reads, writes, false, true)
            }
            _ => (reads, writes, false, false),
        },
        RelocExpect::AdrAnchor { .. } => {
            if let Instr::Adr { rd, .. } = mi.inst {
                push_gpr(&mut writes, rd);
            }
            (reads, writes, false, false)
        }
        RelocExpect::JumpTable { .. } => {
            if let Instr::Br(rn) = mi.inst {
                push_gpr(&mut reads, rn);
            }
            (reads, writes, false, false)
        }
        RelocExpect::StackProbeLoop { lim_reg, .. } => {
            push_gpr(&mut reads, Reg::Gpr(*lim_reg));
            (reads, writes, false, true)
        }
        RelocExpect::None => {
            let mut side_effect = false;
            match mi.inst {
                Instr::Nop
                | Instr::Hint { .. }
                | Instr::Prfm { .. }
                | Instr::PrfmLit { .. }
                | Instr::B(_)
                | Instr::Bl(_)
                | Instr::BCond(_, _) => {}
                Instr::Barrier { .. } => {
                    side_effect = true;
                }
                Instr::LdarStlr {
                    is_load, rn, rt, ..
                } => {
                    push_gpr(&mut reads, rn);
                    if is_load {
                        push_gpr(&mut writes, rt);
                    } else {
                        push_gpr(&mut reads, rt);
                        side_effect = true;
                    }
                }
                Instr::Ldapr { rn, rt, .. } | Instr::Ldxr { rn, rt, .. } => {
                    push_gpr(&mut reads, rn);
                    push_gpr(&mut writes, rt);
                }
                Instr::Stxr { rs, rn, rt, .. } => {
                    push_gpr(&mut reads, rn);
                    push_gpr(&mut reads, rt);
                    push_gpr(&mut writes, rs);
                    side_effect = true;
                }
                Instr::AtomicRmw { rs, rn, rt, .. } => {
                    push_gpr(&mut reads, rn);
                    push_gpr(&mut reads, rs);
                    push_gpr(&mut writes, rt);
                    side_effect = true;
                }
                Instr::Cas { rs, rn, rt, .. } => {
                    push_gpr(&mut reads, rn);
                    push_gpr(&mut reads, rs);
                    push_gpr(&mut reads, rt);
                    push_gpr(&mut writes, rs);
                    side_effect = true;
                }
                Instr::Adr { rd, .. } => push_gpr(&mut writes, rd),
                Instr::AddSubImm { rd, rn, .. } | Instr::LogicalImm { rd, rn, .. } => {
                    push_gpr(&mut reads, rn);
                    push_gpr(&mut writes, rd);
                }
                Instr::AddSubShift { rd, rn, rm, .. }
                | Instr::AddSubExt { rd, rn, rm, .. }
                | Instr::AddSubCarry { rd, rn, rm, .. }
                | Instr::LogicalShift { rd, rn, rm, .. }
                | Instr::CondSelect { rd, rn, rm, .. }
                | Instr::DataProc2 { rd, rn, rm, .. }
                | Instr::Extr { rd, rn, rm, .. } => {
                    push_gpr(&mut reads, rn);
                    push_gpr(&mut reads, rm);
                    push_gpr(&mut writes, rd);
                }
                Instr::CondCompareReg { rn, rm, .. } => {
                    push_gpr(&mut reads, rn);
                    push_gpr(&mut reads, rm);
                }
                Instr::CondCompareImm { rn, .. } => push_gpr(&mut reads, rn),
                Instr::MoveWide { op, rd, .. } => {
                    if op == MoveWideOp::MOVK {
                        push_gpr(&mut reads, rd);
                    }
                    push_gpr(&mut writes, rd);
                }
                Instr::DataProc1 { rd, rn, .. } => {
                    push_gpr(&mut reads, rn);
                    push_gpr(&mut writes, rd);
                }
                Instr::DataProc3 { rd, rn, rm, ra, .. } => {
                    push_gpr(&mut reads, rn);
                    push_gpr(&mut reads, rm);
                    push_gpr(&mut reads, ra);
                    push_gpr(&mut writes, rd);
                }
                Instr::Bitfield { op, rd, rn, .. } => {
                    push_gpr(&mut reads, rn);
                    if op == BitfieldOp::BFM {
                        push_gpr(&mut reads, rd);
                    }
                    push_gpr(&mut writes, rd);
                }
                Instr::Ldr { rt, addr, .. } => {
                    addr_gpr_reads(addr, &mut reads, &mut writes);
                    push_gpr(&mut writes, rt);
                }
                Instr::Str { rt, addr, .. } => {
                    addr_gpr_reads(addr, &mut reads, &mut writes);
                    push_gpr(&mut reads, rt);
                    let is_frame_store = matches!(
                        addr,
                        AddrMode::Offset(Reg::Sp | Reg::Gpr(29), _)
                            | AddrMode::UnscaledOffset(Reg::Sp | Reg::Gpr(29), _)
                            | AddrMode::PreIndex(Reg::Sp, _)
                            | AddrMode::PostIndex(Reg::Sp, _)
                    );
                    if !is_frame_store {
                        side_effect = true;
                    }
                }
                Instr::Stp { rt1, rt2, addr, .. } => {
                    addr_gpr_reads(addr, &mut reads, &mut writes);
                    push_gpr(&mut reads, rt1);
                    push_gpr(&mut reads, rt2);
                    let is_frame_store = matches!(
                        addr,
                        AddrMode::Offset(Reg::Sp | Reg::Gpr(29), _)
                            | AddrMode::UnscaledOffset(Reg::Sp | Reg::Gpr(29), _)
                            | AddrMode::PreIndex(Reg::Sp, _)
                            | AddrMode::PostIndex(Reg::Sp, _)
                    );
                    if !is_frame_store {
                        side_effect = true;
                    }
                }
                Instr::Ldp { rt1, rt2, addr, .. } => {
                    addr_gpr_reads(addr, &mut reads, &mut writes);
                    push_gpr(&mut writes, rt1);
                    push_gpr(&mut writes, rt2);
                }
                Instr::LdrSimd { addr, .. } | Instr::LdpSimd { addr, .. } => {
                    addr_gpr_reads(addr, &mut reads, &mut writes);
                }
                Instr::StrSimd { addr, .. } | Instr::StpSimd { addr, .. } => {
                    addr_gpr_reads(addr, &mut reads, &mut writes);
                    let is_frame_store = matches!(
                        addr,
                        AddrMode::Offset(Reg::Sp | Reg::Gpr(29), _)
                            | AddrMode::UnscaledOffset(Reg::Sp | Reg::Gpr(29), _)
                            | AddrMode::PreIndex(Reg::Sp, _)
                            | AddrMode::PostIndex(Reg::Sp, _)
                    );
                    if !is_frame_store {
                        side_effect = true;
                    }
                }
                Instr::FmovGprVec {
                    opcode, rn, rd, ..
                } => {
                    if opcode == 0b110 {
                        push_gpr(&mut writes, Reg::from_zr(rd as u32));
                    } else if opcode == 0b111 {
                        push_gpr(&mut reads, Reg::from_zr(rn as u32));
                    }
                }
                Instr::SimdInsDup {
                    q,
                    op,
                    imm5,
                    imm4,
                    rn,
                    rd,
                } => match crate::fn_lift::simd::classify_simd_ins_dup(q, op, imm5, imm4) {
                    Some(
                        crate::fn_lift::simd::SimdInsDupKind::DupGpr
                        | crate::fn_lift::simd::SimdInsDupKind::InsGpr,
                    ) => {
                        push_gpr(&mut reads, Reg::from_zr(rn as u32));
                    }
                    Some(crate::fn_lift::simd::SimdInsDupKind::MoveToGpr { .. }) => {
                        push_gpr(&mut writes, Reg::from_zr(rd as u32));
                    }
                    _ => {}
                },
                Instr::St1SinglePost { rm, rn, .. } => {
                    push_gpr(&mut reads, rn);
                    if rm != 31 {
                        push_gpr(&mut reads, Reg::from_zr(rm as u32));
                    }
                    push_gpr(&mut writes, rn);
                    side_effect = true;
                }
                Instr::SimdLdSt1Single {
                    is_load,
                    post_idx,
                    rm,
                    rn,
                    ..
                }
                | Instr::SimdLdStSingle {
                    is_load,
                    post_idx,
                    rm,
                    rn,
                    ..
                }
                | Instr::SimdLdSt1Multi {
                    is_load,
                    post_idx,
                    rm,
                    rn,
                    ..
                }
                | Instr::SimdLdStMulti {
                    is_load,
                    post_idx,
                    rm,
                    rn,
                    ..
                } => {
                    push_gpr(&mut reads, rn);
                    if post_idx {
                        if rm != 31 {
                            push_gpr(&mut reads, Reg::from_zr(rm as u32));
                        }
                        push_gpr(&mut writes, rn);
                    }
                    if !is_load {
                        side_effect = true;
                    }
                }
                Instr::SimdLd1r {
                    rn, post_idx, rm, ..
                }
                | Instr::SimdLd4r {
                    rn, post_idx, rm, ..
                } => {
                    push_gpr(&mut reads, rn);
                    if post_idx {
                        if rm != 31 {
                            push_gpr(&mut reads, Reg::from_zr(rm as u32));
                        }
                        push_gpr(&mut writes, rn);
                    }
                }
                Instr::SimdImmShift { .. }
                | Instr::SimdThreeSame { .. }
                | Instr::SimdTwoRegMisc { .. }
                | Instr::SimdAcrossLanes { .. }
                | Instr::SimdPermute { .. }
                | Instr::SimdExt { .. }
                | Instr::SimdTbl { .. }
                | Instr::SimdAddpScalar { .. }
                | Instr::SimdDupScalar { .. }
                | Instr::SimdShlScalar { .. }
                | Instr::SimdPmull { .. }
                | Instr::SimdThreeDiff { .. } => {}
                Instr::Ret(rn) | Instr::Br(rn) | Instr::Blr(rn) => push_gpr(&mut reads, rn),
                Instr::Cbz { rt, .. } | Instr::Tbz { rt, .. } => push_gpr(&mut reads, rt),
            }
            (reads, writes, false, side_effect)
        }
    }
}

/// Returns `true` when `mi` only reads GPRs to set flags or branch (`cbz`/`cbnz`/`tbz`/`tbnz`,
/// `cmp`/`cmn`/`tst`, `ccmp`/`ccmn`) without producing a derived register value or memory access.
fn is_pure_test_inst(mi: &FnMachInst) -> bool {
    if !matches!(mi.reloc, RelocExpect::None) {
        return false;
    }
    matches!(
        mi.inst,
        Instr::Cbz { .. }
            | Instr::Tbz { .. }
            | Instr::AddSubImm { rd: Reg::Xzr, .. }
            | Instr::AddSubShift { rd: Reg::Xzr, .. }
            | Instr::AddSubExt { rd: Reg::Xzr, .. }
            | Instr::LogicalImm { rd: Reg::Xzr, .. }
            | Instr::LogicalShift { rd: Reg::Xzr, .. }
            | Instr::CondCompareReg { .. }
            | Instr::CondCompareImm { .. }
    )
}

/// Compute backward GPR liveness (`live_in[bid]` and `live_out[bid]`) for `x0..x30` on `cfg`,
/// treating `ret_regs` as live-out at every `Ret` block. When `ignore_pure_tests` is `true`,
/// pure flag/branch validation reads (`cbz`/`tbz`/`cmp`/`tst`/`ccmp`) are excluded from uses.
fn compute_gpr_liveness_ex(
    cfg: &FnMachCfg,
    succs: &[Vec<usize>],
    ret_regs: &[u8],
    ignore_pure_tests: bool,
) -> (Vec<[bool; 31]>, Vec<[bool; 31]>) {
    let n = cfg.blocks.len();
    let mut blk_use = vec![[false; 31]; n];
    let mut blk_def = vec![[false; 31]; n];
    let mut is_ret = vec![false; n];

    for bid in 0..n {
        if cfg.blocks[bid].is_unreachable {
            continue;
        }
        for mi in &cfg.blocks[bid].insts {
            let (reads, writes, _, _) = inst_gpr_effects(mi);
            if !(ignore_pure_tests && is_pure_test_inst(mi)) {
                for r in reads {
                    if !blk_def[bid][r as usize] {
                        blk_use[bid][r as usize] = true;
                    }
                }
            }
            for w in writes {
                blk_def[bid][w as usize] = true;
            }
        }
        if let Some(term) = &cfg.blocks[bid].term {
            if matches!(term.inst, Instr::Ret(_)) {
                is_ret[bid] = true;
            }
            let (reads, writes, _, _) = inst_gpr_effects(term);
            if !(ignore_pure_tests && is_pure_test_inst(term)) {
                for r in reads {
                    if !blk_def[bid][r as usize] {
                        blk_use[bid][r as usize] = true;
                    }
                }
            }
            for w in writes {
                blk_def[bid][w as usize] = true;
            }
        }
    }

    let mut live_in = vec![[false; 31]; n];
    let mut live_out = vec![[false; 31]; n];
    loop {
        let mut changed = false;
        for bid in (0..n).rev() {
            if cfg.blocks[bid].is_unreachable {
                continue;
            }
            let mut out = [false; 31];
            if is_ret[bid] {
                for &r in ret_regs {
                    if r < 31 {
                        out[r as usize] = true;
                    }
                }
            }
            for &s in &succs[bid] {
                for r in 0..31 {
                    out[r] |= live_in[s][r];
                }
            }
            let mut new_in = blk_use[bid];
            for r in 0..31 {
                if out[r] && !blk_def[bid][r] {
                    new_in[r] = true;
                }
            }
            if out != live_out[bid] || new_in != live_in[bid] {
                live_out[bid] = out;
                live_in[bid] = new_in;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    (live_in, live_out)
}

/// Compute backward GPR liveness (`live_in[bid]` and `live_out[bid]`) for `x0..x30` on `cfg`,
/// treating `ret_regs` as live-out at every `Ret` block.
fn compute_gpr_liveness(
    cfg: &FnMachCfg,
    succs: &[Vec<usize>],
    ret_regs: &[u8],
) -> (Vec<[bool; 31]>, Vec<[bool; 31]>) {
    compute_gpr_liveness_ex(cfg, succs, ret_regs, false)
}

/// Backward reachability to any reachable `Ret` block without intervening overwrites for
/// `ret_regs`. Used to verify that a validated-then-returned write actually reaches a `ret`.
fn compute_reaches_ret(
    cfg: &FnMachCfg,
    succs: &[Vec<usize>],
    ret_regs: &[u8],
) -> (Vec<[bool; 31]>, Vec<[bool; 31]>) {
    let n = cfg.blocks.len();
    let mut blk_def = vec![[false; 31]; n];
    let mut is_ret = vec![false; n];

    for bid in 0..n {
        if cfg.blocks[bid].is_unreachable {
            continue;
        }
        for mi in &cfg.blocks[bid].insts {
            let (_, writes, _, _) = inst_gpr_effects(mi);
            for w in writes {
                blk_def[bid][w as usize] = true;
            }
        }
        if let Some(term) = &cfg.blocks[bid].term {
            if matches!(term.inst, Instr::Ret(_)) {
                is_ret[bid] = true;
            }
            let (_, writes, _, _) = inst_gpr_effects(term);
            for w in writes {
                blk_def[bid][w as usize] = true;
            }
        }
    }

    let mut reach_in = vec![[false; 31]; n];
    let mut reach_out = vec![[false; 31]; n];
    loop {
        let mut changed = false;
        for bid in (0..n).rev() {
            if cfg.blocks[bid].is_unreachable {
                continue;
            }
            let mut out = [false; 31];
            if is_ret[bid] {
                for &r in ret_regs {
                    if r < 31 {
                        out[r as usize] = true;
                    }
                }
            }
            for &s in &succs[bid] {
                for r in 0..31 {
                    out[r] |= reach_in[s][r];
                }
            }
            let mut new_in = [false; 31];
            for r in 0..31 {
                if out[r] && !blk_def[bid][r] {
                    new_in[r] = true;
                }
            }
            if out != reach_out[bid] || new_in != reach_in[bid] {
                reach_out[bid] = out;
                reach_in[bid] = new_in;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    (reach_in, reach_out)
}

/// Whether `mi` only uses `x0` as a non-writeback base pointer for storing OTHER data into
/// `[x0, #off]` (never loading from `[x0]`, never storing `x0` itself as the stored value,
/// and never modifying `x0`). Used to recognize allocator-and-initialize functions
/// (`bl alloc; cbz x0, oom; stp/str ..., [x0, #off]; ret`) where `x0` is the returned pointer
/// without false-positiving on void functions that look up an existing pointer and read/mutate it.
fn is_store_base_only_x0(mi: &FnMachInst) -> bool {
    if !matches!(mi.reloc, RelocExpect::None) {
        return false;
    }
    let is_x0_base = |addr: &AddrMode| {
        matches!(
            addr,
            AddrMode::Offset(Reg::Gpr(0), _) | AddrMode::UnscaledOffset(Reg::Gpr(0), _)
        )
    };
    match &mi.inst {
        Instr::Str { rt, addr, .. } => is_x0_base(addr) && *rt != Reg::Gpr(0),
        Instr::Stp { rt1, rt2, addr, .. } => {
            is_x0_base(addr) && *rt1 != Reg::Gpr(0) && *rt2 != Reg::Gpr(0)
        }
        Instr::StrSimd { addr, .. } | Instr::StpSimd { addr, .. } => is_x0_base(addr),
        _ => false,
    }
}

/// Backward dataflow on `x0` tracking:
/// - `non_init_out[bid]`: whether `x0` has any non-test, non-store-base-init use after block `bid`
///   before being overwritten (loads from `[x0]`, ALU/moves/escapes/calls).
/// - `store_init_out[bid]`: whether some path from the end of block `bid` performs at least one
///   store-base-only write through `[x0, #off]` before overwriting `x0`.
fn compute_x0_store_init_dataflow(
    cfg: &FnMachCfg,
    succs: &[Vec<usize>],
) -> (Vec<bool>, Vec<bool>) {
    let n = cfg.blocks.len();
    let mut blk_non_init = vec![false; n];
    let mut blk_store_init = vec![false; n];
    let mut blk_def = vec![false; n];

    for bid in 0..n {
        if cfg.blocks[bid].is_unreachable {
            continue;
        }
        for mi in &cfg.blocks[bid].insts {
            let (reads, writes, _, _) = inst_gpr_effects(mi);
            if !blk_def[bid] && reads.contains(&0) {
                if is_store_base_only_x0(mi) {
                    blk_store_init[bid] = true;
                } else if !is_pure_test_inst(mi) {
                    blk_non_init[bid] = true;
                }
            }
            if writes.contains(&0) {
                blk_def[bid] = true;
            }
        }
        if let Some(term) = &cfg.blocks[bid].term {
            let (reads, writes, _, _) = inst_gpr_effects(term);
            if !blk_def[bid] && reads.contains(&0) && !is_pure_test_inst(term) {
                blk_non_init[bid] = true;
            }
            if writes.contains(&0) {
                blk_def[bid] = true;
            }
        }
    }

    let mut non_init_in = vec![false; n];
    let mut non_init_out = vec![false; n];
    let mut store_init_in = vec![false; n];
    let mut store_init_out = vec![false; n];
    loop {
        let mut changed = false;
        for bid in (0..n).rev() {
            if cfg.blocks[bid].is_unreachable {
                continue;
            }
            let mut ni_out = false;
            let mut si_out = false;
            for &s in &succs[bid] {
                if !cfg.blocks[s].is_unreachable {
                    ni_out |= non_init_in[s];
                    si_out |= store_init_in[s];
                }
            }
            let ni_in = blk_non_init[bid] || (!blk_def[bid] && ni_out);
            let si_in = blk_store_init[bid] || (!blk_def[bid] && si_out);
            if ni_out != non_init_out[bid]
                || ni_in != non_init_in[bid]
                || si_out != store_init_out[bid]
                || si_in != store_init_in[bid]
            {
                non_init_out[bid] = ni_out;
                non_init_in[bid] = ni_in;
                store_init_out[bid] = si_out;
                store_init_in[bid] = si_in;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    (non_init_out, store_init_out)
}

/// Detect intra-procedural write evidence that `x0` and/or `x1` is produced as a return value:
/// - `x0`: either strictly dead-under-void (`!live_strict[0]`, preserving backwards compatibility),
///   a non-call write that reaches `ret` untouched with only pure flag/branch validation reads
///   (`!live_nt[0] && reach_ret[0]`), or a `ret_count >= 1` call whose returned pointer `x0` is
///   only tested and write-initialized via `[x0, #off]` stores (no loads/escapes) and reaches
///   `ret` untouched.
/// - `x1`: strictly dead-under-void and reaches `ret` untouched (`!live_strict[1] && reach_ret[1]`),
///   avoiding false 2-register return promotion on 1-register functions that test scratch values in `x1`.
fn detect_return_write_evidence(
    cfg: &FnMachCfg,
    succs: &[Vec<usize>],
    include_calls: bool,
) -> (bool, bool) {
    let n = cfg.blocks.len();
    let (_, live_out_strict) = compute_gpr_liveness(cfg, succs, &[]);
    let (_, live_out_non_test) = compute_gpr_liveness_ex(cfg, succs, &[], true);
    let (_, reach_out_ret) = compute_reaches_ret(cfg, succs, &[0, 1]);
    let (non_init_out_x0, store_init_out_x0) = compute_x0_store_init_dataflow(cfg, succs);

    let mut x0_ev = false;
    let mut x1_ev = false;

    for bid in 0..n {
        if cfg.blocks[bid].is_unreachable {
            continue;
        }
        let mut live_s = live_out_strict[bid];
        let mut live_nt = live_out_non_test[bid];
        let mut reach_ret = reach_out_ret[bid];
        let mut non_init_x0 = non_init_out_x0[bid];
        let mut store_init_x0 = store_init_out_x0[bid];

        if let Some(term) = &cfg.blocks[bid].term {
            let (reads, writes, _, _) = inst_gpr_effects(term);
            let skip_nt = is_pure_test_inst(term);
            for w in writes {
                live_s[w as usize] = false;
                live_nt[w as usize] = false;
                reach_ret[w as usize] = false;
                if w == 0 {
                    non_init_x0 = false;
                    store_init_x0 = false;
                }
            }
            for r in reads {
                live_s[r as usize] = true;
                if !skip_nt {
                    live_nt[r as usize] = true;
                    if r == 0 {
                        non_init_x0 = true;
                    }
                }
            }
        }
        let has_cbz_x0_term = matches!(
            cfg.blocks[bid].term.as_ref().map(|t| (&t.reloc, &t.inst)),
            Some((
                RelocExpect::None,
                Instr::Cbz {
                    rt: Reg::Gpr(0),
                    ..
                }
            ))
        );
        for mi in cfg.blocks[bid].insts.iter().rev() {
            let (reads, writes, is_call, _) = inst_gpr_effects(mi);
            let skip_nt = is_pure_test_inst(mi);
            let store_init = is_store_base_only_x0(mi);
            if is_call {
                if include_calls {
                    let rc = match mi.reloc {
                        RelocExpect::Call26 { ret_count, .. }
                        | RelocExpect::Call26Sret { ret_count, .. }
                        | RelocExpect::SelfCall { ret_count, .. }
                        | RelocExpect::Blr { ret_count, .. } => ret_count,
                        _ => 0,
                    };
                    if rc >= 1
                        && (!live_s[0]
                            || (has_cbz_x0_term && !live_nt[0] && reach_ret[0])
                            || (!non_init_x0 && store_init_x0 && reach_ret[0]))
                    {
                        x0_ev = true;
                    }
                    if rc >= 2 && !live_s[1] && reach_ret[1] {
                        x1_ev = true;
                    }
                }
            } else {
                // Constant immediate write to `x0`/`w0` (e.g. `mov w0, #1`) that reaches `RET`
                // unchanged is strong return-value evidence even when also stored locally
                // (e.g. `mov w0, #1; strb w0, [x19, #8]; ...; ret` when the compiler CSEs `return 1`
                // with a boolean flag store).
                let is_const_x0_write = matches!(
                    mi.inst,
                    Instr::MoveWide {
                        rd: Reg::Gpr(0),
                        ..
                    }
                );
                for &w in &writes {
                    if w == 0
                        && (!live_s[0]
                            || (!live_nt[0] && reach_ret[0])
                            || (is_const_x0_write && reach_ret[0]))
                    {
                        x0_ev = true;
                    } else if w == 1 && !live_s[1] && reach_ret[1] {
                        x1_ev = true;
                    }
                }
            }
            for w in writes {
                live_s[w as usize] = false;
                live_nt[w as usize] = false;
                reach_ret[w as usize] = false;
                if w == 0 {
                    non_init_x0 = false;
                    store_init_x0 = false;
                }
            }
            for r in reads {
                live_s[r as usize] = true;
                if !skip_nt {
                    live_nt[r as usize] = true;
                    if r == 0 {
                        if store_init {
                            store_init_x0 = true;
                        } else {
                            non_init_x0 = true;
                        }
                    }
                }
            }
        }
    }

    (x0_ev, x1_ev)
}

/// Detect an AAPCS64 variadic-function prologue (`va_list` register save area) that spills
/// `q0..q7` and a contiguous suffix `x{k}..x7` to the stack frame before any call. Returns
/// `Some(k)` (the fixed GPR argument count) so callers do not inherit all 8 argument registers.
fn detect_varargs_fixed_args(cfg: &FnMachCfg) -> Option<usize> {
    let is_frame_addr = |addr: AddrMode| {
        matches!(
            addr,
            AddrMode::Offset(Reg::Sp | Reg::Gpr(29), _)
                | AddrMode::UnscaledOffset(Reg::Sp | Reg::Gpr(29), _)
                | AddrMode::PreIndex(Reg::Sp, _)
        )
    };
    let scan_block = |bid: usize| -> Option<usize> {
        let blk = cfg.blocks.get(bid)?;
        if blk.is_unreachable {
            return None;
        }
        let mut gpr_saved = [false; 8];
        let mut gpr_used_non_save = [false; 8];
        let mut gpr_written = [false; 8];
        let mut simd_saved = [false; 8];

        for mi in &blk.insts {
            let (reads, writes, is_call, _) = inst_gpr_effects(mi);
            if is_call {
                break;
            }
            match mi.inst {
                Instr::Str {
                    mw: MemWidth::X64,
                    rt: Reg::Gpr(r),
                    addr,
                } if r < 8 && is_frame_addr(addr) => {
                    if !gpr_written[r as usize] {
                        gpr_saved[r as usize] = true;
                    }
                }
                Instr::Stp {
                    w: RegWidth::W64,
                    rt1,
                    rt2,
                    addr,
                } if is_frame_addr(addr) => {
                    for rt in [rt1, rt2] {
                        if let Reg::Gpr(r) = rt {
                            if r < 8 && !gpr_written[r as usize] {
                                gpr_saved[r as usize] = true;
                            }
                        }
                    }
                }
                Instr::StrSimd { vt, addr, .. } if vt < 8 && is_frame_addr(addr) => {
                    simd_saved[vt as usize] = true;
                }
                Instr::StpSimd { vt1, vt2, addr, .. } if is_frame_addr(addr) => {
                    if vt1 < 8 {
                        simd_saved[vt1 as usize] = true;
                    }
                    if vt2 < 8 {
                        simd_saved[vt2 as usize] = true;
                    }
                }
                _ => {
                    for r in reads {
                        if r < 8 && !gpr_written[r as usize] {
                            gpr_used_non_save[r as usize] = true;
                        }
                    }
                    for w in writes {
                        if w < 8 {
                            gpr_written[w as usize] = true;
                        }
                    }
                }
            }
        }

        if simd_saved.iter().all(|&b| b) && gpr_saved[7] {
            let tail = (0..8)
                .rev()
                .take_while(|&r| gpr_saved[r] && !gpr_used_non_save[r])
                .count();
            if tail > 0 {
                return Some(8 - tail);
            }
        }
        None
    };

    if let Some(fixed) = scan_block(cfg.entry) {
        return Some(fixed);
    }
    // Also check a single direct successor when the entry block only guards `va_start`
    // behind an early-return check.
    let entry_blk = cfg.blocks.get(cfg.entry)?;
    if entry_blk
        .insts
        .iter()
        .all(|mi| !inst_gpr_effects(mi).2)
    {
        for bid in 0..cfg.blocks.len() {
            if bid != cfg.entry {
                if let Some(fixed) = scan_block(bid) {
                    return Some(fixed);
                }
            }
        }
    }
    None
}

// ============================================================================
// Caller-site static call-signature inference (direct & indirect)
// ============================================================================

#[derive(Clone, Copy, PartialEq, Eq)]
struct CallPrepState {
    /// Guaranteed materializable GPR (neither `Undef`, `SavedCallee`, nor `SymPage`).
    valid: [bool; 31],
    /// `x0..x8` written since entry/last call and NOT yet read by any instruction.
    dead_written: [bool; 9],
    /// `x0..x30` currently holding a stack-frame address (`sp + imm` / `x29 + imm`).
    sp_derived: [bool; 31],
    /// `x0..x30` currently holding the same value as `x0` (entry or last write to `x0`).
    holds_x0: [bool; 31],
    /// `x0..x30` currently holding a vtable pointer loaded from `[x0]` (offset 0) while `x0` is
    /// unmodified.
    vtable_ptr_x0: [bool; 31],
    /// `x0..x30` currently holding a virtual method pointer loaded from `[vtable_ptr_x0 + imm]`
    /// while `x0` is unmodified (C++ `[x0]` vtable dispatch passes `x0` as `this`).
    vtable_fn_x0: [bool; 31],
}

impl CallPrepState {
    fn entry() -> Self {
        let mut valid = [false; 31];
        for slot in &mut valid[0..8] {
            *slot = true;
        }
        let mut holds_x0 = [false; 31];
        holds_x0[0] = true;
        Self {
            valid,
            dead_written: [false; 9],
            sp_derived: [false; 31],
            holds_x0,
            vtable_ptr_x0: [false; 31],
            vtable_fn_x0: [false; 31],
        }
    }

    fn clear_x0_lineage(&mut self) {
        self.holds_x0 = [false; 31];
        self.holds_x0[0] = self.valid[0];
        self.vtable_ptr_x0 = [false; 31];
        self.vtable_fn_x0 = [false; 31];
    }

    fn clear_reg_vtable(&mut self, r: usize) {
        if r == 0 {
            self.clear_x0_lineage();
        } else if r < 31 {
            self.holds_x0[r] = false;
            self.vtable_ptr_x0[r] = false;
            self.vtable_fn_x0[r] = false;
        }
    }

    fn join_with(&mut self, other: &Self) -> bool {
        let mut changed = false;
        for i in 0..31 {
            if self.valid[i] && !other.valid[i] {
                self.valid[i] = false;
                changed = true;
            }
            if !self.sp_derived[i] && other.sp_derived[i] {
                self.sp_derived[i] = true;
                changed = true;
            }
            if self.holds_x0[i] && !other.holds_x0[i] {
                self.holds_x0[i] = false;
                changed = true;
            }
            if self.vtable_ptr_x0[i] && !other.vtable_ptr_x0[i] {
                self.vtable_ptr_x0[i] = false;
                changed = true;
            }
            if self.vtable_fn_x0[i] && !other.vtable_fn_x0[i] {
                self.vtable_fn_x0[i] = false;
                changed = true;
            }
        }
        for i in 0..9 {
            if !self.dead_written[i] && other.dead_written[i] {
                self.dead_written[i] = true;
                changed = true;
            }
        }
        changed
    }

    fn step(&mut self, mi: &FnMachInst) {
        let (reads, writes, is_call, _) = inst_gpr_effects(mi);
        // Any GPR read consumes a pending dead write in `x0..x8`.
        for r in &reads {
            if (*r as usize) < 9 {
                self.dead_written[*r as usize] = false;
            }
        }

        if is_call {
            for i in 0..=18 {
                self.valid[i] = false;
                self.sp_derived[i] = false;
            }
            self.valid[30] = false;
            self.sp_derived[30] = false;
            self.dead_written = [false; 9];
            let rc = match mi.reloc {
                RelocExpect::Call26 { ret_count, .. }
                | RelocExpect::Call26Sret { ret_count, .. }
                | RelocExpect::SelfCall { ret_count, .. }
                | RelocExpect::Blr { ret_count, .. } => ret_count,
                _ => 1,
            };
            if rc >= 1 {
                self.valid[0] = true;
            }
            if rc >= 2 {
                self.valid[1] = true;
            }
            self.clear_x0_lineage();
            return;
        }

        match &mi.reloc {
            RelocExpect::AdrpPage { rd, .. } | RelocExpect::AdrGotPage { rd, .. } => {
                if let Reg::Gpr(d) = *rd {
                    if d < 31 {
                        self.valid[d as usize] = false;
                        self.sp_derived[d as usize] = false;
                        if d < 9 {
                            self.dead_written[d as usize] = false;
                        }
                        self.clear_reg_vtable(d as usize);
                    }
                }
            }
            RelocExpect::AdrpAdd { rd, .. } => {
                if *rd < 31 {
                    self.valid[*rd as usize] = true;
                    self.sp_derived[*rd as usize] = false;
                    if *rd < 9 {
                        self.dead_written[*rd as usize] = true;
                    }
                    self.clear_reg_vtable(*rd as usize);
                }
            }
            RelocExpect::GotPair { rd, .. } => {
                if *rd < 31 {
                    self.valid[*rd as usize] = true;
                    self.sp_derived[*rd as usize] = false;
                    if *rd < 8 {
                        self.dead_written[*rd as usize] = true;
                    } else if *rd == 8 {
                        // A GOT-loaded symbol pointer in x8 is a global/weak target address,
                        // never an AAPCS64 indirect-result (`sret`) buffer pointer.
                        self.dead_written[8] = false;
                    }
                    self.clear_reg_vtable(*rd as usize);
                }
            }
            RelocExpect::AddLo12 { rd, .. } => {
                if let Reg::Gpr(d) = *rd {
                    if d < 31 {
                        self.valid[d as usize] = true;
                        self.sp_derived[d as usize] = false;
                        if d < 9 {
                            self.dead_written[d as usize] = true;
                        }
                        self.clear_reg_vtable(d as usize);
                    }
                }
            }
            RelocExpect::Ld64GotLo12 { rt: rd, .. } => {
                if let Reg::Gpr(d) = *rd {
                    if d < 31 {
                        self.valid[d as usize] = true;
                        self.sp_derived[d as usize] = false;
                        if d < 8 {
                            self.dead_written[d as usize] = true;
                        } else if d == 8 {
                            self.dead_written[8] = false;
                        }
                        self.clear_reg_vtable(d as usize);
                    }
                }
            }
            RelocExpect::LdstLo12 { .. } => {
                if let Instr::Ldr { rw, rt: Reg::Gpr(d), .. } = mi.inst {
                    if d < 31 {
                        self.valid[d as usize] = true;
                        self.sp_derived[d as usize] = false;
                        if d < 8 {
                            self.dead_written[d as usize] = true;
                        } else if d == 8 {
                            self.dead_written[8] = rw != RegWidth::W32;
                        }
                        self.clear_reg_vtable(d as usize);
                    }
                }
            }
            RelocExpect::AdrAnchor { .. } => {
                if let Instr::Adr { rd: Reg::Gpr(d), .. } = mi.inst {
                    if d < 31 {
                        self.valid[d as usize] = false;
                        self.sp_derived[d as usize] = false;
                        if d < 9 {
                            self.dead_written[d as usize] = false;
                        }
                        self.clear_reg_vtable(d as usize);
                    }
                }
            }
            RelocExpect::Jump26 { .. }
            | RelocExpect::Jump26Sret { .. }
            | RelocExpect::SelfTailCall { .. }
            | RelocExpect::TailBr { .. }
            | RelocExpect::JumpTable { .. }
            | RelocExpect::Call26 { .. }
            | RelocExpect::Call26Sret { .. }
            | RelocExpect::SelfCall { .. }
            | RelocExpect::Blr { .. }
            | RelocExpect::StackProbeLoop { .. } => {}
            RelocExpect::None => {
                // Track `mov xd, xm` validity/sp/vtable propagation specially.
                if let Instr::LogicalShift {
                    w: RegWidth::W64,
                    op: LogicalOp::ORR,
                    rd: Reg::Gpr(d),
                    rn: Reg::Xzr,
                    rm,
                    sh: ShiftType::LSL,
                    amt: 0,
                } = mi.inst
                {
                    if d < 31 {
                        let (v, sp, h0, vp, vf) = match rm {
                            Reg::Xzr => (true, false, false, false, false),
                            Reg::Sp => (true, true, false, false, false),
                            Reg::Gpr(m) if m < 31 => (
                                self.valid[m as usize],
                                self.sp_derived[m as usize],
                                self.holds_x0[m as usize],
                                self.vtable_ptr_x0[m as usize],
                                self.vtable_fn_x0[m as usize],
                            ),
                            _ => (false, false, false, false, false),
                        };
                        self.valid[d as usize] = v;
                        self.sp_derived[d as usize] = sp;
                        if d < 9 {
                            self.dead_written[d as usize] = v;
                        }
                        if d == 0 {
                            if !h0 {
                                self.clear_x0_lineage();
                            }
                        } else {
                            self.holds_x0[d as usize] = h0;
                            self.vtable_ptr_x0[d as usize] = vp;
                            self.vtable_fn_x0[d as usize] = vf;
                        }
                        return;
                    }
                }
                // Track two-level C++ `[x0]` vtable dispatch (`ldr xT, [x0]` -> `ldr xM, [xT, #imm]`).
                if let Instr::Ldr {
                    rw: RegWidth::W64,
                    mw: MemWidth::X64,
                    signed: false,
                    rt: Reg::Gpr(d),
                    addr:
                        AddrMode::Offset(Reg::Gpr(n), imm)
                        | AddrMode::UnscaledOffset(Reg::Gpr(n), imm),
                } = mi.inst
                {
                    if d < 31 && n < 31 {
                        let is_vptr = imm == 0 && self.holds_x0[n as usize] && self.valid[0];
                        let is_vfn = self.vtable_ptr_x0[n as usize]
                            && self.valid[0]
                            && (imm as i64) >= 0
                            && (imm % 8) == 0;
                        self.valid[d as usize] = true;
                        self.sp_derived[d as usize] = false;
                        if d < 9 {
                            self.dead_written[d as usize] = true;
                        }
                        if d == 0 {
                            self.clear_x0_lineage();
                        } else {
                            self.holds_x0[d as usize] = false;
                            self.vtable_ptr_x0[d as usize] = is_vptr;
                            self.vtable_fn_x0[d as usize] = is_vfn;
                        }
                        return;
                    }
                }
                // Track `add xd, sp/#x29, #imm` stack-derived addresses.
                if let Instr::AddSubImm {
                    w: RegWidth::W64,
                    rd: Reg::Gpr(d),
                    rn,
                    ..
                } = mi.inst
                {
                    if d < 31 {
                        let is_sp = match rn {
                            Reg::Sp => true,
                            Reg::Gpr(n) if n < 31 => self.sp_derived[n as usize],
                            _ => false,
                        };
                        self.valid[d as usize] = true;
                        self.sp_derived[d as usize] = is_sp;
                        if d < 9 {
                            self.dead_written[d as usize] = true;
                        }
                        self.clear_reg_vtable(d as usize);
                        return;
                    }
                }
                let writes_w8_32 = matches!(
                    mi.inst,
                    Instr::Ldr { rw: RegWidth::W32, rt: Reg::Gpr(8), .. }
                        | Instr::Ldp { w: RegWidth::W32, rt1: Reg::Gpr(8), .. }
                        | Instr::Ldp { w: RegWidth::W32, rt2: Reg::Gpr(8), .. }
                        | Instr::AddSubImm { w: RegWidth::W32, rd: Reg::Gpr(8), .. }
                        | Instr::AddSubShift { w: RegWidth::W32, rd: Reg::Gpr(8), .. }
                        | Instr::AddSubExt { w: RegWidth::W32, rd: Reg::Gpr(8), .. }
                        | Instr::LogicalImm { w: RegWidth::W32, rd: Reg::Gpr(8), .. }
                        | Instr::LogicalShift { w: RegWidth::W32, rd: Reg::Gpr(8), .. }
                        | Instr::MoveWide { w: RegWidth::W32, rd: Reg::Gpr(8), .. }
                        | Instr::Bitfield { w: RegWidth::W32, rd: Reg::Gpr(8), .. }
                        | Instr::CondSelect { w: RegWidth::W32, rd: Reg::Gpr(8), .. }
                        | Instr::DataProc1 { w: RegWidth::W32, rd: Reg::Gpr(8), .. }
                        | Instr::DataProc2 { w: RegWidth::W32, rd: Reg::Gpr(8), .. }
                        | Instr::DataProc3 { w: RegWidth::W32, rd: Reg::Gpr(8), .. }
                        | Instr::Extr { w: RegWidth::W32, rd: Reg::Gpr(8), .. }
                        | Instr::AddSubCarry { w: RegWidth::W32, rd: Reg::Gpr(8), .. }
                        | Instr::Stxr { rs: Reg::Gpr(8), .. }
                        | Instr::FmovGprVec { sf: false, opcode: 0b110, rd: 8, .. }
                ) || matches!(
                    mi.inst,
                    Instr::LdarStlr { sz, is_load: true, rt: Reg::Gpr(8), .. }
                        | Instr::Ldapr { sz, rt: Reg::Gpr(8), .. }
                        | Instr::Ldxr { sz, rt: Reg::Gpr(8), .. }
                        | Instr::AtomicRmw { sz, rt: Reg::Gpr(8), .. }
                        | Instr::Cas { sz, rs: Reg::Gpr(8), .. }
                        if sz != MemWidth::X64
                ) || matches!(
                    mi.inst,
                    Instr::SimdInsDup { q, op, imm5, imm4, rd: 8, .. }
                        if matches!(
                            crate::fn_lift::simd::classify_simd_ins_dup(q, op, imm5, imm4),
                            Some(crate::fn_lift::simd::SimdInsDupKind::MoveToGpr { is64: false })
                        )
                );
                for w in writes {
                    self.valid[w as usize] = true;
                    self.sp_derived[w as usize] = false;
                    if w < 8 {
                        self.dead_written[w as usize] = true;
                    } else if w == 8 {
                        // AAPCS64 `sret` passes a 64-bit buffer pointer in `x8`; a 32-bit scratch
                        // write to `w8` (e.g. `ldrb w8`, `mov w8, #1`) is never an `sret` pointer.
                        self.dead_written[8] = !writes_w8_32;
                    }
                    self.clear_reg_vtable(w as usize);
                }
            }
        }
    }
}

#[derive(Clone, Copy, Default)]
struct DirectSiteInf {
    args: usize,
    max_args: usize,
    strict_rets: usize,
    fwd_rets: usize,
    uses_sret: bool,
}

struct PostCallRets {
    /// Strict intra-procedural post-call reads of `x0` / `x1` (`ret_regs = []`).
    direct_strict: BTreeMap<TargetRef, usize>,
    /// Post-call reads including `ret` forwarding (for `Static` unknown callees).
    direct_fwd: BTreeMap<TargetRef, usize>,
    /// Per `blr` byte offset: strict intra-procedural post-call reads of `x0` / `x1`.
    blr_strict: BTreeMap<usize, usize>,
    /// Per `blr` byte offset: inferred return count including `ret` forwarding.
    blr_fwd: BTreeMap<usize, usize>,
}

struct CallPrepSummary {
    direct_k_max: BTreeMap<TargetRef, usize>,
    direct_k_dead: BTreeMap<TargetRef, usize>,
    direct_sret: BTreeMap<TargetRef, bool>,
    blr_k: BTreeMap<usize, usize>,
    blr_sret: BTreeMap<usize, bool>,
    tail_br: BTreeMap<usize, usize>,
}

/// Forward dataflow pass computing `(k_dead, k_max, uses_sret)` at every call / tail-call site.
fn infer_call_prep(cfg: &FnMachCfg, succs: &[Vec<usize>]) -> CallPrepSummary {
    let n = cfg.blocks.len();
    let mut in_st: Vec<Option<CallPrepState>> = vec![None; n];
    in_st[cfg.entry] = Some(CallPrepState::entry());
    loop {
        let mut changed = false;
        for bid in 0..n {
            let Some(mut st) = in_st[bid] else { continue };
            if cfg.blocks[bid].is_unreachable {
                continue;
            }
            for mi in &cfg.blocks[bid].insts {
                st.step(mi);
            }
            if let Some(term) = &cfg.blocks[bid].term {
                st.step(term);
            }
            for &s in &succs[bid] {
                match &mut in_st[s] {
                    None => {
                        in_st[s] = Some(st);
                        changed = true;
                    }
                    Some(prev) => {
                        if prev.join_with(&st) {
                            changed = true;
                        }
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    let infer_k = |st: &CallPrepState| -> (usize, usize) {
        let k_max = (0..8).take_while(|&i| st.valid[i]).count();
        let k_dead = (0..k_max)
            .filter(|&i| st.dead_written[i] || st.sp_derived[i])
            .map(|i| i + 1)
            .max()
            .unwrap_or(0);
        (k_dead, k_max)
    };

    let mut direct_k_max: BTreeMap<TargetRef, usize> = BTreeMap::new();
    let mut direct_k_dead: BTreeMap<TargetRef, usize> = BTreeMap::new();
    let mut direct_sret: BTreeMap<TargetRef, bool> = BTreeMap::new();
    let mut blr_k = BTreeMap::new();
    let mut blr_sret = BTreeMap::new();
    let mut tail_br = BTreeMap::new();

    for bid in 0..n {
        let Some(mut st) = in_st[bid] else { continue };
        if cfg.blocks[bid].is_unreachable {
            continue;
        }
        let mut inst_off = cfg.blocks[bid].start_off;
        for mi in &cfg.blocks[bid].insts {
            match &mi.reloc {
                RelocExpect::Call26 { target, addend, .. }
                | RelocExpect::Call26Sret { target, addend, .. } => {
                    let (kd, km) = infer_k(&st);
                    let site_sret = st.valid[8] && st.dead_written[8];
                    let eff = fn_lift::effective_call_target(target, *addend)
                        .unwrap_or_else(|| target.clone());
                    direct_k_max
                        .entry(eff.clone())
                        .and_modify(|e| *e = (*e).min(km))
                        .or_insert(km);
                    direct_k_dead
                        .entry(eff.clone())
                        .and_modify(|e| *e = (*e).max(kd))
                        .or_insert(kd);
                    direct_sret
                        .entry(eff)
                        .and_modify(|e| *e &= site_sret)
                        .or_insert(site_sret);
                }
                RelocExpect::SelfCall { sym_id, .. } => {
                    if let Some(sig) = cfg.sym_sigs.get(*sym_id) {
                        let (kd, km) = infer_k(&st);
                        let site_sret = st.valid[8] && st.dead_written[8];
                        direct_k_max
                            .entry(sig.target.clone())
                            .and_modify(|e| *e = (*e).min(km))
                            .or_insert(km);
                        direct_k_dead
                            .entry(sig.target.clone())
                            .and_modify(|e| *e = (*e).max(kd))
                            .or_insert(kd);
                        direct_sret
                            .entry(sig.target.clone())
                            .and_modify(|e| *e &= site_sret)
                            .or_insert(site_sret);
                    }
                }
                RelocExpect::Blr { .. } => {
                    let (mut kd, km) = infer_k(&st);
                    let target_is_x8 = matches!(mi.inst, Instr::Blr(Reg::Gpr(8)));
                    if let Instr::Blr(Reg::Gpr(r)) = mi.inst {
                        if r < 31 && st.vtable_fn_x0[r as usize] && st.valid[0] {
                            kd = kd.max(1);
                        }
                    }
                    let site_sret = !target_is_x8 && st.valid[8] && st.dead_written[8];
                    blr_k.insert(inst_off, kd.min(km));
                    blr_sret.insert(inst_off, site_sret);
                }
                _ => {}
            }
            st.step(mi);
            inst_off += mi.byte_len();
        }
        if let Some(term) = &cfg.blocks[bid].term {
            match &term.reloc {
                RelocExpect::Jump26 { target, addend, .. }
                | RelocExpect::Jump26Sret { target, addend, .. }
                | RelocExpect::Call26 { target, addend, .. }
                | RelocExpect::Call26Sret { target, addend, .. } => {
                    let (kd, km) = infer_k(&st);
                    let site_sret = st.valid[8] && st.dead_written[8];
                    let eff = fn_lift::effective_call_target(target, *addend)
                        .unwrap_or_else(|| target.clone());
                    direct_k_max
                        .entry(eff.clone())
                        .and_modify(|e| *e = (*e).min(km))
                        .or_insert(km);
                    direct_k_dead
                        .entry(eff.clone())
                        .and_modify(|e| *e = (*e).max(kd))
                        .or_insert(kd);
                    direct_sret
                        .entry(eff)
                        .and_modify(|e| *e &= site_sret)
                        .or_insert(site_sret);
                }
                RelocExpect::SelfTailCall { sym_id, .. } => {
                    if let Some(sig) = cfg.sym_sigs.get(*sym_id) {
                        let (kd, km) = infer_k(&st);
                        let site_sret = st.valid[8] && st.dead_written[8];
                        direct_k_max
                            .entry(sig.target.clone())
                            .and_modify(|e| *e = (*e).min(km))
                            .or_insert(km);
                        direct_k_dead
                            .entry(sig.target.clone())
                            .and_modify(|e| *e = (*e).max(kd))
                            .or_insert(kd);
                        direct_sret
                            .entry(sig.target.clone())
                            .and_modify(|e| *e &= site_sret)
                            .or_insert(site_sret);
                    }
                }
                RelocExpect::TailBr { .. } => {
                    let (mut kd, km) = infer_k(&st);
                    if let Instr::Br(Reg::Gpr(r)) = term.inst {
                        if r < 31 && st.vtable_fn_x0[r as usize] && st.valid[0] {
                            kd = kd.max(1);
                        }
                    }
                    tail_br.insert(cfg.blocks[bid].term_off(), kd.min(km));
                }
                _ => {}
            }
        }
    }

    CallPrepSummary {
        direct_k_max,
        direct_k_dead,
        direct_sret,
        blr_k,
        blr_sret,
        tail_br,
    }
}

/// Backward liveness for post-call return-register consumption (`x0`, `x1`), probing
/// `ret_regs = []` (strict intra-procedural reads), `&[0]` (1-reg return forwarding), and
/// `&[0, 1]` (2-reg return forwarding gated on caller `x1` return evidence).
fn infer_post_call_rets(
    cfg: &FnMachCfg,
    succs: &[Vec<usize>],
    include_calls_for_evidence: bool,
    known_ret_count: Option<usize>,
) -> PostCallRets {
    let n = cfg.blocks.len();
    let (_, live_out_void) = compute_gpr_liveness(cfg, succs, &[]);
    let (_, live_out_x0) = compute_gpr_liveness(cfg, succs, &[0]);
    let (_, live_out_x01) = compute_gpr_liveness(cfg, succs, &[0, 1]);
    let (_, ev1) = detect_return_write_evidence(cfg, succs, include_calls_for_evidence);
    let caller_has_x1_ev = known_ret_count.map_or(ev1, |rc| rc >= 2);

    let mut direct_strict: BTreeMap<TargetRef, usize> = BTreeMap::new();
    let mut direct_fwd: BTreeMap<TargetRef, usize> = BTreeMap::new();
    let mut blr_strict: BTreeMap<usize, usize> = BTreeMap::new();
    let mut blr_fwd: BTreeMap<usize, usize> = BTreeMap::new();

    for bid in 0..n {
        if cfg.blocks[bid].is_unreachable {
            continue;
        }
        let mut live_v = live_out_void[bid];
        let mut live_0 = live_out_x0[bid];
        let mut live_01 = live_out_x01[bid];
        if let Some(term) = &cfg.blocks[bid].term {
            let (reads, writes, _, _) = inst_gpr_effects(term);
            for w in writes {
                live_v[w as usize] = false;
                live_0[w as usize] = false;
                live_01[w as usize] = false;
            }
            for r in reads {
                live_v[r as usize] = true;
                live_0[r as usize] = true;
                live_01[r as usize] = true;
            }
        }
        // Compute instruction byte offsets forward so we can key `blr` by byte offset.
        let mut offs = Vec::with_capacity(cfg.blocks[bid].insts.len());
        let mut cur_off = cfg.blocks[bid].start_off;
        for mi in &cfg.blocks[bid].insts {
            offs.push(cur_off);
            cur_off += mi.byte_len();
        }
        for (idx, mi) in cfg.blocks[bid].insts.iter().enumerate().rev() {
            let strict_rc = if live_v[1] {
                2
            } else if live_v[0] {
                1
            } else {
                0
            };
            let fwd_rc = if live_v[1] || (live_01[1] && caller_has_x1_ev) {
                2
            } else if live_v[0] || live_0[0] {
                1
            } else {
                0
            };

            let record_direct = |target: &TargetRef,
                                 direct_strict: &mut BTreeMap<TargetRef, usize>,
                                 direct_fwd: &mut BTreeMap<TargetRef, usize>| {
                direct_strict
                    .entry(target.clone())
                    .and_modify(|e| *e = (*e).max(strict_rc))
                    .or_insert(strict_rc);
                direct_fwd
                    .entry(target.clone())
                    .and_modify(|e| *e = (*e).max(fwd_rc))
                    .or_insert(fwd_rc);
            };

            match &mi.reloc {
                RelocExpect::Call26 { target, addend, .. }
                | RelocExpect::Call26Sret { target, addend, .. } => {
                    let eff = fn_lift::effective_call_target(target, *addend)
                        .unwrap_or_else(|| target.clone());
                    record_direct(&eff, &mut direct_strict, &mut direct_fwd);
                }
                RelocExpect::SelfCall { sym_id, .. } => {
                    if let Some(sig) = cfg.sym_sigs.get(*sym_id) {
                        record_direct(&sig.target, &mut direct_strict, &mut direct_fwd);
                    }
                }
                RelocExpect::Blr { .. } => {
                    blr_strict.insert(offs[idx], strict_rc);
                    blr_fwd.insert(offs[idx], fwd_rc);
                }
                _ => {}
            }
            let (reads, writes, _, _) = inst_gpr_effects(mi);
            for w in writes {
                live_v[w as usize] = false;
                live_0[w as usize] = false;
                live_01[w as usize] = false;
            }
            for r in reads {
                live_v[r as usize] = true;
                live_0[r as usize] = true;
                live_01[r as usize] = true;
            }
        }
    }

    PostCallRets {
        direct_strict,
        direct_fwd,
        blr_strict,
        blr_fwd,
    }
}

struct CallerSiteInference {
    /// Per direct target: inferred argument/return/sret bounds from caller sites.
    direct: BTreeMap<TargetRef, DirectSiteInf>,
    /// Per `blr` byte offset: `(inferred_args, inferred_rets, inferred_sret)`.
    blr: BTreeMap<usize, (usize, usize, bool)>,
    /// Per tail `br` byte offset: `inferred_args`.
    tail_br: BTreeMap<usize, usize>,
}

/// Analyze a probe `FnMachCfg` to infer caller-side `(arg_count, ret_count)` at every
/// `.call26`, `.jump26`, `.blr`, and `.tailBr` site.
fn infer_caller_site_sigs(
    cfg: &FnMachCfg,
    succs: &[Vec<usize>],
    known_ret_count: Option<usize>,
) -> CallerSiteInference {
    let prep = infer_call_prep(cfg, succs);
    let post = infer_post_call_rets(cfg, succs, false, known_ret_count);

    let mut direct = BTreeMap::new();
    for (target, km) in prep.direct_k_max {
        let kd = prep.direct_k_dead.get(&target).copied().unwrap_or(0);
        let strict_rets = post.direct_strict.get(&target).copied().unwrap_or(0);
        let fwd_rets = post.direct_fwd.get(&target).copied().unwrap_or(0);
        // Never infer AAPCS64 `sret` (void return) when the caller reads `x0`/`w0` after `bl`.
        let uses_sret = prep.direct_sret.get(&target).copied().unwrap_or(false) && strict_rets == 0;
        direct.insert(
            target,
            DirectSiteInf {
                args: kd.min(km),
                max_args: km,
                strict_rets,
                fwd_rets,
                uses_sret,
            },
        );
    }

    let mut blr = BTreeMap::new();
    for (off, k) in prep.blr_k {
        let strict_rc = post.blr_strict.get(&off).copied().unwrap_or(0);
        let fwd_rc = post.blr_fwd.get(&off).copied().unwrap_or(0);
        // Never infer AAPCS64 `sret` (void return) when the caller reads `x0`/`w0` after `blr`.
        let uses_sret = prep.blr_sret.get(&off).copied().unwrap_or(false) && strict_rc == 0;
        let rc = if uses_sret { 0 } else { fwd_rc };
        blr.insert(off, (k, rc, uses_sret));
    }

    CallerSiteInference {
        direct,
        blr,
        tail_br: prep.tail_br,
    }
}

/// Infer static FP/SIMD (`v0..v7`) callee arguments and return counts across all call sites.
struct SimdCallSiteInf {
    direct_vargs: BTreeMap<TargetRef, usize>,
    direct_vrets: BTreeMap<TargetRef, usize>,
    blr_vargs: BTreeMap<usize, usize>,
    blr_vrets: BTreeMap<usize, usize>,
    tail_br_vargs: BTreeMap<usize, usize>,
}

fn infer_simd_call_sites(
    cfg: &FnMachCfg,
    succs: &[Vec<usize>],
    entry_v_valid: [bool; 8],
) -> SimdCallSiteInf {
    let n = cfg.blocks.len();

    // 1. Forward pass: track `v0..v7` guaranteed initialized (intrinsically live-in or full-written
    // on every path) and written without subsequent local consumption before a call.
    #[derive(Clone, Copy, PartialEq, Eq)]
    struct VPrep {
        valid: [bool; 8],
        dead_written: [bool; 8],
    }
    impl VPrep {
        fn entry(valid: [bool; 8]) -> Self {
            Self {
                valid,
                dead_written: [false; 8],
            }
        }
        fn step(&mut self, mi: &FnMachInst) {
            let eff = fn_lift::simd_vreg_effects(mi);
            if eff.is_call {
                self.valid = [false; 8];
                self.dead_written = [false; 8];
                for &(w, wm) in &eff.writes {
                    if (w as usize) < 8 && wm == 0xffff {
                        self.valid[w as usize] = true;
                        self.dead_written[w as usize] = true;
                    }
                }
                return;
            }
            for &(r, _) in &eff.reads {
                if (r as usize) < 8 {
                    self.dead_written[r as usize] = false;
                }
            }
            for &(w, wm) in &eff.writes {
                if (w as usize) < 8 {
                    if wm == 0xffff {
                        self.valid[w as usize] = true;
                    }
                    self.dead_written[w as usize] = true;
                }
            }
        }
        fn join_with(&mut self, other: &Self) -> bool {
            let mut changed = false;
            for i in 0..8 {
                let nv = self.valid[i] && other.valid[i];
                let nd = self.dead_written[i] || other.dead_written[i];
                if nv != self.valid[i] || nd != self.dead_written[i] {
                    self.valid[i] = nv;
                    self.dead_written[i] = nd;
                    changed = true;
                }
            }
            changed
        }
        fn inferred_vargs_bounds(&self) -> (usize, usize) {
            let k_max = (0..8).take_while(|&i| self.valid[i]).count();
            let k_dead = (0..k_max)
                .filter(|&i| self.dead_written[i])
                .map(|i| i + 1)
                .max()
                .unwrap_or(0);
            (k_dead, k_max)
        }
    }

    let mut in_st: Vec<Option<VPrep>> = vec![None; n];
    in_st[cfg.entry] = Some(VPrep::entry(entry_v_valid));
    loop {
        let mut changed = false;
        for bid in 0..n {
            let Some(mut st) = in_st[bid] else { continue };
            if cfg.blocks[bid].is_unreachable {
                continue;
            }
            for mi in &cfg.blocks[bid].insts {
                st.step(mi);
            }
            if let Some(t) = &cfg.blocks[bid].term {
                st.step(t);
            }
            for &s in &succs[bid] {
                match &mut in_st[s] {
                    None => {
                        in_st[s] = Some(st);
                        changed = true;
                    }
                    Some(prev) => {
                        if prev.join_with(&st) {
                            changed = true;
                        }
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    let mut direct_k_max: BTreeMap<TargetRef, usize> = BTreeMap::new();
    let mut direct_k_dead: BTreeMap<TargetRef, usize> = BTreeMap::new();
    let mut blr_vargs: BTreeMap<usize, usize> = BTreeMap::new();
    let mut tail_br_vargs: BTreeMap<usize, usize> = BTreeMap::new();

    let record_direct = |target: TargetRef,
                         kd: usize,
                         km: usize,
                         direct_k_max: &mut BTreeMap<TargetRef, usize>,
                         direct_k_dead: &mut BTreeMap<TargetRef, usize>| {
        direct_k_max
            .entry(target.clone())
            .and_modify(|e| *e = (*e).min(km))
            .or_insert(km);
        direct_k_dead
            .entry(target)
            .and_modify(|e| *e = (*e).max(kd))
            .or_insert(kd);
    };

    for bid in 0..n {
        let Some(mut st) = in_st[bid] else { continue };
        if cfg.blocks[bid].is_unreachable {
            continue;
        }
        let mut off = cfg.blocks[bid].start_off;
        for mi in &cfg.blocks[bid].insts {
            match &mi.reloc {
                RelocExpect::Call26 { target, addend, .. }
                | RelocExpect::Call26Sret { target, addend, .. } => {
                    let (kd, km) = st.inferred_vargs_bounds();
                    let eff = fn_lift::effective_call_target(target, *addend)
                        .unwrap_or_else(|| target.clone());
                    record_direct(eff, kd, km, &mut direct_k_max, &mut direct_k_dead);
                }
                RelocExpect::SelfCall { sym_id, .. } => {
                    if let Some(sig) = cfg.sym_sigs.get(*sym_id) {
                        let (kd, km) = st.inferred_vargs_bounds();
                        record_direct(
                            sig.target.clone(),
                            kd,
                            km,
                            &mut direct_k_max,
                            &mut direct_k_dead,
                        );
                    }
                }
                RelocExpect::Blr { .. } => {
                    let (kd, km) = st.inferred_vargs_bounds();
                    blr_vargs.insert(off, kd.min(km));
                }
                _ => {}
            }
            st.step(mi);
            off += mi.byte_len();
        }
        if let Some(term) = &cfg.blocks[bid].term {
            match &term.reloc {
                RelocExpect::Jump26 { target, addend, .. }
                | RelocExpect::Jump26Sret { target, addend, .. }
                | RelocExpect::Call26 { target, addend, .. }
                | RelocExpect::Call26Sret { target, addend, .. } => {
                    let (kd, km) = st.inferred_vargs_bounds();
                    let eff = fn_lift::effective_call_target(target, *addend)
                        .unwrap_or_else(|| target.clone());
                    record_direct(eff, kd, km, &mut direct_k_max, &mut direct_k_dead);
                }
                RelocExpect::SelfTailCall { sym_id, .. } => {
                    if let Some(sig) = cfg.sym_sigs.get(*sym_id) {
                        let (kd, km) = st.inferred_vargs_bounds();
                        record_direct(
                            sig.target.clone(),
                            kd,
                            km,
                            &mut direct_k_max,
                            &mut direct_k_dead,
                        );
                    }
                }
                RelocExpect::TailBr { .. } => {
                    let (kd, km) = st.inferred_vargs_bounds();
                    tail_br_vargs.insert(cfg.blocks[bid].term_off(), kd.min(km));
                }
                _ => {}
            }
        }
    }

    let direct_vargs: BTreeMap<TargetRef, usize> = direct_k_max
        .into_iter()
        .map(|(target, km)| {
            let kd = direct_k_dead.get(&target).copied().unwrap_or(0);
            (target, kd.min(km))
        })
        .collect();

    // 2. Backward liveness over `v0..v7` to detect post-call reads of returned SIMD registers.
    let mut live_in: Vec<[bool; 8]> = vec![[false; 8]; n];
    let mut live_out: Vec<[bool; 8]> = vec![[false; 8]; n];
    loop {
        let mut changed = false;
        for bid in (0..n).rev() {
            if cfg.blocks[bid].is_unreachable {
                continue;
            }
            let mut cur = [false; 8];
            for &s in &succs[bid] {
                for i in 0..8 {
                    cur[i] |= live_in[s][i];
                }
            }
            live_out[bid] = cur;
            if let Some(t) = &cfg.blocks[bid].term {
                let eff = fn_lift::simd_vreg_effects(t);
                if eff.is_call {
                    cur = [false; 8];
                } else {
                    for &(w, wm) in &eff.writes {
                        if (w as usize) < 8 && wm == 0xffff {
                            cur[w as usize] = false;
                        }
                    }
                }
                for &(r, _) in &eff.reads {
                    if (r as usize) < 8 {
                        cur[r as usize] = true;
                    }
                }
            }
            for mi in cfg.blocks[bid].insts.iter().rev() {
                let eff = fn_lift::simd_vreg_effects(mi);
                if eff.is_call {
                    cur = [false; 8];
                } else {
                    for &(w, wm) in &eff.writes {
                        if (w as usize) < 8 && wm == 0xffff {
                            cur[w as usize] = false;
                        }
                    }
                }
                for &(r, _) in &eff.reads {
                    if (r as usize) < 8 {
                        cur[r as usize] = true;
                    }
                }
            }
            if cur != live_in[bid] {
                live_in[bid] = cur;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    let mut direct_vrets: BTreeMap<TargetRef, usize> = BTreeMap::new();
    let mut blr_vrets: BTreeMap<usize, usize> = BTreeMap::new();
    for bid in 0..n {
        if cfg.blocks[bid].is_unreachable {
            continue;
        }
        let mut cur = live_out[bid];
        if let Some(t) = &cfg.blocks[bid].term {
            let eff = fn_lift::simd_vreg_effects(t);
            if eff.is_call {
                cur = [false; 8];
            } else {
                for &(w, wm) in &eff.writes {
                    if (w as usize) < 8 && wm == 0xffff {
                        cur[w as usize] = false;
                    }
                }
            }
            for &(r, _) in &eff.reads {
                if (r as usize) < 8 {
                    cur[r as usize] = true;
                }
            }
        }
        let mut offs = Vec::with_capacity(cfg.blocks[bid].insts.len());
        let mut cur_off = cfg.blocks[bid].start_off;
        for mi in &cfg.blocks[bid].insts {
            offs.push(cur_off);
            cur_off += mi.byte_len();
        }
        for (idx, mi) in cfg.blocks[bid].insts.iter().enumerate().rev() {
            let eff = fn_lift::simd_vreg_effects(mi);
            if eff.is_call {
                let vr = (0..8)
                    .filter(|&i| cur[i])
                    .map(|i| i + 1)
                    .max()
                    .unwrap_or(0);
                match &mi.reloc {
                    RelocExpect::Call26 { target, addend, .. }
                    | RelocExpect::Call26Sret { target, addend, .. } => {
                        let eff_t = fn_lift::effective_call_target(target, *addend)
                            .unwrap_or_else(|| target.clone());
                        direct_vrets
                            .entry(eff_t)
                            .and_modify(|e| *e = (*e).max(vr))
                            .or_insert(vr);
                    }
                    RelocExpect::SelfCall { sym_id, .. } => {
                        if let Some(sig) = cfg.sym_sigs.get(*sym_id) {
                            direct_vrets
                                .entry(sig.target.clone())
                                .and_modify(|e| *e = (*e).max(vr))
                                .or_insert(vr);
                        }
                    }
                    RelocExpect::Blr { .. } => {
                        blr_vrets.insert(offs[idx], vr);
                    }
                    _ => {}
                }
                cur = [false; 8];
            } else {
                for &(w, wm) in &eff.writes {
                    if (w as usize) < 8 && wm == 0xffff {
                        cur[w as usize] = false;
                    }
                }
            }
            for &(r, _) in &eff.reads {
                if (r as usize) < 8 {
                    cur[r as usize] = true;
                }
            }
        }
    }

    SimdCallSiteInf {
        direct_vargs,
        direct_vrets,
        blr_vargs,
        blr_vrets,
        tail_br_vargs,
    }
}

/// Infer FP/SIMD return registers (`v0..v{k-1}`) via forward must-defined + dead-under-void write check.
fn infer_ret_vregs_static(
    cfg: &FnMachCfg,
    succs: &[Vec<usize>],
    entry_args: &[u8],
    tail_target_vrets: &[Option<usize>],
) -> Vec<u8> {
    if entry_args.contains(&8) {
        return Vec::new();
    }
    let n = cfg.blocks.len();
    let ret_blocks: Vec<usize> = (0..n)
        .filter(|&b| {
            !cfg.blocks[b].is_unreachable
                && matches!(cfg.blocks[b].term.as_ref().map(|t| t.inst), Some(Instr::Ret(_)))
        })
        .collect();
    if ret_blocks.is_empty() {
        if let Some(vrc) = tail_target_vrets.iter().flatten().copied().max() {
            return (0..vrc.min(8) as u8).collect();
        }
        return Vec::new();
    }

    // Forward must-defined + dead-write (written and never subsequently read) on `v0..v7`.
    let mut def_in: Vec<Option<[bool; 8]>> = vec![None; n];
    let mut dead_in: Vec<Option<[bool; 8]>> = vec![None; n];
    def_in[cfg.entry] = Some([false; 8]);
    dead_in[cfg.entry] = Some([false; 8]);

    let step = |def: &mut [bool; 8], dead: &mut [bool; 8], mi: &FnMachInst| {
        let eff = fn_lift::simd_vreg_effects(mi);
        if eff.is_call {
            *def = [false; 8];
            *dead = [false; 8];
            for &(w, _) in &eff.writes {
                if (w as usize) < 8 {
                    def[w as usize] = true;
                    dead[w as usize] = true;
                }
            }
            return;
        }
        for &(r, _) in &eff.reads {
            if (r as usize) < 8 {
                dead[r as usize] = false;
            }
        }
        for &(w, _) in &eff.writes {
            if (w as usize) < 8 {
                def[w as usize] = true;
                dead[w as usize] = true;
            }
        }
    };

    loop {
        let mut changed = false;
        for bid in 0..n {
            let (Some(mut d), Some(mut dw)) = (def_in[bid], dead_in[bid]) else {
                continue;
            };
            if cfg.blocks[bid].is_unreachable {
                continue;
            }
            for mi in &cfg.blocks[bid].insts {
                step(&mut d, &mut dw, mi);
            }
            for &s in &succs[bid] {
                match (&mut def_in[s], &mut dead_in[s]) {
                    (None, _) => {
                        def_in[s] = Some(d);
                        dead_in[s] = Some(dw);
                        changed = true;
                    }
                    (Some(pd), Some(pdw)) => {
                        for i in 0..8 {
                            let nd = pd[i] && d[i];
                            let ndw = pdw[i] || dw[i];
                            if nd != pd[i] || ndw != pdw[i] {
                                pd[i] = nd;
                                pdw[i] = ndw;
                                changed = true;
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        if !changed {
            break;
        }
    }

    let mut must_def_all = [true; 8];
    let mut dead_any = [false; 8];
    let mut saw_reachable_ret = false;
    for &bid in &ret_blocks {
        let (Some(mut d), Some(mut dw)) = (def_in[bid], dead_in[bid]) else {
            continue;
        };
        saw_reachable_ret = true;
        for mi in &cfg.blocks[bid].insts {
            step(&mut d, &mut dw, mi);
        }
        for i in 0..8 {
            must_def_all[i] &= d[i];
            dead_any[i] |= dw[i];
        }
    }
    if !saw_reachable_ret {
        return Vec::new();
    }
    let count = (0..8)
        .take_while(|&i| must_def_all[i] && dead_any[i])
        .count();
    (0..count as u8).collect()
}

/// Compute the bitmask of `v0..v7` live-in at `cfg.entry` via backward liveness.
fn compute_simd_entry_live(
    cfg: &FnMachCfg,
    succs: &[Vec<usize>],
    ret_vregs: &[u8],
) -> [bool; 8] {
    let n = cfg.blocks.len();
    let mut live_in: Vec<[bool; 8]> = vec![[false; 8]; n];
    loop {
        let mut changed = false;
        for bid in (0..n).rev() {
            if cfg.blocks[bid].is_unreachable {
                continue;
            }
            let mut cur = [false; 8];
            if matches!(cfg.blocks[bid].term.as_ref().map(|t| t.inst), Some(Instr::Ret(_))) {
                for &v in ret_vregs {
                    if (v as usize) < 8 {
                        cur[v as usize] = true;
                    }
                }
            }
            for &s in &succs[bid] {
                for i in 0..8 {
                    cur[i] |= live_in[s][i];
                }
            }
            if let Some(t) = &cfg.blocks[bid].term {
                let eff = fn_lift::simd_vreg_effects(t);
                if eff.is_call {
                    cur = [false; 8];
                } else {
                    for &(w, wm) in &eff.writes {
                        if (w as usize) < 8 && wm == 0xffff {
                            cur[w as usize] = false;
                        }
                    }
                }
                for &(r, _) in &eff.reads {
                    if (r as usize) < 8 {
                        cur[r as usize] = true;
                    }
                }
            }
            for mi in cfg.blocks[bid].insts.iter().rev() {
                let eff = fn_lift::simd_vreg_effects(mi);
                if eff.is_call {
                    cur = [false; 8];
                } else {
                    for &(w, wm) in &eff.writes {
                        if (w as usize) < 8 && wm == 0xffff {
                            cur[w as usize] = false;
                        }
                    }
                }
                for &(r, _) in &eff.reads {
                    if (r as usize) < 8 {
                        cur[r as usize] = true;
                    }
                }
            }
            if cur != live_in[bid] {
                live_in[bid] = cur;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    live_in[cfg.entry]
}

/// Infer live-in FP/SIMD entry argument registers (`v0..v7`) via backward liveness.
fn infer_entry_vargs_static(
    cfg: &FnMachCfg,
    succs: &[Vec<usize>],
    ret_vregs: &[u8],
) -> Vec<u8> {
    let entry_live = compute_simd_entry_live(cfg, succs, ret_vregs);
    let max_v = (0..8)
        .filter(|&i| entry_live[i])
        .map(|i| i + 1)
        .max()
        .unwrap_or(0);
    (0..max_v as u8).collect()
}

/// Detect direct `BL` callees inferred with `0` args (and `0` vargs) despite caller-saved argument
/// registers (`x0..x7` / `v0..v7`) being written earlier in the same basic block since the last call.
pub fn detect_suspicious_zero_arg_calls(cfg: &FnMachCfg) -> Vec<(String, Vec<String>)> {
    let mut out: Vec<(String, Vec<String>)> = Vec::new();
    let mut seen: BTreeSet<String> = BTreeSet::new();
    for blk in &cfg.blocks {
        if blk.is_unreachable {
            continue;
        }
        let mut gpr_written = [false; 8];
        let mut vreg_written = [false; 8];
        for mi in &blk.insts {
            if let RelocExpect::Call26 {
                target,
                arg_count,
                varg_count,
                ..
            }
            | RelocExpect::Call26Sret {
                target,
                arg_count,
                varg_count,
                ..
            } = &mi.reloc
            {
                if *arg_count == 0 && *varg_count == 0 {
                    let mut regs = Vec::new();
                    for (i, &w) in gpr_written.iter().enumerate() {
                        if w {
                            regs.push(format!("x{}", i));
                        }
                    }
                    for (i, &w) in vreg_written.iter().enumerate() {
                        if w {
                            regs.push(format!("v{}", i));
                        }
                    }
                    if !regs.is_empty() {
                        let name = match target {
                            TargetRef::Sym { name, .. } => name.clone(),
                            TargetRef::Atom { id_expr, .. } => id_expr.clone(),
                        };
                        if seen.insert(name.clone()) {
                            out.push((name, regs));
                        }
                    }
                }
                gpr_written = [false; 8];
                vreg_written = [false; 8];
                continue;
            }
            let (_, writes, is_call, _) = inst_gpr_effects(mi);
            if is_call {
                gpr_written = [false; 8];
                vreg_written = [false; 8];
                continue;
            }
            for w in writes {
                if (w as usize) < 8 {
                    gpr_written[w as usize] = true;
                }
            }
            let veff = fn_lift::simd_vreg_effects(mi);
            for (vw, _) in veff.writes {
                if (vw as usize) < 8 {
                    vreg_written[vw as usize] = true;
                }
            }
        }
    }
    out
}

// ============================================================================
// Return-register inference (forward must-defined + dead-under-void write check)
// ============================================================================

/// Infer return registers (`[]`, `[0]`, or `[0, 1]`) from `cfg` + `entry_args`.
fn infer_ret_regs_static(
    cfg: &FnMachCfg,
    succs: &[Vec<usize>],
    entry_args: &[u8],
    tail_target_rets: &[Option<usize>],
    caller_strict_rets: usize,
) -> Vec<u8> {
    // Under AAPCS64, `x8` is the indirect-result (`sret`) register: the return value is written
    // through `[x8]` and no GPR return register (`x0`/`x1`) is produced (even if `x0` is written
    // as scratch/post-index/call result prior to storing into `[x8]` or tail-calling another `sret`
    // callee). Explicit `--ret` / TOML `ret` overrides bypass `infer_ret_regs_static`.
    if entry_args.contains(&8) {
        return vec![];
    }

    let n = cfg.blocks.len();
    let ret_blocks: Vec<usize> = (0..n)
        .filter(|&b| {
            !cfg.blocks[b].is_unreachable
                && matches!(cfg.blocks[b].term.as_ref().map(|t| t.inst), Some(Instr::Ret(_)))
        })
        .collect();

    if ret_blocks.is_empty() {
        // Tail-call-only function: inherit return count from resolved tail callee(s) if known.
        if let Some(rc) = tail_target_rets.iter().flatten().copied().max() {
            return match rc {
                0 => vec![],
                1 => vec![0],
                _ => vec![0, 1],
            };
        }
        return vec![0];
    }

    // 1. Forward must-be-defined analysis for GPRs `x0..x30` at every block.
    let mut def_in: Vec<Option<[bool; 31]>> = vec![None; n];
    let mut entry_def = [false; 31];
    for &r in entry_args {
        if r < 31 {
            entry_def[r as usize] = true;
        }
    }
    for r in 19..=30 {
        entry_def[r] = true;
    }
    def_in[cfg.entry] = Some(entry_def);

    let step_def = |def: &mut [bool; 31], mi: &FnMachInst| {
        let (_, writes, is_call, _) = inst_gpr_effects(mi);
        if is_call {
            for i in 0..=18 {
                def[i] = false;
            }
            def[30] = false;
            let rc = match mi.reloc {
                RelocExpect::Call26 { ret_count, .. }
                | RelocExpect::Call26Sret { ret_count, .. }
                | RelocExpect::SelfCall { ret_count, .. }
                | RelocExpect::Blr { ret_count, .. } => ret_count,
                _ => 0,
            };
            if rc >= 1 {
                def[0] = true;
            }
            if rc >= 2 {
                def[1] = true;
            }
        } else if let RelocExpect::AdrpPage { rd: Reg::Gpr(d), .. }
        | RelocExpect::AdrGotPage { rd: Reg::Gpr(d), .. } = mi.reloc
        {
            if d < 31 {
                def[d as usize] = false;
            }
        } else if matches!(mi.reloc, RelocExpect::AdrAnchor { .. }) {
            if let Instr::Adr { rd: Reg::Gpr(d), .. } = mi.inst {
                if d < 31 {
                    def[d as usize] = false;
                }
            }
        } else {
            for w in writes {
                def[w as usize] = true;
            }
        }
    };

    loop {
        let mut changed = false;
        for bid in 0..n {
            let Some(mut d) = def_in[bid] else { continue };
            if cfg.blocks[bid].is_unreachable {
                continue;
            }
            for mi in &cfg.blocks[bid].insts {
                step_def(&mut d, mi);
            }
            for &s in &succs[bid] {
                match &mut def_in[s] {
                    None => {
                        def_in[s] = Some(d);
                        changed = true;
                    }
                    Some(prev) => {
                        for i in 0..31 {
                            if prev[i] && !d[i] {
                                prev[i] = false;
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

    let mut x0_def_all_rets = true;
    let mut x1_def_all_rets = true;
    let mut has_side_effects = false;
    for bid in 0..n {
        if cfg.blocks[bid].is_unreachable {
            continue;
        }
        for mi in &cfg.blocks[bid].insts {
            if inst_gpr_effects(mi).3 {
                has_side_effects = true;
            }
        }
        if let Some(t) = &cfg.blocks[bid].term {
            if inst_gpr_effects(t).3 {
                has_side_effects = true;
            }
        }
    }
    for &rb in &ret_blocks {
        let Some(mut d) = def_in[rb] else {
            x0_def_all_rets = false;
            x1_def_all_rets = false;
            continue;
        };
        for mi in &cfg.blocks[rb].insts {
            step_def(&mut d, mi);
        }
        x0_def_all_rets &= d[0];
        x1_def_all_rets &= d[1];
    }

    if !x0_def_all_rets {
        return vec![];
    }

    // 2. Dead-under-void & validated-then-returned write detection.
    let (x0_ev, x1_ev) = detect_return_write_evidence(cfg, succs, true);

    if x1_def_all_rets && (x1_ev || caller_strict_rets >= 2) {
        return vec![0, 1];
    }
    if x0_ev || caller_strict_rets >= 1 {
        return vec![0];
    }
    // Side-effecting functions that never freshly write `x0` for return (e.g. `void inc(u64 *p)`
    // or in-place loops `void upper_buf(u8 *p, size_t n)`) are void.
    if has_side_effects {
        return vec![];
    }
    // Pure zero-side-effect passthrough (e.g. `u64 id(u64 x) { return x; }`).
    vec![0]
}

/// Scan sibling atoms in `all_atoms` that directly `.call26` `atom` and return the maximum
/// number of return registers (`0`, `1`, or `2`) strictly read by any same-file caller right
/// after the call.
fn infer_same_file_caller_rets(
    atom: &ParsedCodeAtom,
    all_atoms: &[ParsedCodeAtom],
    export_map: &BTreeMap<String, String>,
    rodata: &RodataStore,
    lean_dir: &Path,
) -> usize {
    if all_atoms.is_empty() {
        return 0;
    }
    let self_atom_id = format!("{}AtomId", atom.ident);
    let self_names: BTreeSet<String> = candidate_names_for_atom(atom, export_map)
        .into_iter()
        .collect();
    let matches_self = |target: &TargetRef| -> bool {
        match target {
            TargetRef::Atom { id_expr, sec_off } => *sec_off == 0 && id_expr == &self_atom_id,
            TargetRef::Sym { name, .. } => {
                export_map.get(name).map(|id| id == &atom.ident).unwrap_or(false)
                    || self_names.contains(name)
            }
        }
    };

    let mut max_strict_rets = 0usize;
    for caller in all_atoms {
        if caller.ident == atom.ident {
            continue;
        }
        let calls_self = caller.relocs.iter().any(|r| {
            r.kind == RelocKind::Call26
                && r.target.as_ref().is_some_and(&matches_self)
        });
        if !calls_self {
            continue;
        }
        let Ok(caller_bytes) = caller.load_bytes(lean_dir) else {
            continue;
        };
        let mut probe_sigs: Vec<CallSig> = Vec::new();
        let mut seen: BTreeSet<TargetRef> = BTreeSet::new();
        for r in &caller.relocs {
            if matches!(r.kind, RelocKind::Call26 | RelocKind::Jump26) {
                if let Some(t) = r
                    .target
                    .as_ref()
                    .and_then(|t| fn_lift::effective_call_target(t, r.addend))
                {
                    if seen.insert(t.clone()) {
                        probe_sigs.push(CallSig {
                            sym_id: probe_sigs.len(),
                            target: t,
                            arg_count: 0,
                            ret_count: 1,
                            varg_count: 0,
                            vret_count: 0,
                            uses_sret: false,
                            sret_override: None,
                        });
                    }
                }
            }
        }
        let probe_indirect = IndirectSigs {
            blr_default: Some((0, 1)),
            tail_br_default: Some(0),
            ..IndirectSigs::default()
        };
        let caller_self_sig = CallSig {
            sym_id: probe_sigs.len(),
            target: TargetRef::Atom {
                id_expr: format!("{}AtomId", caller.ident),
                sec_off: 0,
            },
            arg_count: 0,
            ret_count: 1,
            varg_count: 0,
            vret_count: 0,
            uses_sret: false,
            sret_override: None,
        };
        let Ok(caller_cfg) = fn_lift::build_fn_mach_cfg_with_self(
            &caller_bytes,
            &caller.relocs,
            &probe_sigs,
            &probe_indirect,
            0,
            &BTreeSet::new(),
            rodata,
            Some(&caller_self_sig),
        ) else {
            continue;
        };
        let Ok(caller_succs) = fn_lift::build_succs(&caller_cfg) else {
            continue;
        };
        let post = infer_post_call_rets(&caller_cfg, &caller_succs, false, None);
        for (tgt, &rc) in &post.direct_strict {
            if matches_self(tgt) {
                max_strict_rets = max_strict_rets.max(rc);
            }
        }
        if max_strict_rets >= 2 {
            break;
        }
    }
    max_strict_rets
}

/// For a sibling atom called with inferred return count `ret_count` (e.g. a 1-instruction
/// pass-through `ret` returning `(x0, x1)` without writing them), compute how many entry
/// argument registers `x0..x{k-1}` are live-in when `0..ret_count` are live at `RET`.
fn passthrough_arg_count_for_rets(
    callee: &ParsedCodeAtom,
    entry_off: usize,
    rodata: &RodataStore,
    lean_dir: &Path,
    ret_count: usize,
) -> usize {
    if ret_count == 0 {
        return 0;
    }
    let Ok(bytes) = callee.load_bytes(lean_dir) else {
        return 0;
    };
    let mut probe_sigs: Vec<CallSig> = Vec::new();
    let mut seen: BTreeSet<TargetRef> = BTreeSet::new();
    for r in &callee.relocs {
        if matches!(r.kind, RelocKind::Call26 | RelocKind::Jump26) {
            if let Some(t) = r
                .target
                .as_ref()
                .and_then(|t| fn_lift::effective_call_target(t, r.addend))
            {
                if seen.insert(t.clone()) {
                    probe_sigs.push(CallSig {
                        sym_id: probe_sigs.len(),
                        target: t,
                        arg_count: 0,
                        ret_count: 1,
                        varg_count: 0,
                        vret_count: 0,
                        uses_sret: false,
                        sret_override: None,
                    });
                }
            }
        }
    }
    let probe_indirect = IndirectSigs {
        blr_default: Some((0, 1)),
        tail_br_default: Some(0),
        ..IndirectSigs::default()
    };
    let Ok(cfg) = fn_lift::build_fn_mach_cfg_ex(
        &bytes,
        &callee.relocs,
        &probe_sigs,
        &probe_indirect,
        0,
        &BTreeSet::new(),
        rodata,
        None,
        entry_off,
        &BTreeSet::new(),
    ) else {
        return 0;
    };
    let Ok(succs) = fn_lift::build_succs(&cfg) else {
        return 0;
    };
    let ret_probe: Vec<u8> = (0..ret_count.min(2) as u8).collect();
    let (live_in, _) = compute_gpr_liveness(&cfg, &succs, &ret_probe);
    let entry_live = live_in[cfg.entry];
    (0..8)
        .filter(|&r| entry_live[r])
        .map(|r| r + 1)
        .max()
        .unwrap_or(0)
}

/// Lightweight check (no recursive `infer_fn_abi`) for whether a same-file callee atom reads
/// `x8` upward-exposed at function entry (indicating AAPCS64 `sret` indirect-result usage).
/// Returns `None` for single-instruction tail-jump shims (which may forward `x8` untouched) or
/// if the callee bytes cannot be decoded.
fn atom_reads_x8_upward_exposed(
    callee: &ParsedCodeAtom,
    entry_off: usize,
    rodata: &RodataStore,
    lean_dir: &Path,
) -> Option<bool> {
    if entry_off == 0 && is_single_insn_tail_jump_shim(callee, lean_dir) {
        return None;
    }
    let bytes = callee.load_bytes(lean_dir).ok()?;
    let mut probe_sigs: Vec<CallSig> = Vec::new();
    let mut seen: BTreeSet<TargetRef> = BTreeSet::new();
    for r in &callee.relocs {
        if matches!(r.kind, RelocKind::Call26 | RelocKind::Jump26) {
            if let Some(t) = r
                .target
                .as_ref()
                .and_then(|t| fn_lift::effective_call_target(t, r.addend))
            {
                if seen.insert(t.clone()) {
                    probe_sigs.push(CallSig {
                        sym_id: probe_sigs.len(),
                        target: t,
                        arg_count: 0,
                        ret_count: 1,
                        varg_count: 0,
                        vret_count: 0,
                        uses_sret: false,
                        sret_override: None,
                    });
                }
            }
        }
    }
    let probe_self_sig = CallSig {
        sym_id: probe_sigs.len(),
        target: TargetRef::Atom {
            id_expr: format!("{}AtomId", callee.ident),
            sec_off: 0,
        },
        arg_count: 0,
        ret_count: 1,
        varg_count: 0,
        vret_count: 0,
        uses_sret: false,
        sret_override: None,
    };
    let probe_indirect = IndirectSigs {
        blr_default: Some((0, 1)),
        tail_br_default: Some(0),
        ..IndirectSigs::default()
    };
    let cfg = fn_lift::build_fn_mach_cfg_ex(
        &bytes,
        &callee.relocs,
        &probe_sigs,
        &probe_indirect,
        0,
        &BTreeSet::new(),
        rodata,
        Some(&probe_self_sig),
        entry_off,
        &BTreeSet::new(),
    )
    .ok()?;
    let succs = fn_lift::build_succs(&cfg).ok()?;
    let (live_in, _) = compute_gpr_liveness(&cfg, &succs, &[]);
    Some(live_in[cfg.entry][8])
}

// ============================================================================
// Inter-procedural & combined ABI resolver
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

fn candidate_names_for_atom(
    atom: &ParsedCodeAtom,
    export_map: &BTreeMap<String, String>,
) -> Vec<String> {
    let mut names = Vec::new();
    for (sym, ident) in export_map {
        if ident == &atom.ident && !names.contains(sym) {
            names.push(sym.clone());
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

fn resolve_target_atom_with_off<'a>(
    target: &TargetRef,
    all_atoms: &'a [ParsedCodeAtom],
    export_map: &BTreeMap<String, String>,
) -> Option<(&'a ParsedCodeAtom, usize)> {
    match target {
        TargetRef::Atom { id_expr, sec_off } => {
            let short = id_expr.rsplit('.').next().unwrap_or(id_expr);
            let ident = short.strip_suffix("AtomId").unwrap_or(short);
            let off = usize::try_from(*sec_off).ok()?;
            all_atoms
                .iter()
                .find(|a| a.ident == ident)
                .map(|a| (a, off))
        }
        TargetRef::Sym { .. } => resolve_target_atom(target, all_atoms, export_map).map(|a| (a, 0)),
    }
}

fn resolve_target_atom<'a>(
    target: &TargetRef,
    all_atoms: &'a [ParsedCodeAtom],
    export_map: &BTreeMap<String, String>,
) -> Option<&'a ParsedCodeAtom> {
    match target {
        TargetRef::Atom { id_expr, sec_off } if *sec_off == 0 => {
            let short = id_expr.rsplit('.').next().unwrap_or(id_expr);
            let ident = short.strip_suffix("AtomId").unwrap_or(short);
            all_atoms.iter().find(|a| a.ident == ident)
        }
        TargetRef::Sym { name, .. } => {
            if let Some(ident) = export_map.get(name) {
                if let Some(a) = all_atoms.iter().find(|a| a.ident == *ident) {
                    return Some(a);
                }
            }
            all_atoms.iter().find(|a| {
                a.ident == *name
                    || strip_text_prefix(&a.debug_name) == Some(name.as_str())
                    || a.debug_name == *name
            })
        }
        _ => None,
    }
}

fn dwarf_lookup_target<'a>(
    target: &TargetRef,
    all_atoms: &[ParsedCodeAtom],
    export_map: &BTreeMap<String, String>,
    dwarf: &'a DwarfIndex,
) -> Option<&'a DwarfFnSig> {
    if dwarf.is_empty() {
        return None;
    }
    match target {
        TargetRef::Sym { name, .. } => {
            if let Some(sig) = dwarf.lookup(&[name.as_str()]) {
                return Some(sig);
            }
            if let Some(a) = resolve_target_atom(target, all_atoms, export_map) {
                let names = candidate_names_for_atom(a, export_map);
                let refs: Vec<&str> = names.iter().map(String::as_str).collect();
                return dwarf.lookup(&refs);
            }
            None
        }
        TargetRef::Atom { id_expr, sec_off } if *sec_off == 0 => {
            if let Some(a) = resolve_target_atom(target, all_atoms, export_map) {
                let names = candidate_names_for_atom(a, export_map);
                let refs: Vec<&str> = names.iter().map(String::as_str).collect();
                if let Some(sig) = dwarf.lookup(&refs) {
                    return Some(sig);
                }
            }
            let short = id_expr.rsplit('.').next().unwrap_or(id_expr);
            let ident = short.strip_suffix("AtomId").unwrap_or(short);
            dwarf.lookup(&[ident])
        }
        _ => None,
    }
}

fn collect_dwarf_noreturn(
    atom: &ParsedCodeAtom,
    all_atoms: &[ParsedCodeAtom],
    export_map: &BTreeMap<String, String>,
    dwarf: &DwarfIndex,
) -> BTreeSet<TargetRef> {
    let mut out = BTreeSet::new();
    if dwarf.is_empty() {
        return out;
    }
    for r in &atom.relocs {
        if matches!(r.kind, RelocKind::Call26 | RelocKind::Jump26) {
            if let Some(target) = &r.target {
                if dwarf_lookup_target(target, all_atoms, export_map, dwarf)
                    .is_some_and(|s| s.noreturn)
                {
                    out.insert(target.clone());
                }
            }
        }
    }
    out
}

fn oracle_lookup_target<'a>(
    target: &TargetRef,
    all_atoms: &[ParsedCodeAtom],
    export_map: &BTreeMap<String, String>,
    oracle: &'a OracleIndex,
) -> Option<&'a LlFunction> {
    if oracle.is_empty() {
        return None;
    }
    match target {
        TargetRef::Sym { name, .. } => {
            if let Some(sig) = oracle.lookup_fn(&[name.as_str()]) {
                return Some(sig);
            }
            if let Some(a) = resolve_target_atom(target, all_atoms, export_map) {
                let names = candidate_names_for_atom(a, export_map);
                let refs: Vec<&str> = names.iter().map(String::as_str).collect();
                return oracle.lookup_fn(&refs);
            }
            None
        }
        TargetRef::Atom { id_expr, sec_off } if *sec_off == 0 => {
            if let Some(a) = resolve_target_atom(target, all_atoms, export_map) {
                let names = candidate_names_for_atom(a, export_map);
                let refs: Vec<&str> = names.iter().map(String::as_str).collect();
                if let Some(sig) = oracle.lookup_fn(&refs) {
                    return Some(sig);
                }
            }
            let short = id_expr.rsplit('.').next().unwrap_or(id_expr);
            let ident = short.strip_suffix("AtomId").unwrap_or(short);
            oracle.lookup_fn(&[ident])
        }
        _ => None,
    }
}

fn collect_oracle_noreturn(
    atom: &ParsedCodeAtom,
    all_atoms: &[ParsedCodeAtom],
    export_map: &BTreeMap<String, String>,
    oracle: &OracleIndex,
) -> BTreeSet<TargetRef> {
    let mut out = BTreeSet::new();
    if oracle.is_empty() {
        return out;
    }
    for r in &atom.relocs {
        if matches!(r.kind, RelocKind::Call26 | RelocKind::Jump26) {
            if let Some(target) = &r.target {
                if oracle_lookup_target(target, all_atoms, export_map, oracle)
                    .is_some_and(|f| f.noreturn)
                {
                    out.insert(target.clone());
                }
            }
        }
    }
    out
}

fn target_matches_noreturn_pattern(
    target: &TargetRef,
    all_atoms: &[ParsedCodeAtom],
    export_map: &BTreeMap<String, String>,
    pat: &str,
) -> bool {
    let pat = pat.trim();
    if pat.is_empty() {
        return false;
    }
    match target {
        TargetRef::Sym { name, .. } => {
            if name == pat || name.contains(pat) {
                return true;
            }
        }
        TargetRef::Atom { id_expr, .. } => {
            let short = id_expr.rsplit('.').next().unwrap_or(id_expr);
            let ident = short.strip_suffix("AtomId").unwrap_or(short);
            if id_expr == pat
                || short == pat
                || ident == pat
                || id_expr.contains(pat)
            {
                return true;
            }
        }
    }
    if let Some(a) = resolve_target_atom(target, all_atoms, export_map) {
        for cand in candidate_names_for_atom(a, export_map) {
            if cand == pat || cand.contains(pat) {
                return true;
            }
        }
    }
    false
}

fn collect_user_noreturn(
    atom: &ParsedCodeAtom,
    all_atoms: &[ParsedCodeAtom],
    export_map: &BTreeMap<String, String>,
    noreturn_syms: &[String],
) -> BTreeSet<TargetRef> {
    let mut out = BTreeSet::new();
    if noreturn_syms.is_empty() {
        return out;
    }
    for r in &atom.relocs {
        if matches!(r.kind, RelocKind::Call26 | RelocKind::Jump26) {
            if let Some(target) = &r.target {
                if noreturn_syms
                    .iter()
                    .any(|p| target_matches_noreturn_pattern(target, all_atoms, export_map, p))
                {
                    out.insert(target.clone());
                }
            }
        }
    }
    out
}

fn well_known_rust_alloc_atom_sig(
    atom: &ParsedCodeAtom,
    export_map: &BTreeMap<String, String>,
) -> Option<(usize, usize)> {
    for cand in candidate_names_for_atom(atom, export_map) {
        if let Some(sig) = well_known_rust_alloc_sig(&cand) {
            return Some(sig);
        }
    }
    None
}

fn well_known_atom_sig(
    atom: &ParsedCodeAtom,
    export_map: &BTreeMap<String, String>,
) -> Option<(usize, usize)> {
    for cand in candidate_names_for_atom(atom, export_map) {
        if let Some(sig) = well_known_callee_sig(&cand) {
            return Some(sig);
        }
    }
    None
}

fn well_known_rust_alloc_target_sig(
    target: &TargetRef,
    all_atoms: &[ParsedCodeAtom],
    export_map: &BTreeMap<String, String>,
) -> Option<(usize, usize)> {
    match target {
        TargetRef::Sym { name, .. } => {
            if let Some(sig) = well_known_rust_alloc_sig(name) {
                return Some(sig);
            }
        }
        TargetRef::Atom { id_expr, sec_off } if *sec_off == 0 => {
            let short = id_expr.rsplit('.').next().unwrap_or(id_expr);
            let ident = short.strip_suffix("AtomId").unwrap_or(short);
            if let Some(sig) = well_known_rust_alloc_sig(ident) {
                return Some(sig);
            }
        }
        _ => {}
    }
    if let Some(a) = resolve_target_atom(target, all_atoms, export_map) {
        if let Some(sig) = well_known_rust_alloc_atom_sig(a, export_map) {
            return Some(sig);
        }
    }
    None
}

fn well_known_target_sig(
    target: &TargetRef,
    all_atoms: &[ParsedCodeAtom],
    export_map: &BTreeMap<String, String>,
) -> Option<(usize, usize)> {
    match target {
        TargetRef::Sym { name, .. } => {
            if let Some(sig) = well_known_callee_sig(name) {
                return Some(sig);
            }
        }
        TargetRef::Atom { id_expr, sec_off } if *sec_off == 0 => {
            let short = id_expr.rsplit('.').next().unwrap_or(id_expr);
            let ident = short.strip_suffix("AtomId").unwrap_or(short);
            if let Some(sig) = well_known_callee_sig(ident) {
                return Some(sig);
            }
        }
        _ => {}
    }
    if let Some(a) = resolve_target_atom(target, all_atoms, export_map) {
        if let Some(sig) = well_known_atom_sig(a, export_map) {
            return Some(sig);
        }
    }
    None
}

/// True when `bytes` + `relocs` form a 1-instruction unconditional tail-jump shim (`b <target>`).
fn is_single_insn_tail_jump_bytes(bytes: &[u8], relocs: &[crate::atoms::ParsedReloc]) -> bool {
    if bytes.len() != 4 {
        return false;
    }
    let has_jump26 = relocs
        .iter()
        .any(|r| r.offset == 0 && r.kind == RelocKind::Jump26);
    if !has_jump26 {
        return false;
    }
    let word = u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
    // AArch64 unconditional branch `B imm26`: top 6 bits == `0b000101` (0x1400_0000 ..= 0x17ff_ffff).
    (word >> 26) == 0b000101
}

fn is_single_insn_tail_jump_shim(atom: &ParsedCodeAtom, lean_dir: &Path) -> bool {
    atom.load_bytes(lean_dir)
        .ok()
        .is_some_and(|bs| is_single_insn_tail_jump_bytes(&bs, &atom.relocs))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct SiblingAtomSig {
    args: usize,
    rets: usize,
    vargs: usize,
    vrets: usize,
    uses_sret: bool,
    is_varargs: bool,
}

/// Infer GPR + FP/SIMD signature for a sibling callee atom inside the same `*Atoms.lean` file.
#[allow(clippy::too_many_arguments)]
fn infer_sibling_atom_sig(
    callee: &ParsedCodeAtom,
    entry_off: usize,
    all_atoms: &[ParsedCodeAtom],
    export_map: &BTreeMap<String, String>,
    rodata: &RodataStore,
    lean_dir: &Path,
    dwarf: &DwarfIndex,
    oracle: &OracleIndex,
    visiting: &mut BTreeSet<(String, usize)>,
    memo: &mut BTreeMap<(String, usize), Option<SiblingAtomSig>>,
) -> Option<SiblingAtomSig> {
    let key = (callee.ident.clone(), entry_off);
    if let Some(&cached) = memo.get(&key) {
        return cached;
    }
    if entry_off == 0 {
        if let Some((ba, br)) = well_known_rust_alloc_atom_sig(callee, export_map) {
            let res = Some(SiblingAtomSig {
                args: ba,
                rets: br,
                vargs: 0,
                vrets: 0,
                uses_sret: false,
                is_varargs: false,
            });
            memo.insert(key, res);
            return res;
        }
        if is_single_insn_tail_jump_shim(callee, lean_dir) {
            if let Some((ba, br)) = well_known_atom_sig(callee, export_map) {
                let res = Some(SiblingAtomSig {
                    args: ba,
                    rets: br,
                    vargs: 0,
                    vrets: 0,
                    uses_sret: false,
                    is_varargs: false,
                });
                memo.insert(key, res);
                return res;
            }
        }
    }
    if !visiting.insert(key.clone()) {
        return None;
    }
    let bytes = callee.load_bytes(lean_dir).ok()?;
    let res = infer_fn_abi_inner(
        callee,
        &bytes,
        all_atoms,
        export_map,
        rodata,
        lean_dir,
        dwarf,
        oracle,
        None,
        None,
        None,
        None,
        &[],
        &IndirectSigs::default(),
        0,
        &[],
        entry_off,
        &BTreeSet::new(),
        visiting,
        memo,
    )
    .ok()
    .map(|abi| {
        let uses_sret = abi.entry_args.contains(&8);
        let vargs = abi
            .entry_vargs
            .iter()
            .filter(|&&v| v < 8)
            .map(|&v| (v as usize) + 1)
            .max()
            .unwrap_or(0)
            .min(8);
        let vrets = abi.ret_vregs.len().min(8);
        if let Some(fixed) = abi.varargs_fixed_args {
            SiblingAtomSig {
                args: fixed,
                rets: abi.ret_regs.len(),
                vargs,
                vrets,
                uses_sret,
                is_varargs: true,
            }
        } else {
            let arg_cnt = abi
                .entry_args
                .iter()
                .filter(|&&r| r < 8)
                .map(|&r| (r as usize) + 1)
                .max()
                .unwrap_or(0);
            SiblingAtomSig {
                args: arg_cnt,
                rets: abi.ret_regs.len(),
                vargs,
                vrets,
                uses_sret,
                is_varargs: false,
            }
        }
    });
    visiting.remove(&key);
    memo.insert(key, res);
    res
}

/// Resolve all ABI parameters (`args`, `ret`, `call_sigs`, `indirect_sigs`) for `--mode fn`.
#[allow(clippy::too_many_arguments)]
pub fn infer_fn_abi(
    atom: &ParsedCodeAtom,
    bytes: &[u8],
    all_atoms: &[ParsedCodeAtom],
    export_map: &BTreeMap<String, String>,
    lean_dir: &Path,
    dwarf: &DwarfIndex,
    explicit_args: Option<Vec<u8>>,
    explicit_ret: Option<Vec<u8>>,
    explicit_call_sigs: &[CallSig],
    explicit_indirect_sigs: &IndirectSigs,
    max_block_insns: usize,
) -> Result<ResolvedAbi> {
    infer_fn_abi_with_oracle(
        atom,
        bytes,
        all_atoms,
        export_map,
        &RodataStore::default(),
        lean_dir,
        dwarf,
        &OracleIndex::default(),
        explicit_args,
        explicit_ret,
        explicit_call_sigs,
        explicit_indirect_sigs,
        max_block_insns,
    )
}

/// Resolve all ABI parameters for `--mode fn` using CLI overrides → LLVM compiler oracle →
/// DWARF → same-file atoms → builtins → static liveness/dataflow.
#[allow(clippy::too_many_arguments)]
pub fn infer_fn_abi_with_oracle(
    atom: &ParsedCodeAtom,
    bytes: &[u8],
    all_atoms: &[ParsedCodeAtom],
    export_map: &BTreeMap<String, String>,
    rodata: &RodataStore,
    lean_dir: &Path,
    dwarf: &DwarfIndex,
    oracle: &OracleIndex,
    explicit_args: Option<Vec<u8>>,
    explicit_ret: Option<Vec<u8>>,
    explicit_call_sigs: &[CallSig],
    explicit_indirect_sigs: &IndirectSigs,
    max_block_insns: usize,
) -> Result<ResolvedAbi> {
    infer_fn_abi_ex(
        atom,
        bytes,
        all_atoms,
        export_map,
        rodata,
        lean_dir,
        dwarf,
        oracle,
        explicit_args,
        explicit_ret,
        explicit_call_sigs,
        explicit_indirect_sigs,
        max_block_insns,
        &[],
        0,
        &BTreeSet::new(),
    )
}

/// Resolve all ABI parameters for `--mode fn` with explicit `--noreturn-sym` / TOML `noreturn_syms`.
#[allow(clippy::too_many_arguments)]
pub fn infer_fn_abi_with_oracle_and_noreturn(
    atom: &ParsedCodeAtom,
    bytes: &[u8],
    all_atoms: &[ParsedCodeAtom],
    export_map: &BTreeMap<String, String>,
    rodata: &RodataStore,
    lean_dir: &Path,
    dwarf: &DwarfIndex,
    oracle: &OracleIndex,
    explicit_args: Option<Vec<u8>>,
    explicit_ret: Option<Vec<u8>>,
    explicit_call_sigs: &[CallSig],
    explicit_indirect_sigs: &IndirectSigs,
    max_block_insns: usize,
    user_noreturn_syms: &[String],
) -> Result<ResolvedAbi> {
    infer_fn_abi_ex(
        atom,
        bytes,
        all_atoms,
        export_map,
        rodata,
        lean_dir,
        dwarf,
        oracle,
        explicit_args,
        explicit_ret,
        explicit_call_sigs,
        explicit_indirect_sigs,
        max_block_insns,
        user_noreturn_syms,
        0,
        &BTreeSet::new(),
    )
}

/// Resolve all ABI parameters for `--mode fn`, additionally supporting alternate `entry_off`
/// byte offsets within merged multi-entry section atoms and user-specified `unreachable_blocks`.
#[allow(clippy::too_many_arguments)]
pub fn infer_fn_abi_ex(
    atom: &ParsedCodeAtom,
    bytes: &[u8],
    all_atoms: &[ParsedCodeAtom],
    export_map: &BTreeMap<String, String>,
    rodata: &RodataStore,
    lean_dir: &Path,
    dwarf: &DwarfIndex,
    oracle: &OracleIndex,
    explicit_args: Option<Vec<u8>>,
    explicit_ret: Option<Vec<u8>>,
    explicit_call_sigs: &[CallSig],
    explicit_indirect_sigs: &IndirectSigs,
    max_block_insns: usize,
    user_noreturn_syms: &[String],
    entry_off: usize,
    unreachable_blocks: &BTreeSet<usize>,
) -> Result<ResolvedAbi> {
    infer_fn_abi_with_vregs(
        atom,
        bytes,
        all_atoms,
        export_map,
        rodata,
        lean_dir,
        dwarf,
        oracle,
        explicit_args,
        None,
        explicit_ret,
        None,
        explicit_call_sigs,
        explicit_indirect_sigs,
        max_block_insns,
        user_noreturn_syms,
        entry_off,
        unreachable_blocks,
    )
}

/// Resolve all ABI parameters for `--mode fn`, including explicit FP/SIMD `v0..v7` overrides.
#[allow(clippy::too_many_arguments)]
pub fn infer_fn_abi_with_vregs(
    atom: &ParsedCodeAtom,
    bytes: &[u8],
    all_atoms: &[ParsedCodeAtom],
    export_map: &BTreeMap<String, String>,
    rodata: &RodataStore,
    lean_dir: &Path,
    dwarf: &DwarfIndex,
    oracle: &OracleIndex,
    explicit_args: Option<Vec<u8>>,
    explicit_vargs: Option<Vec<u8>>,
    explicit_ret: Option<Vec<u8>>,
    explicit_ret_vregs: Option<Vec<u8>>,
    explicit_call_sigs: &[CallSig],
    explicit_indirect_sigs: &IndirectSigs,
    max_block_insns: usize,
    user_noreturn_syms: &[String],
    entry_off: usize,
    unreachable_blocks: &BTreeSet<usize>,
) -> Result<ResolvedAbi> {
    let mut visiting = BTreeSet::from([(atom.ident.clone(), entry_off)]);
    let mut memo = BTreeMap::new();
    infer_fn_abi_inner(
        atom,
        bytes,
        all_atoms,
        export_map,
        rodata,
        lean_dir,
        dwarf,
        oracle,
        explicit_args,
        explicit_vargs,
        explicit_ret,
        explicit_ret_vregs,
        explicit_call_sigs,
        explicit_indirect_sigs,
        max_block_insns,
        user_noreturn_syms,
        entry_off,
        unreachable_blocks,
        &mut visiting,
        &mut memo,
    )
}

#[allow(clippy::too_many_arguments)]
fn infer_fn_abi_inner(
    atom: &ParsedCodeAtom,
    bytes: &[u8],
    all_atoms: &[ParsedCodeAtom],
    export_map: &BTreeMap<String, String>,
    rodata: &RodataStore,
    lean_dir: &Path,
    dwarf: &DwarfIndex,
    oracle: &OracleIndex,
    explicit_args: Option<Vec<u8>>,
    explicit_vargs: Option<Vec<u8>>,
    explicit_ret: Option<Vec<u8>>,
    explicit_ret_vregs: Option<Vec<u8>>,
    explicit_call_sigs: &[CallSig],
    explicit_indirect_sigs: &IndirectSigs,
    max_block_insns: usize,
    user_noreturn_syms: &[String],
    entry_off: usize,
    unreachable_blocks: &BTreeSet<usize>,
    visiting: &mut BTreeSet<(String, usize)>,
    memo: &mut BTreeMap<(String, usize), Option<SiblingAtomSig>>,
) -> Result<ResolvedAbi> {
    let self_names = candidate_names_for_atom(atom, export_map);
    let self_name_refs: Vec<&str> = self_names.iter().map(String::as_str).collect();
    let matched_oracle = if entry_off == 0 {
        oracle.lookup_fn(&self_name_refs).cloned()
    } else {
        None
    };
    let matched_dwarf = if entry_off == 0 {
        dwarf.lookup(&self_name_refs).cloned()
    } else {
        None
    };
    let self_shim_sig = if entry_off == 0 && is_single_insn_tail_jump_bytes(bytes, &atom.relocs) {
        well_known_rust_alloc_atom_sig(atom, export_map)
    } else {
        None
    };
    let known_ret_count: Option<usize> = explicit_ret
        .as_ref()
        .map(Vec::len)
        .or_else(|| matched_oracle.as_ref().map(|ll| ll.ret_regs.len()))
        .or_else(|| matched_dwarf.as_ref().map(DwarfFnSig::ret_count))
        .or_else(|| self_shim_sig.map(|(_, br)| br));
    let mut extra_noreturn = collect_dwarf_noreturn(atom, all_atoms, export_map, dwarf);
    extra_noreturn.extend(collect_oracle_noreturn(atom, all_atoms, export_map, oracle));
    let user_noreturn = collect_user_noreturn(atom, all_atoms, export_map, user_noreturn_syms);

    // Normalize bare-symbol explicit `call_sigs` overrides (`TargetRef::Sym { name, weak: false }`)
    // so they match regardless of whether the relocation in `atom.relocs` has `weak = true` or
    // `weak = false` (avoiding a dead `weak = false` entry alongside an un-overridden `weak = true`
    // relocation).
    let mut reloc_sym_weaks: BTreeMap<String, BTreeSet<bool>> = BTreeMap::new();
    for r in &atom.relocs {
        if let Some(TargetRef::Sym { name, weak }) = &r.target {
            reloc_sym_weaks.entry(name.clone()).or_default().insert(*weak);
        }
    }
    let mut normalized_explicit: Vec<CallSig> = Vec::with_capacity(explicit_call_sigs.len());
    for cs in explicit_call_sigs {
        if let TargetRef::Sym { name, weak: false } = &cs.target {
            if let Some(weaks) = reloc_sym_weaks.get(name) {
                for &w in weaks {
                    let mut entry = cs.clone();
                    entry.target = TargetRef::Sym {
                        name: name.clone(),
                        weak: w,
                    };
                    normalized_explicit.push(entry);
                }
                continue;
            }
        }
        normalized_explicit.push(cs.clone());
    }
    let explicit_call_sigs: &[CallSig] = &normalized_explicit;

    // Collect explicit call-sig map (CLI always wins). Explicit `--call-sig` targets suppress
    // heuristic `is_noreturn_target` and DWARF/oracle noreturn classification, while explicit
    // user `--noreturn` entries still win.
    let mut explicit_call_map: BTreeMap<TargetRef, (usize, usize)> = BTreeMap::new();
    for cs in explicit_call_sigs {
        explicit_call_map.insert(cs.target.clone(), (cs.arg_count, cs.ret_count));
    }
    let override_returning: BTreeSet<TargetRef> = explicit_call_map.keys().cloned().collect();
    for t in &override_returning {
        extra_noreturn.remove(t);
    }
    extra_noreturn.extend(user_noreturn);

    // Build placeholder sigs for every direct call/jump target in `atom.relocs` so we can
    // construct the reachable CFG (with cold noreturn blocks already pruned).
    let mut probe_call_sigs: Vec<CallSig> = explicit_call_sigs.to_vec();
    let mut seen_targets: BTreeSet<TargetRef> =
        probe_call_sigs.iter().map(|c| c.target.clone()).collect();
    for r in &atom.relocs {
        if matches!(r.kind, RelocKind::Call26 | RelocKind::Jump26) {
            if let Some(target) = r
                .target
                .as_ref()
                .and_then(|t| fn_lift::effective_call_target(t, r.addend))
            {
                if seen_targets.insert(target.clone()) {
                    probe_call_sigs.push(CallSig {
                        sym_id: probe_call_sigs.len(),
                        target,
                        arg_count: 0,
                        ret_count: 1,
                        varg_count: 0,
                        vret_count: 0,
                        uses_sret: false,
                        sret_override: None,
                    });
                }
            }
        }
    }
    let mut probe_indirect = explicit_indirect_sigs.clone();
    if probe_indirect.blr_default.is_none() {
        probe_indirect.blr_default = Some((0, 1));
    }
    if probe_indirect.tail_br_default.is_none() {
        probe_indirect.tail_br_default = Some(0);
    }

    let self_target = TargetRef::Atom {
        id_expr: format!("{}AtomId", atom.ident),
        sec_off: entry_off as u64,
    };
    let probe_self_sig = CallSig {
        sym_id: probe_call_sigs.len(),
        target: self_target.clone(),
        arg_count: 0,
        ret_count: 1,
        varg_count: 0,
        vret_count: 0,
        uses_sret: false,
        sret_override: None,
    };

    let probe_cfg = fn_lift::build_fn_mach_cfg_with_overrides(
        bytes,
        &atom.relocs,
        &probe_call_sigs,
        &probe_indirect,
        max_block_insns,
        &extra_noreturn,
        &override_returning,
        rodata,
        Some(&probe_self_sig),
        entry_off,
        unreachable_blocks,
    )?;
    let probe_succs = fn_lift::build_succs(&probe_cfg)?;
    let site_inf = infer_caller_site_sigs(&probe_cfg, &probe_succs, known_ret_count);
    let mut probe_entry_v_valid = compute_simd_entry_live(&probe_cfg, &probe_succs, &[]);
    if let Some(cli_vargs) = &explicit_vargs {
        for &v in cli_vargs {
            if (v as usize) < 8 {
                probe_entry_v_valid[v as usize] = true;
            }
        }
    }
    let simd_site_inf = infer_simd_call_sites(&probe_cfg, &probe_succs, probe_entry_v_valid);

    // Collect reachable direct targets (preserving explicit order first, then deterministic sorted).
    let mut reachable_direct: BTreeSet<TargetRef> = BTreeSet::new();
    let mut reachable_jump_targets: BTreeSet<TargetRef> = BTreeSet::new();
    let mut has_self_call = false;
    for blk in &probe_cfg.blocks {
        if blk.is_unreachable {
            continue;
        }
        for mi in &blk.insts {
            match &mi.reloc {
                RelocExpect::Call26 { target, addend, .. }
                | RelocExpect::Call26Sret { target, addend, .. } => {
                    let eff = fn_lift::effective_call_target(target, *addend)
                        .unwrap_or_else(|| target.clone());
                    reachable_direct.insert(eff);
                }
                RelocExpect::SelfCall { .. } => {
                    has_self_call = true;
                    reachable_direct.insert(self_target.clone());
                }
                _ => {}
            }
        }
        if let Some(term) = &blk.term {
            match &term.reloc {
                RelocExpect::Jump26 { target, addend, .. }
                | RelocExpect::Jump26Sret { target, addend, .. } => {
                    let eff = fn_lift::effective_call_target(target, *addend)
                        .unwrap_or_else(|| target.clone());
                    reachable_direct.insert(eff.clone());
                    reachable_jump_targets.insert(eff);
                }
                RelocExpect::Call26 { target, addend, .. }
                | RelocExpect::Call26Sret { target, addend, .. } => {
                    let eff = fn_lift::effective_call_target(target, *addend)
                        .unwrap_or_else(|| target.clone());
                    reachable_direct.insert(eff);
                }
                RelocExpect::SelfTailCall { .. } => {
                    has_self_call = true;
                    reachable_direct.insert(self_target.clone());
                    reachable_jump_targets.insert(self_target.clone());
                }
                _ => {}
            }
        }
    }

    // Resolve direct callee signatures (explicit -> oracle -> DWARF -> rust alloc shim -> same-file atom -> builtin -> static).
    let mut resolved_call_sigs: Vec<CallSig> = Vec::new();
    let mut call_sig_sources: BTreeMap<TargetRef, InferSource> = BTreeMap::new();
    let mut added: BTreeSet<TargetRef> = BTreeSet::new();

    for cs in explicit_call_sigs {
        let mut entry = cs.clone();
        entry.sym_id = resolved_call_sigs.len();
        entry.uses_sret = match cs.sret_override {
            Some(flag) => flag,
            None => {
                let inferred_sret = if cs.target == self_target {
                    false
                } else {
                    let site = site_inf.direct.get(&cs.target).copied().unwrap_or_default();
                    if cs.ret_count > 0 || site.strict_rets > 0 {
                        false
                    } else if let Some(ll) =
                        oracle_lookup_target(&cs.target, all_atoms, export_map, oracle)
                    {
                        ll.uses_sret
                    } else if let Some(dw) =
                        dwarf_lookup_target(&cs.target, all_atoms, export_map, dwarf)
                    {
                        dw.uses_sret
                    } else if well_known_rust_alloc_target_sig(&cs.target, all_atoms, export_map)
                        .is_some()
                    {
                        false
                    } else if let Some((sibling, sib_off)) =
                        resolve_target_atom_with_off(&cs.target, all_atoms, export_map)
                    {
                        let fallback_sret = site.uses_sret
                            && atom_reads_x8_upward_exposed(sibling, sib_off, rodata, lean_dir)
                                .unwrap_or(true);
                        if sibling.ident != atom.ident || sib_off != entry_off {
                            infer_sibling_atom_sig(
                                sibling,
                                sib_off,
                                all_atoms,
                                export_map,
                                rodata,
                                lean_dir,
                                dwarf,
                                oracle,
                                visiting,
                                memo,
                            )
                            .map(|sib| sib.uses_sret)
                            .unwrap_or(fallback_sret)
                        } else {
                            fallback_sret
                        }
                    } else if well_known_target_sig(&cs.target, all_atoms, export_map).is_some() {
                        false
                    } else {
                        site.uses_sret
                    }
                };
                cs.uses_sret || inferred_sret
            }
        };
        added.insert(entry.target.clone());
        call_sig_sources.insert(entry.target.clone(), InferSource::Cli);
        resolved_call_sigs.push(entry);
    }

    for target in &reachable_direct {
        if added.contains(target) {
            continue;
        }
        let site = site_inf.direct.get(target).copied().unwrap_or_default();
        let site_vargs = simd_site_inf
            .direct_vargs
            .get(target)
            .copied()
            .unwrap_or(0)
            .min(8);
        let site_vrets = simd_site_inf
            .direct_vrets
            .get(target)
            .copied()
            .unwrap_or(0)
            .min(8);

        let (arg_count, ret_count, varg_count, vret_count, uses_sret, src) =
            if let Some(ll) = oracle_lookup_target(target, all_atoms, export_map, oracle) {
                let sib_simd = if ll.may_use_simd_args() || ll.may_use_simd_ret() {
                    resolve_target_atom_with_off(target, all_atoms, export_map).and_then(
                        |(sibling, sib_off)| {
                            infer_sibling_atom_sig(
                                sibling,
                                sib_off,
                                all_atoms,
                                export_map,
                                rodata,
                                lean_dir,
                                dwarf,
                                oracle,
                                visiting,
                                memo,
                            )
                        },
                    )
                } else {
                    None
                };
                let va = if !ll.may_use_simd_args() {
                    0
                } else if let Some(sib) = sib_simd {
                    if sib.is_varargs {
                        site_vargs.max(sib.vargs)
                    } else {
                        sib.vargs
                    }
                } else {
                    site_vargs
                };
                let vr = if !ll.may_use_simd_ret() || ll.uses_sret {
                    0
                } else if let Some(sib) = sib_simd {
                    sib.vrets.max(site_vrets)
                } else {
                    site_vrets
                };
                (
                    ll.positional_arg_count(),
                    ll.ret_regs.len(),
                    va,
                    vr,
                    ll.uses_sret,
                    InferSource::LlvmOracle,
                )
            } else if let Some(dw) = dwarf_lookup_target(target, all_atoms, export_map, dwarf) {
                let sib_simd = resolve_target_atom_with_off(target, all_atoms, export_map)
                    .and_then(|(sibling, sib_off)| {
                        infer_sibling_atom_sig(
                            sibling,
                            sib_off,
                            all_atoms,
                            export_map,
                            rodata,
                            lean_dir,
                            dwarf,
                            oracle,
                            visiting,
                            memo,
                        )
                    });
                let (va, vr) = if let Some(sib) = sib_simd {
                    let eff_va = if sib.is_varargs {
                        site_vargs.max(sib.vargs)
                    } else {
                        sib.vargs
                    };
                    let eff_vr = if dw.uses_sret {
                        0
                    } else {
                        sib.vrets.max(site_vrets)
                    };
                    (eff_va, eff_vr)
                } else {
                    (site_vargs, if dw.uses_sret { 0 } else { site_vrets })
                };
                (
                    dw.positional_arg_count(),
                    dw.ret_count(),
                    va,
                    vr,
                    dw.uses_sret,
                    InferSource::Dwarf,
                )
            } else if let Some((ba, br)) =
                well_known_rust_alloc_target_sig(target, all_atoms, export_map)
            {
                (ba, br, 0, 0, false, InferSource::Builtin)
            } else if let Some((sibling, sib_off)) =
                resolve_target_atom_with_off(target, all_atoms, export_map)
            {
                if sib_off == 0
                    && is_single_insn_tail_jump_shim(sibling, lean_dir)
                    && let Some((ba, br)) = well_known_atom_sig(sibling, export_map)
                {
                    (ba, br, 0, 0, false, InferSource::Builtin)
                } else if let Some(sib) = infer_sibling_atom_sig(
                    sibling,
                    sib_off,
                    all_atoms,
                    export_map,
                    rodata,
                    lean_dir,
                    dwarf,
                    oracle,
                    visiting,
                    memo,
                ) {
                    let eff_sret = sib.uses_sret && site.strict_rets == 0;
                    let eff_rets = if eff_sret {
                        0
                    } else {
                        sib.rets.max(site.strict_rets)
                    };
                    let eff_args = if sib.is_varargs {
                        site.args.max(sib.args).min(site.max_args)
                    } else if !eff_sret && eff_rets > sib.rets {
                        // Pass-through callees (e.g. a 1-instruction `ret` returning `(x0, x1)`
                        // from `(x0, x1)` without writing them) also read `x0..x{k-1}` as live-in
                        // arguments when callers observe `eff_rets` return registers.
                        let pt_args = passthrough_arg_count_for_rets(
                            sibling,
                            sib_off,
                            rodata,
                            lean_dir,
                            eff_rets,
                        );
                        sib.args.max(pt_args)
                    } else {
                        sib.args
                    };
                    let eff_vrets = if eff_sret {
                        0
                    } else {
                        sib.vrets.max(site_vrets)
                    };
                    let eff_vargs = if sib.is_varargs {
                        site_vargs.max(sib.vargs)
                    } else {
                        sib.vargs
                    };
                    (
                        eff_args,
                        eff_rets,
                        eff_vargs,
                        eff_vrets,
                        eff_sret,
                        InferSource::SameAtoms,
                    )
                } else {
                    let eff_sret = site.uses_sret
                        && atom_reads_x8_upward_exposed(sibling, sib_off, rodata, lean_dir)
                            .unwrap_or(true);
                    let eff_rets = if eff_sret { 0 } else { site.fwd_rets };
                    let eff_vrets = if eff_sret { 0 } else { site_vrets };
                    (
                        site.args,
                        eff_rets,
                        site_vargs,
                        eff_vrets,
                        eff_sret,
                        InferSource::Static,
                    )
                }
            } else if let Some((ba, br)) = well_known_target_sig(target, all_atoms, export_map) {
                (ba, br, 0, 0, false, InferSource::Builtin)
            } else {
                let eff_rets = if site.uses_sret { 0 } else { site.fwd_rets };
                let eff_vrets = if site.uses_sret { 0 } else { site_vrets };
                (
                    site.args,
                    eff_rets,
                    site_vargs,
                    eff_vrets,
                    site.uses_sret,
                    InferSource::Static,
                )
            };

        // Never exceed `site.max_args` for `Static` callees (Pass 2 clamps `SameAtoms` against
        // exact post-return-inference `max_args` as well).
        let safe_args = if src == InferSource::Static {
            arg_count.min(site.max_args)
        } else {
            arg_count.min(8)
        };
        let sym_id = resolved_call_sigs.len();
        call_sig_sources.insert(target.clone(), src);
        resolved_call_sigs.push(CallSig {
            sym_id,
            target: target.clone(),
            arg_count: safe_args,
            ret_count: ret_count.min(2),
            varg_count: varg_count.min(8),
            vret_count: vret_count.min(8),
            uses_sret,
            sret_override: None,
        });
        added.insert(target.clone());
    }

    // Resolve indirect signatures (explicit overrides -> LLVM oracle / vtable hints -> static).
    let mut final_indirect = explicit_indirect_sigs.clone();
    let mut inferred_blr = BTreeMap::new();
    let mut inferred_tail_br = BTreeMap::new();
    let oracle_ic_entries: Vec<((usize, usize, bool), bool)> = matched_oracle
        .as_ref()
        .map(|ll| {
            ll.indirect_calls
                .iter()
                .map(|ic| (oracle.resolve_indirect_call_sig_with_sret(ic), ic.is_tail))
                .collect()
        })
        .unwrap_or_default();
    let oracle_ic_sigs: Vec<(usize, usize, bool)> =
        oracle_ic_entries.iter().map(|&(s, _)| s).collect();
    let oracle_non_tail_sigs: Vec<(usize, usize, bool)> = oracle_ic_entries
        .iter()
        .filter(|&&(_, is_tail)| !is_tail)
        .map(|&(s, _)| s)
        .collect();
    let oracle_tail_sigs: Vec<(usize, usize, bool)> = oracle_ic_entries
        .iter()
        .filter(|&&(_, is_tail)| is_tail)
        .map(|&(s, _)| s)
        .collect();
    let oracle_uniform_ic: Option<(usize, usize, bool)> =
        if !oracle_ic_sigs.is_empty() && oracle_ic_sigs.iter().all(|&s| s == oracle_ic_sigs[0]) {
            Some(oracle_ic_sigs[0])
        } else {
            None
        };
    let unresolved_blr: Vec<usize> = site_inf
        .blr
        .keys()
        .copied()
        .filter(|&off| final_indirect.lookup_blr(off).is_none())
        .collect();
    let unresolved_tail_br: Vec<usize> = site_inf
        .tail_br
        .keys()
        .copied()
        .filter(|&off| final_indirect.lookup_tail_br(off).is_none())
        .collect();
    let positional_blr_only = unresolved_tail_br.is_empty()
        && oracle_ic_sigs.len() == unresolved_blr.len()
        && !unresolved_blr.is_empty();
    let positional_tail_only = unresolved_blr.is_empty()
        && oracle_ic_sigs.len() == unresolved_tail_br.len()
        && !unresolved_tail_br.is_empty();
    let positional_split_match = !unresolved_blr.is_empty()
        && !unresolved_tail_br.is_empty()
        && oracle_non_tail_sigs.len() == unresolved_blr.len()
        && oracle_tail_sigs.len() == unresolved_tail_br.len();

    // For explicit `--indirect-sig <off>:args:0` without `:sret`/`:nosret`, preserve static `sret`.
    for (&off, &(_, _, site_sret)) in &site_inf.blr {
        if let Some((_, rets)) = final_indirect.lookup_blr(off) {
            if rets == 0 && final_indirect.lookup_blr_sret(off).is_none() && site_sret {
                final_indirect.blr_sret_by_off.insert(off, true);
            }
        }
    }

    for (idx, &off) in unresolved_blr.iter().enumerate() {
        let (args, rets, uses_sret) = if let Some(sig) = oracle_uniform_ic {
            sig
        } else if positional_blr_only {
            oracle_ic_sigs[idx]
        } else if positional_split_match {
            oracle_non_tail_sigs[idx]
        } else {
            site_inf.blr[&off]
        };
        final_indirect.blr_by_off.insert(off, (args, rets));
        let va = simd_site_inf.blr_vargs.get(&off).copied().unwrap_or(0).min(8);
        let vr = simd_site_inf.blr_vrets.get(&off).copied().unwrap_or(0).min(8);
        if va > 0 || vr > 0 {
            final_indirect.blr_v_by_off.insert(off, (va, vr));
        }
        if final_indirect.lookup_blr_sret(off).is_none() && uses_sret {
            final_indirect.blr_sret_by_off.insert(off, true);
        }
        inferred_blr.insert(off, (args, rets));
    }
    for (idx, &off) in unresolved_tail_br.iter().enumerate() {
        let args = if let Some((a, _, _)) = oracle_uniform_ic {
            a
        } else if positional_tail_only {
            oracle_ic_sigs[idx].0
        } else if positional_split_match {
            oracle_tail_sigs[idx].0
        } else {
            site_inf.tail_br[&off]
        };
        final_indirect.tail_br_by_off.insert(off, args);
        let va = simd_site_inf
            .tail_br_vargs
            .get(&off)
            .copied()
            .unwrap_or(0)
            .min(8);
        if va > 0 {
            final_indirect.tail_br_v_by_off.insert(off, va);
        }
        inferred_tail_br.insert(off, args);
    }

    // Rebuild CFG with resolved callee/indirect arg_counts so backward liveness sees all
    // forwarded call/tail-call arguments (including chained builder calls passing `x0`/`x1`).
    let resolved_self_sig = resolved_call_sigs
        .iter()
        .find(|cs| cs.target == self_target)
        .cloned();
    let mut cfg = fn_lift::build_fn_mach_cfg_with_overrides(
        bytes,
        &atom.relocs,
        &resolved_call_sigs,
        &final_indirect,
        max_block_insns,
        &extra_noreturn,
        &override_returning,
        rodata,
        resolved_self_sig.as_ref().or(Some(&probe_self_sig)),
        entry_off,
        unreachable_blocks,
    )?;
    let mut succs = fn_lift::build_succs(&cfg)?;

    // Pass 2a: Re-probe post-call `x0`/`x1` liveness with resolved callee `arg_count`s so
    // chained calls (`bl f; ...; bl f` passing `x0`/`x1` as the next call's argument) and
    // 2-register return forwarding upgrade callee `ret_count`s.
    let post2 = infer_post_call_rets(&cfg, &succs, true, known_ret_count);
    let mut rets_changed = false;
    for cs in &mut resolved_call_sigs {
        if cs.uses_sret {
            continue;
        }
        let Some(&src) = call_sig_sources.get(&cs.target) else {
            continue;
        };
        let new_rc = match src {
            InferSource::Static => post2.direct_fwd.get(&cs.target).copied().unwrap_or(0),
            InferSource::SameAtoms => post2.direct_strict.get(&cs.target).copied().unwrap_or(0),
            InferSource::Cli
            | InferSource::LlvmOracle
            | InferSource::Dwarf
            | InferSource::DwarfAndStatic
            | InferSource::Builtin => 0,
        };
        let upgraded = cs.ret_count.max(new_rc).min(2);
        if upgraded != cs.ret_count {
            cs.ret_count = upgraded;
            rets_changed = true;
        }
    }
    for (&off, entry) in &mut inferred_blr {
        if final_indirect.lookup_blr_sret(off).unwrap_or(false) {
            continue;
        }
        if let Some(&rc2) = post2.blr_fwd.get(&off) {
            let upgraded = entry.1.max(rc2).min(2);
            if upgraded != entry.1 {
                entry.1 = upgraded;
                final_indirect.blr_by_off.insert(off, *entry);
                rets_changed = true;
            }
        }
    }
    if rets_changed {
        let updated_self_sig = resolved_call_sigs
            .iter()
            .find(|cs| cs.target == self_target)
            .cloned();
        cfg = fn_lift::build_fn_mach_cfg_with_overrides(
            bytes,
            &atom.relocs,
            &resolved_call_sigs,
            &final_indirect,
            max_block_insns,
            &extra_noreturn,
            &override_returning,
            rodata,
            updated_self_sig.as_ref().or(Some(&probe_self_sig)),
            entry_off,
            unreachable_blocks,
        )?;
        succs = fn_lift::build_succs(&cfg)?;
    }

    // Pass 2b: Clamp `Static` `arg_count` against exact materializable `k_max` computed with
    // resolved callee `ret_count`s (`SameAtoms` callees use their inferred signature or
    // `varargs_fixed_args` and rely on `readReg64OrUndef` for sparse dead argument holes).
    let exact_prep = infer_call_prep(&cfg, &succs);
    let mut args_changed = false;
    for cs in &mut resolved_call_sigs {
        let Some(&src) = call_sig_sources.get(&cs.target) else {
            continue;
        };
        if src == InferSource::Static {
            if let Some(&exact_max) = exact_prep.direct_k_max.get(&cs.target) {
                if cs.arg_count > exact_max {
                    cs.arg_count = exact_max;
                    args_changed = true;
                }
            }
        }
    }
    if args_changed {
        let updated_self_sig = resolved_call_sigs
            .iter()
            .find(|cs| cs.target == self_target)
            .cloned();
        cfg = fn_lift::build_fn_mach_cfg_with_overrides(
            bytes,
            &atom.relocs,
            &resolved_call_sigs,
            &final_indirect,
            max_block_insns,
            &extra_noreturn,
            &override_returning,
            rodata,
            updated_self_sig.as_ref().or(Some(&probe_self_sig)),
            entry_off,
            unreachable_blocks,
        )?;
        succs = fn_lift::build_succs(&cfg)?;
    }

    let varargs_fixed_args = detect_varargs_fixed_args(&cfg);

    // Same-file caller-use signal: when no explicit/oracle/DWARF return spec is available,
    // check whether sibling atoms in the same `*Atoms.lean` call this atom and strictly read
    // `x0` (or `x0, x1`) after `bl`. Used both to keep `x0` live on pass-through `ret` functions
    // and to prevent dropping `x0` to void when a returned constant is also read locally.
    let same_file_caller_rets = if explicit_ret.is_none()
        && matched_oracle.is_none()
        && matched_dwarf.is_none()
        && self_shim_sig.is_none()
    {
        infer_same_file_caller_rets(atom, all_atoms, export_map, rodata, lean_dir)
    } else {
        0
    };

    // Determine entry `--args`.
    let (entry_args, args_source) = if let Some(cli_args) = explicit_args {
        (cli_args, InferSource::Cli)
    } else {
        let caller_ret_probe: Vec<u8> = (0..same_file_caller_rets.min(2) as u8).collect();
        let ret_probe: &[u8] = match &explicit_ret {
            Some(r) => r.as_slice(),
            None => match &matched_oracle {
                Some(ll) => ll.ret_regs.as_slice(),
                None => match &matched_dwarf {
                    Some(dw) => dw.ret_regs.as_slice(),
                    None => caller_ret_probe.as_slice(),
                },
            },
        };
        let (live_in, _) = compute_gpr_liveness(&cfg, &succs, ret_probe);
        let entry_live = live_in[cfg.entry];
        let static_x0_7 = (0..8)
            .filter(|&r| entry_live[r])
            .map(|r| r + 1)
            .max()
            .unwrap_or(0);
        let static_x8 = entry_live[8];

        if let Some(ll) = &matched_oracle {
            let oracle_x0_7 = ll.positional_arg_count();
            let count = oracle_x0_7.max(static_x0_7);
            let mut regs: Vec<u8> = Vec::new();
            // Order `x8` first for `sret` functions to match `abiEntryLocsSret`.
            if ll.uses_sret || static_x8 {
                regs.push(8);
            }
            for r in 0..count as u8 {
                regs.push(r);
            }
            (regs, InferSource::LlvmOracle)
        } else if let Some(dw) = &matched_dwarf {
            let dwarf_x0_7 = dw.positional_arg_count();
            let count = dwarf_x0_7.max(static_x0_7);
            let mut regs: Vec<u8> = (0..count as u8).collect();
            if dw.uses_sret || static_x8 {
                regs.insert(0, 8);
            }
            let src = if count == dwarf_x0_7 && (dw.uses_sret || !static_x8) {
                InferSource::Dwarf
            } else {
                InferSource::DwarfAndStatic
            };
            (regs, src)
        } else if let Some((ba, _)) = self_shim_sig {
            let count = ba.max(static_x0_7).min(8);
            let mut regs: Vec<u8> = (0..count as u8).collect();
            if static_x8 {
                regs.insert(0, 8);
            }
            (regs, InferSource::Builtin)
        } else {
            let mut regs: Vec<u8> = (0..static_x0_7 as u8).collect();
            if static_x8 {
                regs.insert(0, 8);
            }
            (regs, InferSource::Static)
        }
    };

    // Determine return `--ret`.
    let tail_target_rets: Vec<Option<usize>> = resolved_call_sigs
        .iter()
        .filter(|cs| reachable_jump_targets.contains(&cs.target))
        .map(|cs| {
            let src = call_sig_sources.get(&cs.target).copied();
            if matches!(
                src,
                Some(
                    InferSource::Cli
                        | InferSource::LlvmOracle
                        | InferSource::Dwarf
                        | InferSource::SameAtoms
                        | InferSource::Builtin
                )
            ) {
                Some(cs.ret_count)
            } else {
                None
            }
        })
        .collect();

    let has_explicit_ret = explicit_ret.is_some();
    let (ret_regs, ret_source) = if let Some(cli_ret) = explicit_ret {
        (cli_ret, InferSource::Cli)
    } else if let Some(ll) = &matched_oracle {
        if entry_args.contains(&8) && !ll.uses_sret {
            (Vec::new(), InferSource::Static)
        } else {
            (ll.ret_regs.clone(), InferSource::LlvmOracle)
        }
    } else if let Some(dw) = &matched_dwarf {
        if entry_args.contains(&8) && !dw.uses_sret {
            (Vec::new(), InferSource::DwarfAndStatic)
        } else {
            (dw.ret_regs.clone(), InferSource::Dwarf)
        }
    } else if let Some((_, br)) = self_shim_sig {
        ((0..br as u8).collect(), InferSource::Builtin)
    } else {
        (
            infer_ret_regs_static(
                &cfg,
                &succs,
                &entry_args,
                &tail_target_rets,
                same_file_caller_rets,
            ),
            InferSource::Static,
        )
    };

    let tail_target_vrets: Vec<Option<usize>> = resolved_call_sigs
        .iter()
        .filter(|cs| reachable_jump_targets.contains(&cs.target))
        .map(|cs| {
            if explicit_call_map.contains_key(&cs.target) || cs.vret_count > 0 {
                Some(cs.vret_count)
            } else {
                None
            }
        })
        .collect();
    let ret_vregs = if let Some(cli_vret) = explicit_ret_vregs {
        cli_vret
    } else if has_explicit_ret {
        // Explicit `--ret` without any `v*` registers specifies GPR-only or void return.
        Vec::new()
    } else if matched_oracle
        .as_ref()
        .is_some_and(|ll| !ll.may_use_simd_ret())
    {
        Vec::new()
    } else {
        infer_ret_vregs_static(&cfg, &succs, &entry_args, &tail_target_vrets)
    };
    let entry_vargs = if let Some(cli_vargs) = explicit_vargs {
        cli_vargs
    } else {
        infer_entry_vargs_static(&cfg, &succs, &ret_vregs)
    };
    let self_varg_count = entry_vargs
        .iter()
        .copied()
        .filter(|&v| v < 8)
        .map(|v| v as usize + 1)
        .max()
        .unwrap_or(0)
        .min(8);

    // Ensure every auto-inferred `.jump26` tail callee matches the caller's return count
    // (required by `fn_lift::lift_fn`), and every auto-inferred `.selfCall` matches this
    // function's own ABI signature.
    let self_uses_sret = entry_args.contains(&8);
    let self_arg_count = entry_args
        .iter()
        .copied()
        .filter(|&r| r < 8)
        .map(|r| r as usize + 1)
        .max()
        .unwrap_or(0)
        .min(8);
    for cs in &mut resolved_call_sigs {
        if reachable_jump_targets.contains(&cs.target)
            && !explicit_call_map.contains_key(&cs.target)
        {
            cs.ret_count = ret_regs.len();
            cs.vret_count = ret_vregs.len().min(8);
            if let Some((ba, _)) = self_shim_sig {
                if call_sig_sources.get(&cs.target) == Some(&InferSource::Static) {
                    cs.arg_count = cs.arg_count.max(ba).min(8);
                }
            }
        }
        if has_self_call && cs.target == self_target {
            if !explicit_call_map.contains_key(&cs.target) {
                cs.arg_count = self_arg_count;
                cs.ret_count = ret_regs.len().min(2);
                cs.varg_count = self_varg_count;
                cs.vret_count = ret_vregs.len().min(8);
                cs.uses_sret = self_uses_sret;
            } else if cs.sret_override.is_none() {
                cs.uses_sret |= self_uses_sret;
            }
        }
    }

    Ok(ResolvedAbi {
        entry_args,
        entry_vargs,
        args_source,
        ret_regs,
        ret_vregs,
        ret_source,
        call_sigs: resolved_call_sigs,
        call_sig_sources,
        indirect_sigs: final_indirect,
        inferred_blr,
        inferred_tail_br,
        extra_noreturn,
        override_returning,
        matched_dwarf,
        matched_oracle,
        varargs_fixed_args,
    })
}

/// Infer entry args and return registers for `--mode leaf`, consulting `oracle` before DWARF.
pub fn infer_leaf_abi_with_oracle(
    atom: &ParsedCodeAtom,
    bytes: &[u8],
    export_map: &BTreeMap<String, String>,
    dwarf: &DwarfIndex,
    oracle: &OracleIndex,
    explicit_args: Option<Vec<u8>>,
    explicit_ret: Option<Vec<u8>>,
) -> Result<(
    Vec<u8>,
    InferSource,
    Vec<u8>,
    InferSource,
    Option<DwarfFnSig>,
    Option<LlFunction>,
)> {
    let abi = infer_fn_abi_with_oracle(
        atom,
        bytes,
        &[],
        export_map,
        &RodataStore::default(),
        Path::new("."),
        dwarf,
        oracle,
        explicit_args,
        explicit_ret,
        &[],
        &IndirectSigs::default(),
        0,
    )?;
    // Verify the leaf CFG builds cleanly before returning.
    let _ = cfg::build_mach_cfg(bytes)?;
    Ok((
        abi.entry_args,
        abi.args_source,
        abi.ret_regs,
        abi.ret_source,
        abi.matched_dwarf,
        abi.matched_oracle,
    ))
}

/// Format a register slice (`[0, 1]`) as `x0, x1` or `(void)` / `(none)`.
pub fn fmt_reg_list(regs: &[u8], empty_label: &str) -> String {
    if regs.is_empty() {
        empty_label.to_string()
    } else {
        regs.iter()
            .map(|r| format!("x{}", r))
            .collect::<Vec<_>>()
            .join(", ")
    }
}

/// Format GPR + FP/SIMD ABI register slices as `x0, x1, v0` or `(void)` / `(none)`.
pub fn fmt_abi_reg_list(gprs: &[u8], vregs: &[u8], empty_label: &str) -> String {
    if gprs.is_empty() && vregs.is_empty() {
        return empty_label.to_string();
    }
    let mut parts: Vec<String> = gprs.iter().map(|r| format!("x{}", r)).collect();
    parts.extend(vregs.iter().map(|v| format!("v{}", v)));
    parts.join(", ")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::atoms::{AtomBytesSource, ParsedReloc, find_atom_with_exports};
    use crate::dwarf::{DwarfStackLocal, StackBase};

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
            namespace: Some("MyLib".to_string()),
            bytes: AtomBytesSource::Inline(words_to_bytes(words)),
            relocs,
            has_relocs,
        }
    }

    #[test]
    fn infers_lean_module_from_paths() {
        assert_eq!(
            infer_lean_module(Path::new("CaseStudies/Zlib/Generated/ZlibAtoms.lean")).unwrap(),
            "CaseStudies.Zlib.Generated.ZlibAtoms"
        );
        assert_eq!(
            infer_lean_module(Path::new("CaseStudies/Zlib/Proofs/Adler32/Decomp.lean")).unwrap(),
            "CaseStudies.Zlib.Proofs.Adler32.Decomp"
        );
        assert_eq!(
            infer_lean_module(Path::new("./MyPkg/Proofs/WidgetDecomp.lean")).unwrap(),
            "MyPkg.Proofs.WidgetDecomp"
        );
        assert_eq!(
            infer_lean_module(Path::new(
                "../../../.GeneratedLean/GeneratedLean/VDec/BigAtomDecomp.lean"
            ))
            .unwrap(),
            "GeneratedLean.VDec.BigAtomDecomp"
        );
        assert_eq!(
            infer_lean_module(Path::new(
                ".GeneratedLean/GeneratedLean/VDec/BigAtomDecomp.lean"
            ))
            .unwrap(),
            "GeneratedLean.VDec.BigAtomDecomp"
        );
        assert!(infer_lean_module(Path::new(".hidden.lean")).is_err());
    }

    #[test]
    fn find_atom_matches_exports_and_suggests_on_miss() {
        let a1 = mk_atom("widget_add", &[0xd65f_03c0], vec![]);
        let a2 = mk_atom("widget_sub", &[0xd65f_03c0], vec![]);
        let atoms = vec![a1, a2];
        let mut exports = BTreeMap::new();
        exports.insert("public_add".to_string(), "widget_add".to_string());

        assert_eq!(
            find_atom_with_exports(&atoms, &exports, "public_add")
                .unwrap()
                .ident,
            "widget_add"
        );
        let err = find_atom_with_exports(&atoms, &exports, "widg")
            .unwrap_err()
            .to_string();
        assert!(err.contains("did you mean"), "got: {}", err);
        assert!(err.contains("widget_addAtom"), "got: {}", err);
    }

    #[test]
    fn infers_args_and_rets_for_scalar_gap_void_loop_pair_and_sret() {
        let empty_dw = DwarfIndex::default();
        let empty_exp = BTreeMap::new();

        // 1. Gap in used args (`add x0, x0, x2; ret`) -> contiguous `x0, x1, x2`, ret `x0`.
        let gap_words = [0x8b02_0000u32, 0xd65f_03c0];
        let gap_atom = mk_atom("add_gap", &gap_words, vec![]);
        let abi = infer_fn_abi(
            &gap_atom,
            &words_to_bytes(&gap_words),
            &[],
            &empty_exp,
            Path::new("."),
            &empty_dw,
            None,
            None,
            &[],
            &IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert_eq!(abi.entry_args, vec![0, 1, 2]);
        assert_eq!(abi.ret_regs, vec![0]);

        // 2. In-place void loop (`upper_buf`-style: `cbz x1, +20; loop: ldrb w8, [x0]; strb w8, [x0]; add x0, x0, #1; subs x1, x1, #1; b.ne loop; ret`).
        let loop_words = [
            0xb400_00c1u32, // cbz x1, +24 -> ret
            0x3940_0008,    // ldrb w8, [x0]
            0x3900_0008,    // strb w8, [x0]
            0x9100_0400,    // add x0, x0, #1
            0xf100_0421,    // subs x1, x1, #1
            0x54ff_ff81,    // b.ne -16
            0xd65f_03c0,    // ret
        ];
        let loop_atom = mk_atom("inplace_loop", &loop_words, vec![]);
        let abi_loop = infer_fn_abi(
            &loop_atom,
            &words_to_bytes(&loop_words),
            &[],
            &empty_exp,
            Path::new("."),
            &empty_dw,
            None,
            None,
            &[],
            &IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert_eq!(abi_loop.entry_args, vec![0, 1]);
        assert!(
            abi_loop.ret_regs.is_empty(),
            "in-place loop should infer void, got {:?}",
            abi_loop.ret_regs
        );

        // 3. 2-register pair return (`cbz x1, miss; ldr x1, [x0]; mov x0, #1; ret; miss: mov x0, #0; ret`).
        let pair_words = [
            0xb400_0081u32, // cbz x1, +16 -> miss
            0xf940_0001,    // ldr x1, [x0]
            0xd280_0020,    // mov x0, #1
            0xd65f_03c0,    // ret
            0xd280_0000,    // mov x0, #0
            0xd65f_03c0,    // ret
        ];
        let pair_atom = mk_atom("pair_ret", &pair_words, vec![]);
        let abi_pair = infer_fn_abi(
            &pair_atom,
            &words_to_bytes(&pair_words),
            &[],
            &empty_exp,
            Path::new("."),
            &empty_dw,
            None,
            None,
            &[],
            &IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert_eq!(abi_pair.entry_args, vec![0, 1]);
        assert_eq!(abi_pair.ret_regs, vec![0, 1]);

        // 4. `x8` sret writer (`str x0, [x8]; ret`) -> `args = [8, 0]`, `ret = []`.
        let sret_words = [0xf900_0100u32, 0xd65f_03c0];
        let sret_atom = mk_atom("write_sret", &sret_words, vec![]);
        let abi_sret = infer_fn_abi(
            &sret_atom,
            &words_to_bytes(&sret_words),
            &[],
            &empty_exp,
            Path::new("."),
            &empty_dw,
            None,
            None,
            &[],
            &IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert_eq!(abi_sret.entry_args, vec![8, 0]);
        assert!(abi_sret.ret_regs.is_empty());
    }

    #[test]
    fn infers_direct_same_file_builtin_static_and_indirect_calls_with_zero_flags() {
        // Sibling helper in same `*Atoms.lean`: `helper(x0, x1) -> x0` (`add x0, x0, x1; ret`).
        let helper_words = [0x8b01_0000u32, 0xd65f_03c0];
        let helper_atom = mk_atom("helper", &helper_words, vec![]);

        // Caller:
        //   0x00: stp x29, x30, [sp, #-16]!
        //   0x04: mov x29, sp
        //   0x08: mov x1, #7
        //   0x0c: bl helper          (atom:helperAtomId -> same-file: 2 args, 1 ret)
        //   0x10: mov x2, #8
        //   0x14: mov x1, x0
        //   0x18: mov x0, x20        (wait: use x0, x1, x2 prepared for memcpy!)
        //   Actually simpler:
        //   0x00: stp x29, x30, [sp, #-32]!
        //   0x04: stp x19, x20, [sp, #16]
        //   0x08: mov x19, x0         // save fn_ptr
        //   0x0c: mov x0, x1
        //   0x10: mov x1, #7
        //   0x14: bl helper           (atom:helperAtomId -> 2 args, 1 ret)
        //   0x18: mov x20, x0
        //   0x1c: mov x0, x20
        //   0x20: bl free             (sym "free" -> builtin: 1 arg, 0 rets)
        //   0x24: mov x0, x20
        //   0x28: mov x1, #9
        //   0x2c: blr x19             (indirect -> static: 2 args, 1 ret)
        //   0x30: add x0, x0, #1
        //   0x34: ldp x19, x20, [sp, #16]
        //   0x38: ldp x29, x30, [sp], #32
        //   0x3c: ret
        let caller_words = [
            0xa9be_7bfdu32, // stp x29, x30, [sp, #-32]!
            0xa901_53f3,    // stp x19, x20, [sp, #16]
            0xaa00_03f3,    // mov x19, x0
            0xaa01_03e0,    // mov x0, x1
            0xd280_00e1,    // mov x1, #7
            0x9400_0000,    // bl #0  (+0x14: atom:helperAtomId)
            0xaa00_03f4,    // mov x20, x0
            0xaa14_03e0,    // mov x0, x20
            0x9400_0000,    // bl #0  (+0x20: sym "free")
            0xaa14_03e0,    // mov x0, x20
            0xd280_0121,    // mov x1, #9
            0xd63f_0260,    // blr x19 (+0x2c)
            0x9100_0400,    // add x0, x0, #1
            0xa941_53f3,    // ldp x19, x20, [sp, #16]
            0xa8c2_7bfd,    // ldp x29, x30, [sp], #32
            0xd65f_03c0,    // ret
        ];
        let caller_relocs = vec![
            ParsedReloc {
                offset: 0x14,
                kind: RelocKind::Call26,
                target: Some(TargetRef::Atom {
                    id_expr: "helperAtomId".to_string(),
                    sec_off: 0,
                }),
                addend: 0,
            },
            ParsedReloc {
                offset: 0x20,
                kind: RelocKind::Call26,
                target: Some(TargetRef::Sym {
                    name: "free".to_string(),
                    weak: false,
                }),
                addend: 0,
            },
        ];
        let caller_atom = mk_atom("caller", &caller_words, caller_relocs);
        let all_atoms = vec![helper_atom, caller_atom.clone()];
        let caller_bytes = words_to_bytes(&caller_words);

        let abi = infer_fn_abi(
            &caller_atom,
            &caller_bytes,
            &all_atoms,
            &BTreeMap::new(),
            Path::new("."),
            &DwarfIndex::default(),
            None,
            None,
            &[],
            &IndirectSigs::default(),
            64,
        )
        .unwrap();

        assert_eq!(abi.entry_args, vec![0, 1]);
        assert_eq!(abi.ret_regs, vec![0]);

        let helper_sig = abi
            .call_sigs
            .iter()
            .find(|c| matches!(&c.target, TargetRef::Atom { id_expr, .. } if id_expr == "helperAtomId"))
            .unwrap();
        assert_eq!((helper_sig.arg_count, helper_sig.ret_count), (2, 1));
        assert_eq!(abi.call_sig_sources[&helper_sig.target], InferSource::SameAtoms);

        let free_sig = abi
            .call_sigs
            .iter()
            .find(|c| matches!(&c.target, TargetRef::Sym { name, .. } if name == "free"))
            .unwrap();
        assert_eq!((free_sig.arg_count, free_sig.ret_count), (1, 0));
        assert_eq!(abi.call_sig_sources[&free_sig.target], InferSource::Builtin);

        assert_eq!(abi.indirect_sigs.lookup_blr(0x2c), Some((2, 1)));

        // Full end-to-end lift must succeed with zero manual CLI flags!
        let mach = fn_lift::build_fn_mach_cfg_with_options(
            &caller_bytes,
            &caller_atom.relocs,
            &abi.call_sigs,
            &abi.indirect_sigs,
            64,
            &abi.extra_noreturn,
        )
        .unwrap();
        let layout = fn_lift::infer_frame_layout(&mach, 0, &[]).unwrap();
        let hints = fn_lift::compute_fn_hints(&mach, layout, &abi.entry_args, &abi.ret_regs).unwrap();
        let ir = fn_lift::lift_fn(&mach, &hints).unwrap();
        assert_eq!(ir.params.len(), 2);
        assert_eq!(ir.ret_tys.len(), 1);
    }

    #[test]
    fn promotes_directly_stored_and_escaped_stack_buffer_to_alloca() {
        // Local 16-byte stack buffer at `[sp+0..sp+16]` with `[sp+16..sp+32]` saving `x29, x30`:
        //   0x00: sub sp, sp, #32
        //   0x04: stp x29, x30, [sp, #16]
        //   0x08: str x0, [sp, #0]       // direct store into local buffer!
        //   0x0c: str xzr, [sp, #8]      // second half of local buffer!
        //   0x10: add x0, sp, #0         // escape &buf[0] to callee!
        //   0x14: mov x1, #2
        //   0x18: bl sink_buf
        //   0x1c: ldp x29, x30, [sp, #16]
        //   0x20: add sp, sp, #32
        //   0x24: ret
        let words = [
            0xd100_83ffu32, // sub sp, sp, #32
            0xa901_7bfd,    // stp x29, x30, [sp, #16]
            0xf900_03e0,    // str x0, [sp]
            0xf900_07ff,    // str xzr, [sp, #8]
            0x9100_03e0,    // add x0, sp, #0
            0xd280_0041,    // mov x1, #2
            0x9400_0000,    // bl sink_buf
            0xa941_7bfd,    // ldp x29, x30, [sp, #16]
            0x9100_83ff,    // add sp, sp, #32
            0xd65f_03c0,    // ret
        ];
        let relocs = vec![ParsedReloc {
            offset: 0x18,
            kind: RelocKind::Call26,
            target: Some(TargetRef::Sym {
                name: "sink_buf".to_string(),
                weak: false,
            }),
            addend: 0,
        }];
        let atom = mk_atom("buf_caller", &words, relocs);
        let bytes = words_to_bytes(&words);

        let abi = infer_fn_abi(
            &atom,
            &bytes,
            &[],
            &BTreeMap::new(),
            Path::new("."),
            &DwarfIndex::default(),
            None,
            None,
            &[],
            &IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert_eq!(abi.entry_args, vec![0]);
        assert_eq!(abi.call_sigs.len(), 1);
        assert_eq!(abi.call_sigs[0].arg_count, 2);

        let mach = fn_lift::build_fn_mach_cfg_with_options(
            &bytes,
            &atom.relocs,
            &abi.call_sigs,
            &abi.indirect_sigs,
            64,
            &abi.extra_noreturn,
        )
        .unwrap();

        // Both without DWARF (callee-spill boundary) and with DWARF (`size = 16`),
        // `[0..16)` must be promoted from private slots to a single 16-byte Alloca!
        for locals in [
            vec![],
            vec![DwarfStackLocal {
                name: "buf".to_string(),
                base: StackBase::Sp,
                offset: 0,
                size: 16,
            }],
        ] {
            let layout = fn_lift::infer_frame_layout_with_dwarf(&mach, 0, &[], &locals).unwrap();
            assert!(
                layout
                    .regions
                    .iter()
                    .any(|r| matches!(r, fn_lift::FrameRegion::Alloca { off: 0, sz: 16, .. })),
                "expected Alloca(0, 16), got {:?}",
                layout.regions
            );
            let hints =
                fn_lift::compute_fn_hints(&mach, layout, &abi.entry_args, &abi.ret_regs).unwrap();
            let ir = fn_lift::lift_fn(&mach, &hints).unwrap();
            assert_eq!(ir.allocas, vec![16]);
        }

        // With DWARF marking `sink_buf` and `buf_caller` void, return inference is exact (`[]`).
        let dw_json = r#"{
            "functions": [
                {
                    "name": "sink_buf",
                    "dwarf": {
                        "name": "sink_buf",
                        "return_type": "void",
                        "params": [
                            { "name": "p", "c_type": "uint64_t *", "byte_size": 8, "entry_location": "x0" },
                            { "name": "n", "c_type": "size_t", "byte_size": 8, "entry_location": "x1" }
                        ]
                    }
                },
                {
                    "name": "buf_caller",
                    "dwarf": {
                        "name": "buf_caller",
                        "return_type": "void",
                        "params": [
                            { "name": "seed", "c_type": "uint64_t", "byte_size": 8, "entry_location": "x0" }
                        ]
                    }
                }
            ]
        }"#;
        let scratch = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../target/test_infer_dwarf_json");
        let _ = std::fs::create_dir_all(&scratch);
        let idx_path = scratch.join("BufIndex.json");
        std::fs::write(&idx_path, dw_json).unwrap();
        let dw_idx = DwarfIndex::load_path(&idx_path).unwrap();
        let _ = std::fs::remove_dir_all(&scratch);

        let abi_dw = infer_fn_abi(
            &atom,
            &bytes,
            &[],
            &BTreeMap::new(),
            Path::new("."),
            &dw_idx,
            None,
            None,
            &[],
            &IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert_eq!(abi_dw.entry_args, vec![0]);
        assert_eq!(abi_dw.args_source, InferSource::Dwarf);
        assert!(abi_dw.ret_regs.is_empty());
        assert_eq!(abi_dw.ret_source, InferSource::Dwarf);
        assert_eq!(abi_dw.call_sigs[0].arg_count, 2);
        assert_eq!(abi_dw.call_sigs[0].ret_count, 0);
        assert_eq!(
            abi_dw.call_sig_sources[&abi_dw.call_sigs[0].target],
            InferSource::Dwarf
        );
    }

    #[test]
    fn llvm_oracle_infers_sret_first_noreturn_direct_callee_and_indirect_vtable_sig() {
        use crate::atoms::ParsedReloc;
        use crate::llvm_oracle::{parse_clang_layouts, parse_ll};

        let ll = r#"
@_ZTV6Widget = constant { [4 x ptr] } { [4 x ptr] [ptr null, ptr @_ZTI6Widget, ptr @_ZN6WidgetD1Ev, ptr @_ZN6Widget4stepEmm] }

define void @sret_writer(ptr sret(%Big) %out, i64 %val) {
entry:
  ret void
}

define i64 @vtable_caller(ptr %obj, i64 %a, i64 %b) {
entry:
  %vptr = load ptr, ptr %obj, align 8, !tbaa !2
  %slot = getelementptr inbounds nuw i8, ptr %vptr, i64 8
  %fp = load ptr, ptr %slot, align 8
  %r = call i64 %fp(ptr %obj, i64 %a, i64 %b)
  ret i64 %r
}

define i64 @_ZN6Widget4stepEmm(ptr %this, i64 %a, i64 %b) {
entry:
  ret i64 %a
}

declare void @custom_panic_trap() #0
attributes #0 = { cold noreturn }

!0 = !{!"Simple C++ TBAA"}
!1 = !{!"vtable pointer", !0, i64 0}
!2 = !{!1, !1, i64 0}
"#;
        let layouts = r#"
Vtable for 'Widget' (4 entries).
   0 | offset_to_top (0)
   1 | Widget RTTI
       -- (Widget, 0) vtable address --
   2 | Widget::~Widget()
   3 | unsigned long Widget::step(unsigned long, unsigned long)
"#;
        let mut oracle = OracleIndex::default();
        oracle.merge_ll(parse_ll(ll));
        oracle.merge_clang_layouts(parse_clang_layouts(layouts));

        // 1. `sret` orders `x8` FIRST (`[8, 0]`) matching `abiEntryLocsSret`.
        let sret_words = [0xf900_0100u32, 0xd65f_03c0]; // str x0, [x8]; ret
        let sret_atom = mk_atom("sret_writer", &sret_words, vec![]);
        let abi_sret = infer_fn_abi_with_oracle(
            &sret_atom,
            &words_to_bytes(&sret_words),
            &[],
            &BTreeMap::new(),
            &RodataStore::default(),
            Path::new("."),
            &DwarfIndex::default(),
            &oracle,
            None,
            None,
            &[],
            &IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert_eq!(abi_sret.entry_args, vec![8, 0]);
        assert_eq!(abi_sret.args_source, InferSource::LlvmOracle);
        assert!(abi_sret.ret_regs.is_empty());
        assert_eq!(abi_sret.ret_source, InferSource::LlvmOracle);

        // 2. Indirect `blr` recovers `(3, 1)` from LLVM/vtable metadata + `noreturn` callee pruned.
        // +0x00: cbnz x1, +0x14 (to +0x14 cold panic)
        // +0x04: ldr x9, [x0]
        // +0x08: ldr x9, [x9, #8]
        // +0x0c: blr x9
        // +0x10: ret
        // +0x14: bl custom_panic_trap
        let vcall_words = [
            0xb500_00a1u32, // cbnz x1, +0x14
            0xf940_0009,    // ldr x9, [x0]
            0xf940_0529,    // ldr x9, [x9, #8]
            0xd63f_0120,    // blr x9
            0xd65f_03c0,    // ret
            0x9400_0000,    // bl custom_panic_trap
        ];
        let vcall_relocs = vec![ParsedReloc {
            offset: 0x14,
            kind: RelocKind::Call26,
            target: Some(TargetRef::Sym {
                name: "custom_panic_trap".to_string(),
                weak: false,
            }),
            addend: 0,
        }];
        let vcall_atom = mk_atom("vtable_caller", &vcall_words, vcall_relocs);
        let abi_vcall = infer_fn_abi_with_oracle(
            &vcall_atom,
            &words_to_bytes(&vcall_words),
            &[],
            &BTreeMap::new(),
            &RodataStore::default(),
            Path::new("."),
            &DwarfIndex::default(),
            &oracle,
            None,
            None,
            &[],
            &IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert_eq!(abi_vcall.entry_args, vec![0, 1, 2]);
        assert_eq!(abi_vcall.ret_regs, vec![0]);
        assert_eq!(abi_vcall.inferred_blr.get(&0x0c), Some(&(3, 1)));
        assert!(abi_vcall.extra_noreturn.contains(&TargetRef::Sym {
            name: "custom_panic_trap".to_string(),
            weak: false,
        }));
    }

    #[test]
    fn diamond_call_graph_memoizes_sibling_inference() {
        // 24-layer diamond DAG: node i calls both branches of layer (i+1), so unmemoized DFS
        // explores 2^24 paths and hangs, while memoized inference finishes in milliseconds.
        let leaf_words = [
            0x9100_0400u32, // add x0, x0, #1
            0xd65f_03c0,    // ret
        ];
        let caller_words = [
            0xa9bf_7bfdu32, // stp x29, x30, [sp, #-16]!
            0x9400_0000,    // bl target_a (reloc at +4)
            0x9400_0000,    // bl target_b (reloc at +8)
            0xa8c1_7bfd,    // ldp x29, x30, [sp], #16
            0xd65f_03c0,    // ret
        ];
        let depth = 24usize;
        let mut all_atoms = Vec::new();
        for layer in 0..depth {
            for branch in 0..2 {
                let name = format!("d_{layer}_{branch}");
                let (next_a, next_b) = if layer + 1 == depth {
                    ("leaf_fn".to_string(), "leaf_fn".to_string())
                } else {
                    (format!("d_{}_0", layer + 1), format!("d_{}_1", layer + 1))
                };
                let relocs = vec![
                    crate::atoms::ParsedReloc {
                        offset: 4,
                        kind: RelocKind::Call26,
                        target: Some(TargetRef::Sym {
                            name: next_a,
                            weak: false,
                        }),
                        addend: 0,
                    },
                    crate::atoms::ParsedReloc {
                        offset: 8,
                        kind: RelocKind::Call26,
                        target: Some(TargetRef::Sym {
                            name: next_b,
                            weak: false,
                        }),
                        addend: 0,
                    },
                ];
                all_atoms.push(mk_atom(&name, &caller_words, relocs));
            }
        }
        all_atoms.push(mk_atom("leaf_fn", &leaf_words, vec![]));
        let root = &all_atoms[0];
        let abi = infer_fn_abi(
            root,
            &words_to_bytes(&caller_words),
            &all_atoms,
            &BTreeMap::new(),
            Path::new("."),
            &DwarfIndex::default(),
            None,
            None,
            &[],
            &IndirectSigs::default(),
            0,
        )
        .unwrap();
        assert_eq!(abi.entry_args, vec![0]);
        assert_eq!(abi.ret_regs, vec![0]);
    }

    #[test]
    fn llvm_oracle_splits_tail_and_non_tail_indirect_call_sigs_regardless_of_ir_order() {
        use crate::llvm_oracle::parse_ll;

        // LLVM IR puts a 1-arg `tail call` BEFORE a 3-arg non-tail `call`, while machine code
        // places `blr` before `br`: `infer_fn_abi_with_oracle` must NOT swap their arities.
        let ll = r#"
define i64 @mixed_indirect(ptr %obj, i64 %a, i64 %b, ptr %fp_tail, ptr %fp_blr) {
fast_tail:
  %tr = tail call i64 %fp_tail(ptr %obj)
  ret i64 %tr
slow_blr:
  %r = call i64 %fp_blr(ptr %obj, i64 %a, i64 %b)
  ret i64 %r
}
"#;
        let mut oracle = OracleIndex::default();
        oracle.merge_ll(parse_ll(ll));

        // +0x00: cbz x1, +0x0c (to +0x0c tail br x3)
        // +0x04: blr x4
        // +0x08: ret
        // +0x0c: br x3
        let words = [
            0xb400_0061u32, // cbz x1, +0x0c
            0xd63f_0080,    // blr x4
            0xd65f_03c0,    // ret
            0xd61f_0060,    // br x3
        ];
        let atom = mk_atom("mixed_indirect", &words, vec![]);
        let abi = infer_fn_abi_with_oracle(
            &atom,
            &words_to_bytes(&words),
            &[],
            &BTreeMap::new(),
            &RodataStore::default(),
            Path::new("."),
            &DwarfIndex::default(),
            &oracle,
            None,
            None,
            &[],
            &IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert_eq!(abi.inferred_blr.get(&0x04), Some(&(3, 1)));
        assert_eq!(abi.inferred_tail_br.get(&0x0c), Some(&1));
    }

    #[test]
    fn rust_alloc_shims_well_known_external_and_single_insn_sibling_atoms() {
        // 1. Direct well-known lookup across 2/3 leading underscores and `.text.` prefixes.
        for (sym, expected) in [
            ("___rust_alloc", (2, 1)),
            ("__rust_alloc", (2, 1)),
            (".text.___rust_alloc", (2, 1)),
            ("___rust_dealloc", (3, 0)),
            ("__rust_dealloc", (3, 0)),
            ("___rust_realloc", (4, 1)),
            ("__rust_realloc", (4, 1)),
            ("___rust_alloc_zeroed", (2, 1)),
            ("__rust_alloc_zeroed", (2, 1)),
            ("__rdl_alloc", (2, 1)),
            ("__rdl_dealloc", (3, 0)),
        ] {
            assert_eq!(
                well_known_callee_sig(sym),
                Some(expected),
                "unexpected well_known_callee_sig for `{}`",
                sym
            );
        }

        // 2. 1-instruction tail-jump sibling shims in the SAME `*Atoms.lean` (`b custom_*` / `b malloc`).
        //    Previously sibling-atom inference inferred `0:1` or `1:1` instead of exact Rust alloc arities.
        let jump_word = [0x1400_0000u32]; // b #0 (Jump26)
        let mk_shim = |ident: &str, debug_name: &str, tail_target: &str| {
            let mut a = mk_atom(
                ident,
                &jump_word,
                vec![ParsedReloc {
                    offset: 0,
                    kind: RelocKind::Jump26,
                    target: Some(TargetRef::Sym {
                        name: tail_target.to_string(),
                        weak: false,
                    }),
                    addend: 0,
                }],
            );
            a.debug_name = debug_name.to_string();
            a
        };

        let shim_alloc = mk_shim("rust_alloc_shim", ".text.___rust_alloc", "malloc");
        let shim_dealloc = mk_shim("rust_dealloc_shim", ".text.___rust_dealloc", "custom_free");
        let shim_realloc = mk_shim("rust_realloc_shim", ".text.___rust_realloc", "custom_realloc");
        let shim_zeroed = mk_shim(
            "rust_alloc_zeroed_shim",
            ".text.___rust_alloc_zeroed",
            "custom_calloc",
        );

        let mut exports = BTreeMap::new();
        exports.insert("___rust_alloc".to_string(), "rust_alloc_shim".to_string());
        exports.insert("___rust_dealloc".to_string(), "rust_dealloc_shim".to_string());
        exports.insert("___rust_realloc".to_string(), "rust_realloc_shim".to_string());
        exports.insert(
            "___rust_alloc_zeroed".to_string(),
            "rust_alloc_zeroed_shim".to_string(),
        );

        // Caller calls all four sibling shims (mix of TargetRef::Sym and TargetRef::Atom) plus external `__rust_dealloc`.
        let caller_words = [
            0xa9bf_7bfdu32, // 0x00: stp x29, x30, [sp, #-16]!
            0x9100_03fd,    // 0x04: mov x29, sp
            0x9400_0000,    // 0x08: bl ___rust_alloc (sibling Sym)
            0x9400_0000,    // 0x0c: bl rust_dealloc_shimAtomId (sibling Atom)
            0x9400_0000,    // 0x10: bl ___rust_realloc (sibling Sym)
            0x9400_0000,    // 0x14: bl rust_alloc_zeroed_shimAtomId (sibling Atom)
            0x9400_0000,    // 0x18: bl __rust_dealloc (external Sym)
            0xa8c1_7bfd,    // 0x1c: ldp x29, x30, [sp], #16
            0xd65f_03c0,    // 0x20: ret
        ];
        let t_alloc = TargetRef::Sym {
            name: "___rust_alloc".to_string(),
            weak: false,
        };
        let t_dealloc = TargetRef::Atom {
            id_expr: "rust_dealloc_shimAtomId".to_string(),
            sec_off: 0,
        };
        let t_realloc = TargetRef::Sym {
            name: "___rust_realloc".to_string(),
            weak: false,
        };
        let t_zeroed = TargetRef::Atom {
            id_expr: "rust_alloc_zeroed_shimAtomId".to_string(),
            sec_off: 0,
        };
        let t_ext_dealloc = TargetRef::Sym {
            name: "__rust_dealloc".to_string(),
            weak: false,
        };

        let caller_relocs = vec![
            ParsedReloc { offset: 0x08, kind: RelocKind::Call26, target: Some(t_alloc.clone()), addend: 0 },
            ParsedReloc { offset: 0x0c, kind: RelocKind::Call26, target: Some(t_dealloc.clone()), addend: 0 },
            ParsedReloc { offset: 0x10, kind: RelocKind::Call26, target: Some(t_realloc.clone()), addend: 0 },
            ParsedReloc { offset: 0x14, kind: RelocKind::Call26, target: Some(t_zeroed.clone()), addend: 0 },
            ParsedReloc { offset: 0x18, kind: RelocKind::Call26, target: Some(t_ext_dealloc.clone()), addend: 0 },
        ];
        let caller = mk_atom("alloc_caller", &caller_words, caller_relocs);
        let all_atoms = vec![
            caller.clone(),
            shim_alloc,
            shim_dealloc.clone(),
            shim_realloc,
            shim_zeroed,
        ];
        let abi = infer_fn_abi(
            &caller,
            &words_to_bytes(&caller_words),
            &all_atoms,
            &exports,
            Path::new("."),
            &DwarfIndex::default(),
            None,
            None,
            &[],
            &IndirectSigs::default(),
            64,
        )
        .unwrap();

        let lookup = |t: &TargetRef| {
            let cs = abi.call_sigs.iter().find(|c| &c.target == t).unwrap();
            (cs.arg_count, cs.ret_count, cs.uses_sret)
        };
        assert_eq!(lookup(&t_alloc), (2, 1, false));
        assert_eq!(lookup(&t_dealloc), (3, 0, false));
        assert_eq!(lookup(&t_realloc), (4, 1, false));
        assert_eq!(lookup(&t_zeroed), (2, 1, false));
        assert_eq!(lookup(&t_ext_dealloc), (3, 0, false));

        // 3. Lifting the 1-instruction `___rust_dealloc` shim directly also yields 3 args, 0 rets.
        let dealloc_abi = infer_fn_abi(
            &shim_dealloc,
            &words_to_bytes(&jump_word),
            &all_atoms,
            &exports,
            Path::new("."),
            &DwarfIndex::default(),
            None,
            None,
            &[],
            &IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert_eq!(dealloc_abi.entry_args, vec![0, 1, 2]);
        assert!(dealloc_abi.ret_regs.is_empty());
        assert_eq!(dealloc_abi.call_sigs[0].arg_count, 3);
        assert_eq!(dealloc_abi.call_sigs[0].ret_count, 0);
    }

    #[test]
    fn rust_sret_functions_infer_void_return_despite_x0_writes_calls_and_tailcalls() {
        let empty_dw = DwarfIndex::default();
        let empty_exp = BTreeMap::new();

        // 1. `sret` function calling `memcpy(x8, x0, x1)` (returns `x0`, unread before `ret`):
        //    must infer `entry_args = [8, 0, 1]` and `ret_regs = []` (void), NOT `[0]`.
        let memcpy_sret_words = [
            0xa9bf_7bfdu32, // 0x00: stp x29, x30, [sp, #-16]!
            0x9100_03fd,    // 0x04: mov x29, sp
            0xaa01_03e2,    // 0x08: mov x2, x1
            0xaa00_03e1,    // 0x0c: mov x1, x0
            0xaa08_03e0,    // 0x10: mov x0, x8
            0x9400_0000,    // 0x14: bl memcpy
            0xa8c1_7bfd,    // 0x18: ldp x29, x30, [sp], #16
            0xd65f_03c0,    // 0x1c: ret
        ];
        let memcpy_sret = mk_atom(
            "copy_into_sret",
            &memcpy_sret_words,
            vec![ParsedReloc {
                offset: 0x14,
                kind: RelocKind::Call26,
                target: Some(TargetRef::Sym {
                    name: "memcpy".to_string(),
                    weak: false,
                }),
                addend: 0,
            }],
        );
        let abi_memcpy = infer_fn_abi(
            &memcpy_sret,
            &words_to_bytes(&memcpy_sret_words),
            &[],
            &empty_exp,
            Path::new("."),
            &empty_dw,
            None,
            None,
            &[],
            &IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert_eq!(abi_memcpy.entry_args, vec![8, 0, 1]);
        assert!(
            abi_memcpy.ret_regs.is_empty(),
            "sret function calling memcpy must infer void ret, got {:?}",
            abi_memcpy.ret_regs
        );

        // 2. `sret` function with post-index writeback on `x0` and scratch write to `x0`:
        //    +0x00: ldr x9, [x0], #8   (writes x0 dead before ret!)
        //    +0x04: str x9, [x8]
        //    +0x08: add x0, x0, #1     (extra scratch write to x0!)
        //    +0x0c: str x0, [x8, #8]
        //    +0x10: mov x0, #0         (scratch x0 write before ret)
        //    +0x14: ret
        let scratch_sret_words = [
            0xf840_8409u32, // ldr x9, [x0], #8
            0xf900_0109,    // str x9, [x8]
            0x9100_0400,    // add x0, x0, #1
            0xf900_0500,    // str x0, [x8, #8]
            0xd280_0000,    // mov x0, #0
            0xd65f_03c0,    // ret
        ];
        let scratch_sret = mk_atom("scratch_sret", &scratch_sret_words, vec![]);
        let abi_scratch = infer_fn_abi(
            &scratch_sret,
            &words_to_bytes(&scratch_sret_words),
            &[],
            &empty_exp,
            Path::new("."),
            &empty_dw,
            None,
            None,
            &[],
            &IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert_eq!(abi_scratch.entry_args, vec![8, 0]);
        assert!(
            abi_scratch.ret_regs.is_empty(),
            "sret function writing scratch x0 must infer void ret, got {:?}",
            abi_scratch.ret_regs
        );

        // 3. Tail-call-only `sret` wrapper (`b sret_leaf`) infers void ret and `x8` live-in.
        let sret_leaf_words = [0xf900_0100u32, 0xd65f_03c0]; // str x0, [x8]; ret
        let sret_leaf = mk_atom("sret_leaf", &sret_leaf_words, vec![]);
        let tail_words = [0x1400_0000u32]; // b sret_leaf
        let tail_wrap = mk_atom(
            "sret_tail_wrap",
            &tail_words,
            vec![ParsedReloc {
                offset: 0,
                kind: RelocKind::Jump26,
                target: Some(TargetRef::Sym {
                    name: "sret_leaf".to_string(),
                    weak: false,
                }),
                addend: 0,
            }],
        );
        let abi_tail = infer_fn_abi(
            &tail_wrap,
            &words_to_bytes(&tail_words),
            &[tail_wrap.clone(), sret_leaf],
            &empty_exp,
            Path::new("."),
            &empty_dw,
            None,
            None,
            &[],
            &IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert_eq!(abi_tail.entry_args, vec![8, 0]);
        assert!(abi_tail.ret_regs.is_empty());
        assert!(abi_tail.call_sigs[0].uses_sret);
        assert_eq!(abi_tail.call_sigs[0].ret_count, 0);

        // 4. Explicit `--ret x0` override still wins when explicitly requested.
        let abi_explicit = infer_fn_abi(
            &scratch_sret,
            &words_to_bytes(&scratch_sret_words),
            &[],
            &empty_exp,
            Path::new("."),
            &empty_dw,
            None,
            Some(vec![0]),
            &[],
            &IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert_eq!(abi_explicit.ret_regs, vec![0]);
        assert_eq!(abi_explicit.ret_source, InferSource::Cli);
    }

    #[test]
    fn explicit_call_sigs_preserve_sret_unless_overridden_with_nosret() {
        use crate::llvm_oracle::parse_ll;

        // Sibling `sret` callee: `str x0, [x8]; ret`
        let callee_words = [0xf900_0100u32, 0xd65f_03c0];
        let callee_atom = mk_atom("make_widget", &callee_words, vec![]);

        // Wrapper forwards `x8` directly from its own entry into `bl make_widget`:
        //   +0x00: stp x29, x30, [sp, #-16]!
        //   +0x04: mov x29, sp
        //   +0x08: bl make_widget
        //   +0x0c: ldp x29, x30, [sp], #16
        //   +0x10: ret
        let wrapper_words = [
            0xa9bf_7bfdu32,
            0x9100_03fd,
            0x9400_0000,
            0xa8c1_7bfd,
            0xd65f_03c0,
        ];
        let target = TargetRef::Sym {
            name: "make_widget".to_string(),
            weak: false,
        };
        let wrapper_atom = mk_atom(
            "wrap_widget",
            &wrapper_words,
            vec![ParsedReloc {
                offset: 0x08,
                kind: RelocKind::Call26,
                target: Some(target.clone()),
                addend: 0,
            }],
        );
        let all_atoms = vec![wrapper_atom.clone(), callee_atom];

        // 1. Explicit arity override WITHOUT `:sret` (`sret_override: None`) MUST preserve
        //    `uses_sret = true` from sibling atom AND keep `x8` in wrapper's `entry_args`!
        let override_omitted = vec![CallSig {
            sym_id: 0,
            target: target.clone(),
            arg_count: 3,
            ret_count: 0,
            varg_count: 0,
            vret_count: 0,
            uses_sret: false,
            sret_override: None,
        }];
        let abi_preserved = infer_fn_abi(
            &wrapper_atom,
            &words_to_bytes(&wrapper_words),
            &all_atoms,
            &BTreeMap::new(),
            Path::new("."),
            &DwarfIndex::default(),
            None,
            None,
            &override_omitted,
            &IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert_eq!(abi_preserved.call_sigs[0].arg_count, 3);
        assert_eq!(abi_preserved.call_sigs[0].ret_count, 0);
        assert!(
            abi_preserved.call_sigs[0].uses_sret,
            "omitting :sret in explicit call_sig must preserve sibling sret"
        );
        assert!(
            abi_preserved.entry_args.contains(&8),
            "wrapper entry_args must keep x8 when callee sret is preserved: {:?}",
            abi_preserved.entry_args
        );

        // 2. Explicit `:nosret` (`sret_override: Some(false)`) forces `uses_sret = false`.
        let override_nosret = vec![CallSig {
            sym_id: 0,
            target: target.clone(),
            arg_count: 3,
            ret_count: 0,
            varg_count: 0,
            vret_count: 0,
            uses_sret: false,
            sret_override: Some(false),
        }];
        let abi_nosret = infer_fn_abi(
            &wrapper_atom,
            &words_to_bytes(&wrapper_words),
            &all_atoms,
            &BTreeMap::new(),
            Path::new("."),
            &DwarfIndex::default(),
            None,
            None,
            &override_nosret,
            &IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert!(!abi_nosret.call_sigs[0].uses_sret);
        assert!(!abi_nosret.entry_args.contains(&8));

        // 3. Explicit `:sret` (`sret_override: Some(true)`) forces `uses_sret = true` on external non-sret target.
        let ext_target = TargetRef::Sym {
            name: "ext_unknown".to_string(),
            weak: false,
        };
        let ext_wrapper = mk_atom(
            "wrap_ext",
            &wrapper_words,
            vec![ParsedReloc {
                offset: 0x08,
                kind: RelocKind::Call26,
                target: Some(ext_target.clone()),
                addend: 0,
            }],
        );
        let override_sret = vec![CallSig {
            sym_id: 0,
            target: ext_target.clone(),
            arg_count: 2,
            ret_count: 0,
            varg_count: 0,
            vret_count: 0,
            uses_sret: true,
            sret_override: Some(true),
        }];
        let abi_forced_sret = infer_fn_abi(
            &ext_wrapper,
            &words_to_bytes(&wrapper_words),
            &[],
            &BTreeMap::new(),
            Path::new("."),
            &DwarfIndex::default(),
            None,
            None,
            &override_sret,
            &IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert!(abi_forced_sret.call_sigs[0].uses_sret);
        assert!(abi_forced_sret.entry_args.contains(&8));

        // 4. Oracle-known `sret` external callee + explicit arity override without `:sret` preserves `uses_sret = true`.
        let mut oracle = OracleIndex::default();
        oracle.merge_ll(parse_ll(
            "declare void @ext_unknown(ptr sret([24 x i8]), i64, i64)\n",
        ));
        let override_oracle_omitted = vec![CallSig {
            sym_id: 0,
            target: ext_target,
            arg_count: 3,
            ret_count: 0,
            varg_count: 0,
            vret_count: 0,
            uses_sret: false,
            sret_override: None,
        }];
        let abi_oracle = infer_fn_abi_with_oracle(
            &ext_wrapper,
            &words_to_bytes(&wrapper_words),
            &[],
            &BTreeMap::new(),
            &RodataStore::default(),
            Path::new("."),
            &DwarfIndex::default(),
            &oracle,
            None,
            None,
            &override_oracle_omitted,
            &IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert_eq!(abi_oracle.call_sigs[0].arg_count, 3);
        assert!(abi_oracle.call_sigs[0].uses_sret);
        assert!(abi_oracle.entry_args.contains(&8));
    }

    #[test]
    fn vtable_blr_in_entry_block_infers_receiver_x0_and_direct_fn_ptr_stays_zero_arg() {
        // Virtual-method dispatch in block 0: receiver `x0` is preserved and used as the
        // two-level vtable base (`ldr x8, [x0]; ldr x8, [x8, #16]; blr x8`), while `x1` is
        // untouched and used later after the call. `blr x8` must infer `1 arg` (`x0`), not `0` or `2`.
        let vtable_words = [
            0xa9be_7bfdu32, // 0x00: stp x29, x30, [sp, #-32]!
            0xa901_53f3,    // 0x04: stp x19, x20, [sp, #16]
            0xaa00_03f3,    // 0x08: mov x19, x0
            0xaa01_03f4,    // 0x0c: mov x20, x1
            0xf940_0008,    // 0x10: ldr x8, [x0]
            0xf940_0908,    // 0x14: ldr x8, [x8, #16]
            0xd63f_0100,    // 0x18: blr x8
            0x8b14_0000,    // 0x1c: add x0, x0, x20
            0xa941_53f3,    // 0x20: ldp x19, x20, [sp, #16]
            0xa8c2_7bfd,    // 0x24: ldp x29, x30, [sp], #32
            0xd65f_03c0,    // 0x28: ret
        ];
        let vtable_atom = mk_atom("vtable_dispatch", &vtable_words, vec![]);
        let vtable_bytes = words_to_bytes(&vtable_words);
        let abi_vt = infer_fn_abi(
            &vtable_atom,
            &vtable_bytes,
            &[vtable_atom.clone()],
            &BTreeMap::new(),
            Path::new("."),
            &DwarfIndex::default(),
            None,
            None,
            &[],
            &IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert_eq!(abi_vt.indirect_sigs.lookup_blr(0x18), Some((1, 1)));

        // Direct function-pointer call `blr x0` (0 args): `x0` is the target itself, not a vtable base.
        let direct_words = [
            0xa9bf_7bfdu32, // 0x00: stp x29, x30, [sp, #-16]!
            0xd63f_0000,    // 0x04: blr x0
            0xa8c1_7bfd,    // 0x08: ldp x29, x30, [sp], #16
            0xd65f_03c0,    // 0x0c: ret
        ];
        let direct_atom = mk_atom("direct_fn_ptr", &direct_words, vec![]);
        let direct_bytes = words_to_bytes(&direct_words);
        let abi_direct = infer_fn_abi(
            &direct_atom,
            &direct_bytes,
            &[direct_atom.clone()],
            &BTreeMap::new(),
            Path::new("."),
            &DwarfIndex::default(),
            None,
            None,
            &[],
            &IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert_eq!(abi_direct.indirect_sigs.lookup_blr(0x04), Some((0, 1)));
    }

    #[test]
    fn ret_infer_keeps_x0_from_bl_used_for_struct_init_before_ret() {
        // Allocator-and-init pattern:
        //   0x00: stp x29, x30, [sp, #-32]!
        //   0x04: str x19, [sp, #16]
        //   0x08: mov x19, x0
        //   0x0c: mov x0, #16
        //   0x10: mov x1, #8
        //   0x14: bl alloc_box        (2 args, 1 ret)
        //   0x18: cbz x0, +0x14       (-> 0x2c)
        //   0x1c: str x19, [x0]       (non-test use of x0!)
        //   0x20: ldr x19, [sp, #16]
        //   0x24: ldp x29, x30, [sp], #32
        //   0x28: ret                 (x0 from bl reaches ret unclobbered)
        //   0x2c: brk #1
        let words = [
            0xa9be_7bfdu32, // 0x00: stp x29, x30, [sp, #-32]!
            0xf900_0bf3,    // 0x04: str x19, [sp, #16]
            0xaa00_03f3,    // 0x08: mov x19, x0
            0xd280_0200,    // 0x0c: mov x0, #16
            0xd280_0101,    // 0x10: mov x1, #8
            0x9400_0000,    // 0x14: bl alloc_box
            0xb400_00a0,    // 0x18: cbz x0, +0x14
            0xf900_0013,    // 0x1c: str x19, [x0]
            0xf940_0bf3,    // 0x20: ldr x19, [sp, #16]
            0xa8c2_7bfd,    // 0x24: ldp x29, x30, [sp], #32
            0xd65f_03c0,    // 0x28: ret
            0xd420_0020,    // 0x2c: brk #1
        ];
        let alloc_target = TargetRef::Sym {
            name: "alloc_box".to_string(),
            weak: false,
        };
        let atom = mk_atom(
            "alloc_init",
            &words,
            vec![ParsedReloc {
                offset: 0x14,
                kind: RelocKind::Call26,
                target: Some(alloc_target.clone()),
                addend: 0,
            }],
        );
        let bytes = words_to_bytes(&words);
        let call_overrides = vec![CallSig {
            sym_id: 0,
            target: alloc_target,
            arg_count: 2,
            ret_count: 1,
            varg_count: 0,
            vret_count: 0,
            uses_sret: false,
            sret_override: None,
        }];
        let abi = infer_fn_abi(
            &atom,
            &bytes,
            &[atom.clone()],
            &BTreeMap::new(),
            Path::new("."),
            &DwarfIndex::default(),
            None,
            None,
            &call_overrides,
            &IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert_eq!(abi.ret_regs, vec![0]);

        // Negative case: void function that calls `bl lookup_elem` (1 arg, 1 ret), reads `[x0]`
        // (and even stores back to `[x0]`), and returns without clobbering `x0`. Because `x0` is
        // loaded from (not write-only initialized), it must remain void (`ret_regs == []`).
        let lookup_words = [
            0xa9be_7bfdu32, // 0x00: stp x29, x30, [sp, #-32]!
            0x9400_0000,    // 0x04: bl lookup_elem (1 arg, 1 ret)
            0xf940_0008,    // 0x08: ldr x8, [x0]
            0x9100_0508,    // 0x0c: add x8, x8, #1
            0xf900_0008,    // 0x10: str x8, [x0]
            0xa8c2_7bfd,    // 0x14: ldp x29, x30, [sp], #32
            0xd65f_03c0,    // 0x18: ret
        ];
        let lookup_target = TargetRef::Sym {
            name: "lookup_elem".to_string(),
            weak: false,
        };
        let lookup_atom = mk_atom(
            "void_lookup_rmw",
            &lookup_words,
            vec![ParsedReloc {
                offset: 0x04,
                kind: RelocKind::Call26,
                target: Some(lookup_target.clone()),
                addend: 0,
            }],
        );
        let lookup_bytes = words_to_bytes(&lookup_words);
        let lookup_overrides = vec![CallSig {
            sym_id: 0,
            target: lookup_target,
            arg_count: 1,
            ret_count: 1,
            varg_count: 0,
            vret_count: 0,
            uses_sret: false,
            sret_override: None,
        }];
        let lookup_abi = infer_fn_abi(
            &lookup_atom,
            &lookup_bytes,
            &[lookup_atom.clone()],
            &BTreeMap::new(),
            Path::new("."),
            &DwarfIndex::default(),
            None,
            None,
            &lookup_overrides,
            &IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert_eq!(lookup_abi.ret_regs, Vec::<u8>::new());
    }

    #[test]
    fn well_known_rust_alloc_sig_matches_v0_mangled_symbols() {
        assert_eq!(
            well_known_rust_alloc_sig("_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc"),
            Some((2, 1))
        );
        assert_eq!(
            well_known_rust_alloc_sig("_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc"),
            Some((3, 0))
        );
        assert_eq!(
            well_known_rust_alloc_sig("_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc"),
            Some((4, 1))
        );
        assert_eq!(
            well_known_rust_alloc_sig("_RNvCs1njKG4L9aB3_7___rustc19___rust_alloc_zeroed"),
            Some((2, 1))
        );
        assert_eq!(
            well_known_rust_alloc_sig("_RNvCs1njKG4L9aB3_6widget8not_alloc"),
            None
        );
    }

    #[test]
    fn call_sig_override_matches_weak_reloc_with_bare_symbol() {
        let words = [
            0xa9be_7bfdu32, // stp x29, x30, [sp, #-32]!
            0x9400_0000,    // bl weak_helper
            0xa8c2_7bfd,    // ldp x29, x30, [sp], #32
            0xd65f_03c0,    // ret
        ];
        let weak_target = TargetRef::Sym {
            name: "weak_helper".to_string(),
            weak: true,
        };
        let atom = mk_atom(
            "caller_weak",
            &words,
            vec![ParsedReloc {
                offset: 0x04,
                kind: RelocKind::Call26,
                target: Some(weak_target.clone()),
                addend: 0,
            }],
        );
        let bytes = words_to_bytes(&words);
        let bare_override = vec![CallSig {
            sym_id: 0,
            target: TargetRef::Sym {
                name: "weak_helper".to_string(),
                weak: false,
            },
            arg_count: 3,
            ret_count: 1,
            varg_count: 0,
            vret_count: 0,
            uses_sret: false,
            sret_override: None,
        }];
        let abi = infer_fn_abi(
            &atom,
            &bytes,
            &[atom.clone()],
            &BTreeMap::new(),
            Path::new("."),
            &DwarfIndex::default(),
            None,
            None,
            &bare_override,
            &IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert_eq!(abi.call_sigs.len(), 1);
        assert_eq!(abi.call_sigs[0].target, weak_target);
        assert_eq!(abi.call_sigs[0].arg_count, 3);
        assert_eq!(abi.call_sigs[0].ret_count, 1);
    }

    #[test]
    fn passthrough_ret_sibling_infers_matching_arg_and_ret_counts() {
        let callee_words = [0xd65f_03c0u32]; // ret
        let callee = mk_atom("make_pair", &callee_words, vec![]);

        let caller_words = [
            0xa9be_7bfdu32, // 0x00: stp x29, x30, [sp, #-32]!
            0xd280_0020,    // 0x04: mov x0, #1
            0xd280_0041,    // 0x08: mov x1, #2
            0x9400_0000,    // 0x0c: bl make_pair
            0x8b01_0000,    // 0x10: add x0, x0, x1
            0xa8c2_7bfd,    // 0x14: ldp x29, x30, [sp], #32
            0xd65f_03c0,    // 0x18: ret
        ];
        let caller = mk_atom(
            "use_pair",
            &caller_words,
            vec![ParsedReloc {
                offset: 0x0c,
                kind: RelocKind::Call26,
                target: Some(TargetRef::Atom {
                    id_expr: "MyLib.make_pairId".to_string(),
                    sec_off: 0,
                }),
                addend: 0,
            }],
        );
        let caller_bytes = words_to_bytes(&caller_words);
        let all_atoms = vec![callee, caller.clone()];
        let abi = infer_fn_abi(
            &caller,
            &caller_bytes,
            &all_atoms,
            &BTreeMap::new(),
            Path::new("."),
            &DwarfIndex::default(),
            None,
            None,
            &[],
            &IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert_eq!(abi.call_sigs.len(), 1);
        assert_eq!(abi.call_sigs[0].arg_count, 2);
        assert_eq!(abi.call_sigs[0].ret_count, 2);
    }

    #[test]
    fn mov_imm_x0_reused_in_store_and_caller_read_infers_ret_x0() {
        let callee_words = [
            0x5280_0020u32, // 0x00: mov w0, #1
            0x3900_2260,    // 0x04: strb w0, [x19, #8]
            0xd65f_03c0,    // 0x08: ret
        ];
        let callee = mk_atom("set_flag_and_return_ok", &callee_words, vec![]);
        let callee_bytes = words_to_bytes(&callee_words);

        let abi_solo = infer_fn_abi(
            &callee,
            &callee_bytes,
            &[callee.clone()],
            &BTreeMap::new(),
            Path::new("."),
            &DwarfIndex::default(),
            None,
            None,
            &[],
            &IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert_eq!(abi_solo.ret_regs, vec![0]);

        // Also check same-file caller reading `w0` after calling a sibling whose `x0` is
        // live-in-pass-through / ambiguous.
        let caller_words = [
            0xa9be_7bfdu32, // 0x00: stp x29, x30, [sp, #-32]!
            0x9400_0000,    // 0x04: bl set_flag_and_return_ok
            0x3400_0040,    // 0x08: cbz w0, +0x8
            0xd280_0020,    // 0x0c: mov x0, #1
            0xa8c2_7bfd,    // 0x10: ldp x29, x30, [sp], #32
            0xd65f_03c0,    // 0x14: ret
        ];
        let caller = mk_atom(
            "caller_reads_flag",
            &caller_words,
            vec![ParsedReloc {
                offset: 0x04,
                kind: RelocKind::Call26,
                target: Some(TargetRef::Atom {
                    id_expr: "MyLib.set_flag_and_return_okId".to_string(),
                    sec_off: 0,
                }),
                addend: 0,
            }],
        );
        let abi_with_caller = infer_fn_abi(
            &callee,
            &callee_bytes,
            &[callee.clone(), caller],
            &BTreeMap::new(),
            Path::new("."),
            &DwarfIndex::default(),
            None,
            None,
            &[],
            &IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert_eq!(abi_with_caller.ret_regs, vec![0]);
    }

    #[test]
    fn got_pair_in_x8_with_cbz_before_call_does_not_trigger_sret() {
        let words = [
            0xa9be_7bfdu32, // 0x00: stp x29, x30, [sp, #-32]!
            0x9000_0008,    // 0x04: adrp x8, #0 [AdrGotPage weak_alloc]
            0xf940_0108,    // 0x08: ldr x8, [x8] [Ld64GotLo12Nc weak_alloc]
            0xb400_00a8,    // 0x0c: cbz x8, +0x14 (0x20)
            0xd280_0020,    // 0x10: mov x0, #1
            0x9400_0000,    // 0x14: bl weak_alloc
            0xb400_0040,    // 0x18: cbz x0, +0x8 (0x20)
            0x1400_0002,    // 0x1c: b +0x8 (0x24)
            0xd280_0000,    // 0x20: mov x0, #0
            0xa8c2_7bfd,    // 0x24: ldp x29, x30, [sp], #32
            0xd65f_03c0,    // 0x28: ret
        ];
        let weak_alloc = TargetRef::Sym {
            name: "weak_alloc".to_string(),
            weak: true,
        };
        let atom = mk_atom(
            "alloc_via_weak_hook",
            &words,
            vec![
                ParsedReloc {
                    offset: 0x04,
                    kind: RelocKind::AdrGotPage,
                    target: Some(weak_alloc.clone()),
                    addend: 0,
                },
                ParsedReloc {
                    offset: 0x08,
                    kind: RelocKind::Ld64GotLo12Nc,
                    target: Some(weak_alloc.clone()),
                    addend: 0,
                },
                ParsedReloc {
                    offset: 0x14,
                    kind: RelocKind::Call26,
                    target: Some(weak_alloc.clone()),
                    addend: 0,
                },
            ],
        );
        let bytes = words_to_bytes(&words);
        let abi = infer_fn_abi(
            &atom,
            &bytes,
            &[atom.clone()],
            &BTreeMap::new(),
            Path::new("."),
            &DwarfIndex::default(),
            None,
            None,
            &[],
            &IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert_eq!(abi.call_sigs.len(), 1);
        assert_eq!(abi.call_sigs[0].target, weak_alloc);
        assert!(!abi.call_sigs[0].uses_sret);
        assert_eq!(abi.call_sigs[0].arg_count, 1);
        assert_eq!(abi.call_sigs[0].ret_count, 1);
    }

    #[test]
    fn sret_suppressed_on_w8_write_post_call_w0_read_and_callee_without_x8() {
        // Callee `alpha` takes x0 and returns w0 without reading x8 upward-exposed.
        let callee_words = [
            0x9100_0400u32, // 0x00: add x0, x0, #1
            0xd65f_03c0,    // 0x04: ret
        ];
        let callee = mk_atom("alpha", &callee_words, vec![]);
        let callee_target = TargetRef::Atom {
            id_expr: "alphaAtomId".to_string(),
            sec_off: 0,
        };

        // Caller writes 32-bit `w8` (must not count as `sret` pointer prep), calls `alpha`,
        // and immediately tests `cbz w0` (post-call x0/w0 read also forbids `sret`).
        let caller_words = [
            0xa9bf_7bfdu32, // 0x00: stp x29, x30, [sp, #-16]!
            0x5280_0028,    // 0x04: mov w8, #1
            0x9400_0000,    // 0x08: bl alpha
            0x3400_0040,    // 0x0c: cbz w0, +8 -> 0x14
            0x5280_0020,    // 0x10: mov w0, #1
            0xa8c1_7bfd,    // 0x14: ldp x29, x30, [sp], #16
            0xd65f_03c0,    // 0x18: ret
        ];
        let caller = mk_atom(
            "caller_reads_w0",
            &caller_words,
            vec![ParsedReloc {
                offset: 0x08,
                kind: RelocKind::Call26,
                target: Some(callee_target.clone()),
                addend: 0,
            }],
        );
        let caller_bytes = words_to_bytes(&caller_words);
        let abi = infer_fn_abi(
            &caller,
            &caller_bytes,
            &[caller.clone(), callee.clone()],
            &BTreeMap::new(),
            Path::new("."),
            &DwarfIndex::default(),
            None,
            None,
            &[],
            &IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert_eq!(abi.call_sigs.len(), 1);
        assert!(!abi.call_sigs[0].uses_sret);
        assert_eq!(abi.call_sigs[0].ret_count, 1);

        // Even when a caller prepares 64-bit `x8` and discards the return value, a same-file
        // callee that does not read `x8` upward-exposed must never be inferred as `sret`.
        let void_callee_words = [0xd65f_03c0u32]; // ret
        let void_callee = mk_atom("beta", &void_callee_words, vec![]);
        let void_target = TargetRef::Atom {
            id_expr: "betaAtomId".to_string(),
            sec_off: 0,
        };
        let caller2_words = [
            0xa9bf_7bfdu32, // 0x00: stp x29, x30, [sp, #-16]!
            0x9100_23e8,    // 0x04: add x8, sp, #8
            0x9400_0000,    // 0x08: bl beta
            0xa8c1_7bfd,    // 0x0c: ldp x29, x30, [sp], #16
            0xd65f_03c0,    // 0x10: ret
        ];
        let caller2 = mk_atom(
            "caller_prep_x8",
            &caller2_words,
            vec![ParsedReloc {
                offset: 0x08,
                kind: RelocKind::Call26,
                target: Some(void_target),
                addend: 0,
            }],
        );
        let caller2_bytes = words_to_bytes(&caller2_words);
        let abi2 = infer_fn_abi(
            &caller2,
            &caller2_bytes,
            &[caller2.clone(), void_callee],
            &BTreeMap::new(),
            Path::new("."),
            &DwarfIndex::default(),
            None,
            None,
            &[],
            &IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert_eq!(abi2.call_sigs.len(), 1);
        assert!(!abi2.call_sigs[0].uses_sret);
    }

    #[test]
    fn passthrough_cbnz_w0_to_ret_infers_x0_return() {
        let helper_words = [
            0x1100_0400u32, // 0x00: add w0, w0, #1
            0xd65f_03c0,    // 0x04: ret
        ];
        let helper = mk_atom("step_helper", &helper_words, vec![]);
        let helper_target = TargetRef::Atom {
            id_expr: "step_helperAtomId".to_string(),
            sec_off: 0,
        };
        let wrapper_words = [
            0xa9bf_7bfdu32, // 0x00: stp x29, x30, [sp, #-16]!
            0x9400_0000,    // 0x04: bl step_helper
            0x3500_0040,    // 0x08: cbnz w0, +8 -> 0x10
            0xd503_201f,    // 0x0c: nop
            0xa8c1_7bfd,    // 0x10: ldp x29, x30, [sp], #16
            0xd65f_03c0,    // 0x14: ret
        ];
        let wrapper = mk_atom(
            "passthrough_wrapper",
            &wrapper_words,
            vec![ParsedReloc {
                offset: 0x04,
                kind: RelocKind::Call26,
                target: Some(helper_target),
                addend: 0,
            }],
        );
        let wrapper_bytes = words_to_bytes(&wrapper_words);
        let abi = infer_fn_abi(
            &wrapper,
            &wrapper_bytes,
            &[wrapper.clone(), helper],
            &BTreeMap::new(),
            Path::new("."),
            &DwarfIndex::default(),
            None,
            None,
            &[],
            &IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert_eq!(abi.ret_regs, vec![0]);
    }

    #[test]
    fn explicit_call_sig_overrides_noreturn_heuristic_without_disabling_panic_pruning() {
        let abort_name = "_ZN4redb16WriteTransaction5abort17h0123456789abcdefE";
        let abort_weak = TargetRef::Sym {
            name: abort_name.to_string(),
            weak: true,
        };
        let abort_cli = TargetRef::Sym {
            name: abort_name.to_string(),
            weak: false,
        };
        let panic_sym = TargetRef::Sym {
            name: "rust_begin_unwind".to_string(),
            weak: false,
        };
        let words = [
            0xa9bf_7bfdu32, // 0x00: stp x29, x30, [sp, #-16]!
            0xb400_0080,    // 0x04: cbz x0, +0x10 -> 0x14 (real panic)
            0x9400_0000,    // 0x08: bl WriteTransaction::abort (weak reloc)
            0xa8c1_7bfd,    // 0x0c: ldp x29, x30, [sp], #16
            0xd65f_03c0,    // 0x10: ret
            0x9400_0000,    // 0x14: bl rust_begin_unwind
        ];
        let caller = mk_atom(
            "caller_abort",
            &words,
            vec![
                ParsedReloc {
                    offset: 0x08,
                    kind: RelocKind::Call26,
                    target: Some(abort_weak.clone()),
                    addend: 0,
                },
                ParsedReloc {
                    offset: 0x14,
                    kind: RelocKind::Call26,
                    target: Some(panic_sym.clone()),
                    addend: 0,
                },
            ],
        );
        let bytes = words_to_bytes(&words);

        // 1. Without explicit --call-sig, placeholder probe_call_sigs must NOT prevent pruning.
        let abi_default = infer_fn_abi(
            &caller,
            &bytes,
            std::slice::from_ref(&caller),
            &BTreeMap::new(),
            Path::new("."),
            &DwarfIndex::default(),
            None,
            None,
            &[],
            &IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert!(abi_default.override_returning.is_empty());
        assert!(!abi_default.call_sigs.iter().any(|c| c.target == abort_weak));
        assert!(!abi_default.call_sigs.iter().any(|c| c.target == panic_sym));

        // 2. Bare-symbol explicit --call-sig (weak=false) normalizes to weak=true, records
        //    override_returning, retains WriteTransaction::abort, and still prunes panic.
        let explicit = vec![CallSig {
            sym_id: 0,
            target: abort_cli,
            arg_count: 1,
            ret_count: 1,
            varg_count: 0,
            vret_count: 0,
            uses_sret: false,
            sret_override: None,
        }];
        let abi_over = infer_fn_abi(
            &caller,
            &bytes,
            std::slice::from_ref(&caller),
            &BTreeMap::new(),
            Path::new("."),
            &DwarfIndex::default(),
            None,
            None,
            &explicit,
            &IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert!(abi_over.override_returning.contains(&abort_weak));
        assert!(abi_over.call_sigs.iter().any(|c| c.target == abort_weak));
        assert!(!abi_over.call_sigs.iter().any(|c| c.target == panic_sym));
        let cfg_over = fn_lift::build_fn_mach_cfg_with_overrides(
            &bytes,
            &caller.relocs,
            &abi_over.call_sigs,
            &abi_over.indirect_sigs,
            64,
            &abi_over.extra_noreturn,
            &abi_over.override_returning,
            &RodataStore::default(),
            None,
            0,
            &BTreeSet::new(),
        )
        .unwrap();
        assert!(!cfg_over.blocks.iter().find(|b| b.start_off == 0x08).unwrap().is_unreachable);
        assert!(cfg_over.blocks.iter().find(|b| b.start_off == 0x14).unwrap().is_unreachable);

        // 3. Explicit user --noreturn still wins over explicit --call-sig.
        let mut visiting = BTreeSet::from([(caller.ident.clone(), 0usize)]);
        let mut memo = BTreeMap::new();
        let abi_noret = infer_fn_abi_inner(
            &caller,
            &bytes,
            std::slice::from_ref(&caller),
            &BTreeMap::new(),
            &RodataStore::default(),
            Path::new("."),
            &DwarfIndex::default(),
            &OracleIndex::default(),
            None,
            None,
            None,
            None,
            &explicit,
            &IndirectSigs::default(),
            64,
            &[abort_name.to_string()],
            0,
            &BTreeSet::new(),
            &mut visiting,
            &mut memo,
        )
        .unwrap();
        assert!(abi_noret.extra_noreturn.contains(&abort_weak));
        let cfg_noret = fn_lift::build_fn_mach_cfg_with_overrides(
            &bytes,
            &caller.relocs,
            &abi_noret.call_sigs,
            &abi_noret.indirect_sigs,
            64,
            &abi_noret.extra_noreturn,
            &abi_noret.override_returning,
            &RodataStore::default(),
            None,
            0,
            &BTreeSet::new(),
        )
        .unwrap();
        assert!(cfg_noret.blocks.iter().find(|b| b.start_off == 0x08).unwrap().is_unreachable);
    }

    #[test]
    fn blr_sret_inference_detects_x8_buffer_and_rejects_blr_x8_and_x0_return() {
        // 1. `add x8, sp, #8; mov x9, x2; blr x9; ldr x0, [sp, #8]; ret`
        //    must infer `blr` at +0x10 as `2 args, 0 rets, is_sret = true`.
        let sret_words = [
            0xd100_c3ffu32, // 0x00: sub sp, sp, #48
            0xa902_7bfd,    // 0x04: stp x29, x30, [sp, #32]
            0x9100_23e8,    // 0x08: add x8, sp, #8
            0xaa02_03e9,    // 0x0c: mov x9, x2
            0xd63f_0120,    // 0x10: blr x9
            0xf940_07e0,    // 0x14: ldr x0, [sp, #8]
            0xa942_7bfd,    // 0x18: ldp x29, x30, [sp, #32]
            0x9100_c3ff,    // 0x1c: add sp, sp, #48
            0xd65f_03c0,    // 0x20: ret
        ];
        let sret_atom = mk_atom("blr_sret_caller", &sret_words, vec![]);
        let sret_bytes = words_to_bytes(&sret_words);
        let abi = infer_fn_abi(
            &sret_atom,
            &sret_bytes,
            std::slice::from_ref(&sret_atom),
            &BTreeMap::new(),
            Path::new("."),
            &DwarfIndex::default(),
            None,
            None,
            &[],
            &IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert_eq!(abi.indirect_sigs.lookup_blr(0x10), Some((0, 0)));
        assert_eq!(abi.indirect_sigs.lookup_blr_sret(0x10), Some(true));

        // 1b. With explicit `--indirect-sig 0x10:2:0` (omitting `:sret`/`:nosret`),
        //     static `sret` detection is preserved; `:nosret` suppresses it.
        let mut exp_omitted = IndirectSigs::default();
        exp_omitted.blr_by_off.insert(0x10, (2, 0));
        let abi_omitted = infer_fn_abi(
            &sret_atom,
            &sret_bytes,
            std::slice::from_ref(&sret_atom),
            &BTreeMap::new(),
            Path::new("."),
            &DwarfIndex::default(),
            None,
            None,
            &[],
            &exp_omitted,
            64,
        )
        .unwrap();
        assert_eq!(abi_omitted.indirect_sigs.lookup_blr(0x10), Some((2, 0)));
        assert_eq!(abi_omitted.indirect_sigs.lookup_blr_sret(0x10), Some(true));

        let mut exp_nosret = IndirectSigs::default();
        exp_nosret.blr_by_off.insert(0x10, (2, 0));
        exp_nosret.blr_sret_by_off.insert(0x10, false);
        let abi_nosret = infer_fn_abi(
            &sret_atom,
            &sret_bytes,
            std::slice::from_ref(&sret_atom),
            &BTreeMap::new(),
            Path::new("."),
            &DwarfIndex::default(),
            None,
            None,
            &[],
            &exp_nosret,
            64,
        )
        .unwrap();
        assert_eq!(abi_nosret.indirect_sigs.lookup_blr_sret(0x10), Some(false));

        // 2. `blr x8` (target itself in `x8`, even when void) must NEVER infer `is_sret = true`.
        let blr_x8_words = [
            0xa9bf_7bfdu32, // 0x00: stp x29, x30, [sp, #-16]!
            0xf940_0008,    // 0x04: ldr x8, [x0]
            0xd63f_0100,    // 0x08: blr x8
            0xa8c1_7bfd,    // 0x0c: ldp x29, x30, [sp], #16
            0xd65f_03c0,    // 0x10: ret
        ];
        let blr_x8_atom = mk_atom("blr_x8_target", &blr_x8_words, vec![]);
        let blr_x8_bytes = words_to_bytes(&blr_x8_words);
        let abi_x8 = infer_fn_abi(
            &blr_x8_atom,
            &blr_x8_bytes,
            std::slice::from_ref(&blr_x8_atom),
            &BTreeMap::new(),
            Path::new("."),
            &DwarfIndex::default(),
            None,
            None,
            &[],
            &IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert_ne!(abi_x8.indirect_sigs.lookup_blr_sret(0x08), Some(true));

        // 3. Reading `x0` after `blr x9` (`add x0, x0, #1`) suppresses `is_sret` even if `x8` was written.
        let ret_x0_words = [
            0xd100_c3ffu32, // 0x00: sub sp, sp, #48
            0xa902_7bfd,    // 0x04: stp x29, x30, [sp, #32]
            0x9100_23e8,    // 0x08: add x8, sp, #8
            0xaa02_03e9,    // 0x0c: mov x9, x2
            0xd63f_0120,    // 0x10: blr x9
            0x9100_0400,    // 0x14: add x0, x0, #1
            0xa942_7bfd,    // 0x18: ldp x29, x30, [sp, #32]
            0x9100_c3ff,    // 0x1c: add sp, sp, #48
            0xd65f_03c0,    // 0x20: ret
        ];
        let ret_x0_atom = mk_atom("blr_ret_x0", &ret_x0_words, vec![]);
        let ret_x0_bytes = words_to_bytes(&ret_x0_words);
        let abi_ret_x0 = infer_fn_abi(
            &ret_x0_atom,
            &ret_x0_bytes,
            std::slice::from_ref(&ret_x0_atom),
            &BTreeMap::new(),
            Path::new("."),
            &DwarfIndex::default(),
            None,
            None,
            &[],
            &IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert_eq!(abi_ret_x0.indirect_sigs.lookup_blr(0x10), Some((0, 1)));
        assert_ne!(abi_ret_x0.indirect_sigs.lookup_blr_sret(0x10), Some(true));
    }

    #[test]
    fn simd_caller_pure_gpr_sibling_and_static_callees_do_not_hallucinate_vargs() {
        // 1. Same-file pure-GPR sibling `scalar_fallback(x0, x1) = x0 + x1`.
        let fallback_words = [
            0x8b01_0000u32, // add x0, x0, x1
            0xd65f_03c0,    // ret
        ];
        let fallback_atom = mk_atom("scalar_fallback", &fallback_words, vec![]);

        // SIMD caller `simd_scan(x0, x1)`:
        // - Short path (`cbz x1, 0x28`): loads v0..v2 and consumes them via fmov, never writes v3..v7.
        // - Long path: loads scratch v0..v7 (leaving v3..v7 dead-written) and branches to tail call.
        // - Tail block (`0x40`): `b target`.
        let scan_words = [
            0xb400_0141u32, // 0x00: cbz x1, +10 insns -> 0x28
            0x3dc0_0000,    // 0x04: ldr q0, [x0]
            0x3dc0_0001,    // 0x08: ldr q1, [x0]
            0x3dc0_0002,    // 0x0c: ldr q2, [x0]
            0x3dc0_0003,    // 0x10: ldr q3, [x0]
            0x3dc0_0004,    // 0x14: ldr q4, [x0]
            0x3dc0_0005,    // 0x18: ldr q5, [x0]
            0x3dc0_0006,    // 0x1c: ldr q6, [x0]
            0x3dc0_0007,    // 0x20: ldr q7, [x0]
            0x1400_0007,    // 0x24: b +7 insns -> 0x40
            0x3dc0_0000,    // 0x28: ldr q0, [x0]
            0x3dc0_0001,    // 0x2c: ldr q1, [x0]
            0x3dc0_0002,    // 0x30: ldr q2, [x0]
            0x9e66_0002,    // 0x34: fmov x2, d0
            0x9e66_0023,    // 0x38: fmov x3, d1
            0x9e66_0044,    // 0x3c: fmov x4, d2
            0x1400_0000,    // 0x40: b target
        ];
        let scan_bytes = words_to_bytes(&scan_words);
        let scan_sib_atom = mk_atom(
            "simd_scan",
            &scan_words,
            vec![crate::atoms::ParsedReloc {
                offset: 0x40,
                kind: RelocKind::Jump26,
                target: Some(TargetRef::Atom {
                    id_expr: "scalar_fallbackAtomId".to_string(),
                    sec_off: 0,
                }),
                addend: 0,
            }],
        );
        let all_atoms = vec![scan_sib_atom.clone(), fallback_atom.clone()];
        let abi_sib = infer_fn_abi(
            &scan_sib_atom,
            &scan_bytes,
            &all_atoms,
            &BTreeMap::new(),
            Path::new("."),
            &DwarfIndex::default(),
            None,
            None,
            &[],
            &IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert_eq!(abi_sib.entry_args, vec![0, 1]);
        assert!(
            abi_sib.entry_vargs.is_empty(),
            "SIMD caller tail-calling pure-GPR sibling must not hallucinate entry_vargs: {:?}",
            abi_sib.entry_vargs
        );
        assert_eq!(abi_sib.call_sigs.len(), 1);
        assert_eq!(abi_sib.call_sigs[0].arg_count, 2);
        assert_eq!(abi_sib.call_sigs[0].varg_count, 0);
        assert_eq!(abi_sib.call_sigs[0].vret_count, 0);

        // 2. Same SIMD caller tail-calling an EXTERNAL (`Static`) pure-GPR helper:
        //    even without sibling visibility, `v3..v7` are not written on the short path, so
        //    `VPrep` must not infer `varg_count > 3` or hallucinate any `entry_vargs`.
        let scan_ext_atom = mk_atom(
            "simd_scan_ext",
            &scan_words,
            vec![crate::atoms::ParsedReloc {
                offset: 0x40,
                kind: RelocKind::Jump26,
                target: Some(TargetRef::Sym {
                    name: "ext_scalar_fallback".to_string(),
                    weak: false,
                }),
                addend: 0,
            }],
        );
        let abi_ext = infer_fn_abi(
            &scan_ext_atom,
            &scan_bytes,
            std::slice::from_ref(&scan_ext_atom),
            &BTreeMap::new(),
            Path::new("."),
            &DwarfIndex::default(),
            None,
            None,
            &[],
            &IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert!(
            abi_ext.entry_vargs.is_empty(),
            "Static tail-callee must never hallucinate entry_vargs: {:?}",
            abi_ext.entry_vargs
        );
        assert_eq!(abi_ext.call_sigs.len(), 1);
        assert_eq!(abi_ext.call_sigs[0].varg_count, 3);

        // 3. SIMD caller calling a builtin libc function (`memcpy`) after writing `v0..v7`
        //    must keep `memcpy` at `varg_count == 0, vret_count == 0`.
        let memcpy_caller_words = [
            0xa9bf_7bfdu32, // 0x00: stp x29, x30, [sp, #-16]!
            0x3dc0_0000,    // 0x04: ldr q0, [x0]
            0x3dc0_0001,    // 0x08: ldr q1, [x0]
            0x9400_0000,    // 0x0c: bl memcpy
            0xa8c1_7bfd,    // 0x10: ldp x29, x30, [sp], #16
            0xd65f_03c0,    // 0x14: ret
        ];
        let memcpy_caller_bytes = words_to_bytes(&memcpy_caller_words);
        let memcpy_caller_atom = mk_atom(
            "simd_calls_memcpy",
            &memcpy_caller_words,
            vec![crate::atoms::ParsedReloc {
                offset: 0x0c,
                kind: RelocKind::Call26,
                target: Some(TargetRef::Sym {
                    name: "memcpy".to_string(),
                    weak: false,
                }),
                addend: 0,
            }],
        );
        let abi_memcpy = infer_fn_abi(
            &memcpy_caller_atom,
            &memcpy_caller_bytes,
            std::slice::from_ref(&memcpy_caller_atom),
            &BTreeMap::new(),
            Path::new("."),
            &DwarfIndex::default(),
            None,
            None,
            &[],
            &IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert!(abi_memcpy.entry_vargs.is_empty());
        assert_eq!(abi_memcpy.call_sigs.len(), 1);
        assert_eq!(abi_memcpy.call_sigs[0].arg_count, 3);
        assert_eq!(abi_memcpy.call_sigs[0].ret_count, 1);
        assert_eq!(abi_memcpy.call_sigs[0].varg_count, 0);
        assert_eq!(abi_memcpy.call_sigs[0].vret_count, 0);
    }

    #[test]
    fn genuine_simd_arg_callees_are_preserved_for_sibling_and_static_targets() {
        // 1. Same-file sibling taking `(v0, v1)` and returning `v0`:
        //    `orr v0.16b, v0.16b, v1.16b; ret`
        let simd_helper_words = [
            0x4ea1_1c00u32, // orr v0.16b, v0.16b, v1.16b
            0xd65f_03c0,    // ret
        ];
        let simd_helper_atom = mk_atom("simd_combine", &simd_helper_words, vec![]);

        // Pure tail-call wrapper `b simd_combine` must inherit `varg_count == 2`, `entry_vargs == [0, 1]`,
        // and `ret_vregs == [0]` from the sibling atom.
        let wrapper_words = [0x1400_0000u32];
        let wrapper_bytes = words_to_bytes(&wrapper_words);
        let wrapper_atom = mk_atom(
            "simd_combine_wrapper",
            &wrapper_words,
            vec![crate::atoms::ParsedReloc {
                offset: 0x00,
                kind: RelocKind::Jump26,
                target: Some(TargetRef::Atom {
                    id_expr: "simd_combineAtomId".to_string(),
                    sec_off: 0,
                }),
                addend: 0,
            }],
        );
        let all_atoms = vec![wrapper_atom.clone(), simd_helper_atom.clone()];
        let abi_wrap = infer_fn_abi(
            &wrapper_atom,
            &wrapper_bytes,
            &all_atoms,
            &BTreeMap::new(),
            Path::new("."),
            &DwarfIndex::default(),
            None,
            None,
            &[],
            &IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert_eq!(abi_wrap.entry_vargs, vec![0, 1]);
        assert_eq!(abi_wrap.ret_vregs, vec![0]);
        assert_eq!(abi_wrap.call_sigs.len(), 1);
        assert_eq!(abi_wrap.call_sigs[0].varg_count, 2);
        assert_eq!(abi_wrap.call_sigs[0].vret_count, 1);

        // 2. External (`Static`) genuine SIMD-arg callee where caller prepares `q0, q1`
        //    on all paths before `bl ext_vec_op` and reads `d0` afterwards.
        let ext_simd_caller_words = [
            0xa9bf_7bfdu32, // 0x00: stp x29, x30, [sp, #-16]!
            0x3dc0_0000,    // 0x04: ldr q0, [x0]
            0x3dc0_0001,    // 0x08: ldr q1, [x0]
            0x9400_0000,    // 0x0c: bl ext_vec_op
            0x9e66_0000,    // 0x10: fmov x0, d0
            0xa8c1_7bfd,    // 0x14: ldp x29, x30, [sp], #16
            0xd65f_03c0,    // 0x18: ret
        ];
        let ext_simd_caller_bytes = words_to_bytes(&ext_simd_caller_words);
        let ext_simd_caller_atom = mk_atom(
            "call_ext_vec_op",
            &ext_simd_caller_words,
            vec![crate::atoms::ParsedReloc {
                offset: 0x0c,
                kind: RelocKind::Call26,
                target: Some(TargetRef::Sym {
                    name: "ext_vec_op".to_string(),
                    weak: false,
                }),
                addend: 0,
            }],
        );
        let abi_ext_simd = infer_fn_abi(
            &ext_simd_caller_atom,
            &ext_simd_caller_bytes,
            std::slice::from_ref(&ext_simd_caller_atom),
            &BTreeMap::new(),
            Path::new("."),
            &DwarfIndex::default(),
            None,
            None,
            &[],
            &IndirectSigs::default(),
            64,
        )
        .unwrap();
        assert_eq!(abi_ext_simd.entry_args, vec![0]);
        assert!(abi_ext_simd.entry_vargs.is_empty());
        assert_eq!(abi_ext_simd.ret_regs, vec![0]);
        assert!(abi_ext_simd.ret_vregs.is_empty());
        assert_eq!(abi_ext_simd.call_sigs.len(), 1);
        assert_eq!(abi_ext_simd.call_sigs[0].varg_count, 2);
        assert_eq!(abi_ext_simd.call_sigs[0].vret_count, 1);
    }
}
