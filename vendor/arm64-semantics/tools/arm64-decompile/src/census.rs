// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Deterministic Rust census over `*Atoms.lean` suites for Verified Decompilation Wave 4
//! Gates `G0`, `G2`, `G4`, and `G6`.
//!
//! Runs natively in-process against `atoms`, `decode`, `fn_lift`, and `pure_emit` with zero
//! subprocess spawning.

use crate::atoms::{
    ParsedCodeAtom, RelocKind, RodataStore, TargetRef, parse_atoms_str, parse_data_atoms_str,
    parse_export_offsets, parse_export_sym_map,
};
use crate::decode::{
    AddrMode, DataProc1Op, Instr, LogicalOp, MemWidth, Reg, RegWidth, ShiftType,
    decode_leaf_word,
};
use crate::dwarf;
use crate::dwarf_hints::{self, DwarfHints};
use crate::fn_lift::{self, CallSig, FnMachCfg, FnMachInst, IndirectSigs, RelocExpect};
use crate::high_emit::{self, HighEmitOptions};
use crate::lift::{IrFn, Op, PureOp, Term};
use crate::monadic_emit;
use crate::pure_emit;
use anyhow::{Context, Result};
use rust_obj2lean::untrusted_dwarf::DwarfObject;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

/// Default 9 production `*Atoms.lean` suites for `--census-default`.
pub const DEFAULT_CENSUS_SUITES: &[(&str, &str)] = &[
    ("rfc3339", "CaseStudies/FormalRfcsRfc3339/Generated/CTimestampAtoms.lean"),
    ("zlib", "CaseStudies/Zlib/Generated/ZlibAtoms.lean"),
    ("ryu", "CaseStudies/Ryu/Generated/RyuAtoms.lean"),
    ("hashbrown", "CaseStudies/Hashbrown/Generated/HashbrownAtoms.lean"),
    ("jemalloc", "CaseStudies/Jemalloc/Generated/JemallocAtoms.lean"),
    (
        "curve25519-base",
        "CaseStudies/Curve25519NeonEquiv/Generated/Curve25519BaselineAtoms.lean",
    ),
    (
        "curve25519-opt",
        "CaseStudies/Curve25519NeonEquiv/Generated/Curve25519OptimizedAtoms.lean",
    ),
    (
        "curve25519-sopt",
        "CaseStudies/Curve25519NeonEquiv/Generated/Curve25519SerialOptAtoms.lean",
    ),
    ("musl", "VerifiedLibraries/Musl/Generated/MuslAtoms.lean"),
];

pub fn default_census_paths() -> Vec<PathBuf> {
    DEFAULT_CENSUS_SUITES
        .iter()
        .map(|(_, p)| PathBuf::from(p))
        .collect()
}

fn suite_label_for_path(path: &Path) -> String {
    let norm = path.to_string_lossy().replace('\\', "/");
    for &(label, default_path) in DEFAULT_CENSUS_SUITES {
        if norm == default_path || norm.ends_with(&format!("/{}", default_path)) {
            return label.to_string();
        }
    }
    path.file_stem()
        .and_then(|s| s.to_str())
        .map(|s| s.strip_suffix("Atoms").unwrap_or(s).to_string())
        .unwrap_or_else(|| norm)
}

/// Sub-category for accepted `--emit-pure` atoms.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum AcceptedKind {
    AcyclicPure,
    AcyclicRo,
    AcyclicRw,
    CyclicPure,
    CyclicRo,
    CyclicRw,
}

impl AcceptedKind {
    pub const ALL: [AcceptedKind; 6] = [
        AcceptedKind::AcyclicPure,
        AcceptedKind::AcyclicRo,
        AcceptedKind::AcyclicRw,
        AcceptedKind::CyclicPure,
        AcceptedKind::CyclicRo,
        AcceptedKind::CyclicRw,
    ];

    pub fn label(self) -> &'static str {
        match self {
            AcceptedKind::AcyclicPure => "Acyclic Pure",
            AcceptedKind::AcyclicRo => "Acyclic RO",
            AcceptedKind::AcyclicRw => "Acyclic RW",
            AcceptedKind::CyclicPure => "Cyclic Pure",
            AcceptedKind::CyclicRo => "Cyclic RO",
            AcceptedKind::CyclicRw => "Cyclic RW",
        }
    }

    pub fn is_pure_zero_mem(self) -> bool {
        matches!(self, AcceptedKind::AcyclicPure | AcceptedKind::CyclicPure)
    }
}

/// Mutually exclusive Section A buckets (Gates G0 & G2).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum SectionABucket {
    Accepted(AcceptedKind),
    OnlyCallOrJump26,
    OnlyPairsSimdUndef,
    Call26PlusPairsSimdUndef,
    OnlyAllocaAddr,
    Call26PlusAllocaAddr,
    IndirectCalls,
    OtherPureReject,
    FailedFnLift,
}

/// Coarse top-level row index for Section A summary table.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum SectionARow {
    Accepted,
    OnlyCallOrJump26,
    OnlyPairsSimdUndef,
    Call26PlusPairsSimdUndef,
    OnlyAllocaAddr,
    Call26PlusAllocaAddr,
    IndirectCalls,
    OtherPureReject,
    FailedFnLift,
}

impl SectionARow {
    const ALL: [SectionARow; 9] = [
        SectionARow::Accepted,
        SectionARow::OnlyCallOrJump26,
        SectionARow::OnlyPairsSimdUndef,
        SectionARow::Call26PlusPairsSimdUndef,
        SectionARow::OnlyAllocaAddr,
        SectionARow::Call26PlusAllocaAddr,
        SectionARow::IndirectCalls,
        SectionARow::OtherPureReject,
        SectionARow::FailedFnLift,
    ];

    fn from_bucket(b: SectionABucket) -> Self {
        match b {
            SectionABucket::Accepted(_) => SectionARow::Accepted,
            SectionABucket::OnlyCallOrJump26 => SectionARow::OnlyCallOrJump26,
            SectionABucket::OnlyPairsSimdUndef => SectionARow::OnlyPairsSimdUndef,
            SectionABucket::Call26PlusPairsSimdUndef => SectionARow::Call26PlusPairsSimdUndef,
            SectionABucket::OnlyAllocaAddr => SectionARow::OnlyAllocaAddr,
            SectionABucket::Call26PlusAllocaAddr => SectionARow::Call26PlusAllocaAddr,
            SectionABucket::IndirectCalls => SectionARow::IndirectCalls,
            SectionABucket::OtherPureReject => SectionARow::OtherPureReject,
            SectionABucket::FailedFnLift => SectionARow::FailedFnLift,
        }
    }

    fn label(self) -> &'static str {
        match self {
            SectionARow::Accepted => "1. Accepted (`--emit-pure`)",
            SectionARow::OnlyCallOrJump26 => "2. ONLY `.call26`/`.jump26`",
            SectionARow::OnlyPairsSimdUndef => {
                "3. ONLY pairs/SIMD/undef (`loadPair64`/`storePair64`/`loadD`/`undef64`)"
            }
            SectionARow::Call26PlusPairsSimdUndef => "4. `.call26` + pairs/SIMD/undef",
            SectionARow::OnlyAllocaAddr => "5. ONLY `allocaAddr`",
            SectionARow::Call26PlusAllocaAddr => "6. `.call26` + `allocaAddr`",
            SectionARow::IndirectCalls => "7. Indirect calls (`callIndirect`/`tailCallIndirect`)",
            SectionARow::OtherPureReject => "7b. Other `--emit-pure` rejection",
            SectionARow::FailedFnLift => "8. Failed `--mode fn` lift",
        }
    }
}

/// Blocker taxonomy for Section B (Gate G6 failed-lift sub-census).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum LiftBlocker {
    Atomics,
    LdpStpQ128,
    LdrStrQ128,
    AdcSbc,
    BfmBfi,
    SvcMrsMsr,
    FpScalarVector,
    EscapedAllocaOrFrame,
    V0X8Abi,
    GotTlsReloc,
    NonRelocInternalBl,
    JumpTableOrTailBrFrame,
    RorShift,
    NoreturnFallthrough,
    TrapOrBrk,
    Other,
}

impl LiftBlocker {
    pub fn label(self) -> &'static str {
        match self {
            LiftBlocker::Atomics => "Atomics (`LDXR`/`STXR`/`LDAR`/`STLR`/`LDADD`/`SWP`/`CAS`)",
            LiftBlocker::LdpStpQ128 => "`LDP`/`STP Q128`",
            LiftBlocker::LdrStrQ128 => "`LDR`/`STR Q128` (incl. `.ldst128Lo12`)",
            LiftBlocker::AdcSbc => "`ADC`/`SBC`/`ADCS`/`SBCS`",
            LiftBlocker::BfmBfi => "`BFM`/`BFI`/`BFXIL`",
            LiftBlocker::SvcMrsMsr => "`SVC`/`MRS`/`MSR`/sys",
            LiftBlocker::FpScalarVector => "FP scalar/vector & SIMD ops",
            LiftBlocker::EscapedAllocaOrFrame => "Escaped-alloca / frame / non-zero FP offset",
            LiftBlocker::V0X8Abi => "`v0`/`x8` ABI",
            LiftBlocker::GotTlsReloc => "GOT/TLS relocs",
            LiftBlocker::NonRelocInternalBl => "Non-reloc internal `BL`",
            LiftBlocker::JumpTableOrTailBrFrame => "Jump-table `BR` / non-zero `spOff` tail-`BR`",
            LiftBlocker::RorShift => "Shifted-reg `ROR` (`and`/`orr`/`eor` `ROR #imm`)",
            LiftBlocker::NoreturnFallthrough => "Noreturn `BL` fallthrough (no block terminator)",
            LiftBlocker::TrapOrBrk => "Trap (`BRK`/`HLT`/`UDF`)",
            LiftBlocker::Other => "Other",
        }
    }
}

/// Classification for Section C (Gate G4 callee pre-classification).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum CalleeClass {
    PureScalarCallees,
    RoOrRwCallees,
    TailOnly,
    NoreturnOrCallNoRet,
    ExternalOrAllocFree,
    ComplexOrUnliftedCallee,
}

impl CalleeClass {
    pub const ALL: [CalleeClass; 6] = [
        CalleeClass::PureScalarCallees,
        CalleeClass::RoOrRwCallees,
        CalleeClass::TailOnly,
        CalleeClass::NoreturnOrCallNoRet,
        CalleeClass::ExternalOrAllocFree,
        CalleeClass::ComplexOrUnliftedCallee,
    ];

    pub fn label(self) -> &'static str {
        match self {
            CalleeClass::PureScalarCallees => "`pure-scalar-callees` (all callees pure 0-mem accepted)",
            CalleeClass::RoOrRwCallees => "`ro-or-rw-callees` (all callees accepted RO/RW, no alloc/free)",
            CalleeClass::TailOnly => "`tail-only` (only `.jump26`, no `.call26`)",
            CalleeClass::NoreturnOrCallNoRet => "`noreturn-or-callNoRet`",
            CalleeClass::ExternalOrAllocFree => "`external-or-alloc-free` (malloc/free/memcpy/external)",
            CalleeClass::ComplexOrUnliftedCallee => "`complex-or-unlifted-callee` (failed lift or calls/allocas)",
        }
    }
}

/// Monadic extraction eligibility sub-category (`--emit-monadic`, validated via `validate_monadic_ir`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum MonadicKind {
    /// Already accepted by `--emit-pure` (zero allocas, call-free).
    Pure,
    /// Call-free function with escaped stack `allocas`, unlocked by `evalMProgPure`.
    AllocaOnly,
    /// Function with direct/indirect calls or tail calls (with or without `allocas`), unlocked by `--emit-monadic`.
    WithCalls,
}

impl MonadicKind {
    pub const ALL: [MonadicKind; 3] = [
        MonadicKind::Pure,
        MonadicKind::AllocaOnly,
        MonadicKind::WithCalls,
    ];

    pub fn label(self) -> &'static str {
        match self {
            MonadicKind::Pure => "`extract_pure` (`--emit-pure` baseline)",
            MonadicKind::AllocaOnly => {
                "`extract_monadic_alloca_only` (call-free escaped `allocas`, `evalMProgPure`)"
            }
            MonadicKind::WithCalls => {
                "`extract_monadic_with_calls` (calls/tail-calls + optional `allocas`, `--emit-monadic`)"
            }
        }
    }
}

/// HighIR emission eligibility sub-category (`--emit-high`, validated via `high_emit`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum HighKind {
    /// Acyclic HighIR (`<fn>High`).
    Acyclic,
    /// Cyclic HighIR (`<fn>HighFuel` / structured `whileFuel`).
    Cyclic,
}

impl HighKind {
    pub const ALL: [HighKind; 2] = [HighKind::Acyclic, HighKind::Cyclic];

    pub fn label(self) -> &'static str {
        match self {
            HighKind::Acyclic => "`high_acyclic` (`--emit-high` acyclic)",
            HighKind::Cyclic => "`high_cyclic` (`--emit-high` cyclic / `whileFuel`)",
        }
    }
}

/// Per-suite DWARF discovery and struct-lens summary for `--census`.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SuiteDwarfSummary {
    pub source_count: usize,
    pub struct_layouts: usize,
    pub lens_eligible_structs: usize,
}

#[derive(Debug, Clone)]
pub struct AtomCensusRecord {
    pub suite: String,
    pub ident: String,
    pub debug_name: String,
    pub insns: usize,
    pub bucket: SectionABucket,
    pub monadic_kind: Option<MonadicKind>,
    pub high_kind: Option<HighKind>,
    pub monadic_high_kind: Option<HighKind>,
    pub has_dwarf_params: bool,
    pub has_dwarf_struct_lens: bool,
    pub pure_blockers: Vec<String>,
    pub lift_error: Option<String>,
    pub lift_blockers: BTreeSet<LiftBlocker>,
    pub direct_calls: Vec<TargetRef>,
    pub tail_jumps: Vec<TargetRef>,
    pub has_ret: bool,
}

impl AtomCensusRecord {
    pub fn is_unified_high_eligible(&self) -> bool {
        self.high_kind.is_some() || self.monadic_high_kind.is_some()
    }
}

#[derive(Debug, Clone, Default)]
pub struct CountStat {
    pub atoms: usize,
    pub insns: usize,
}

impl CountStat {
    fn add(&mut self, insns: usize) {
        self.atoms += 1;
        self.insns += insns;
    }
}

fn strip_text_section_prefix(debug_name: &str) -> Option<&str> {
    for prefix in &[
        ".text.unlikely.",
        ".text.startup.",
        ".text.hot.",
        ".text.",
    ] {
        if let Some(rest) = debug_name.strip_prefix(prefix) {
            if !rest.is_empty() {
                return Some(rest);
            }
        }
    }
    None
}

/// Build auto-inferred `CallSig`s for every `.call26` / `.jump26` target in `atom.relocs`,
/// using per-target `arg_counts` (defaulting to `0` when absent).
fn synthesize_call_sigs(
    atom: &ParsedCodeAtom,
    call_ret_count: usize,
    tail_ret_count: usize,
    arg_counts: &BTreeMap<TargetRef, usize>,
) -> Vec<CallSig> {
    let mut jump_targets: BTreeSet<TargetRef> = BTreeSet::new();
    let mut all_targets: BTreeSet<TargetRef> = BTreeSet::new();
    for r in &atom.relocs {
        if let Some(t) = &r.target {
            match r.kind {
                RelocKind::Jump26 => {
                    jump_targets.insert(t.clone());
                    all_targets.insert(t.clone());
                }
                RelocKind::Call26 => {
                    all_targets.insert(t.clone());
                }
                _ => {}
            }
        }
    }
    all_targets
        .into_iter()
        .enumerate()
        .map(|(idx, target)| {
            // `fn_lift::lift_fn` requires `sig.ret_count == hints.ret_regs.len()` on `.jump26`.
            let ret_count = if jump_targets.contains(&target) {
                tail_ret_count
            } else {
                call_ret_count
            };
            let arg_count = arg_counts.get(&target).copied().unwrap_or(0);
            CallSig {
                sym_id: idx,
                target,
                arg_count,
                ret_count,
                varg_count: 0,
                vret_count: 0,
                uses_sret: false,
                sret_override: None,
            }
        })
        .collect()
}

fn default_indirect_sigs(call_ret_count: usize) -> IndirectSigs {
    IndirectSigs {
        blr_by_off: BTreeMap::new(),
        blr_default: Some((0, call_ret_count)),
        tail_br_by_off: BTreeMap::new(),
        tail_br_default: Some(0),
        ..IndirectSigs::default()
    }
}

/// Compute CFG block successor lists for `cfg` (mirrors `fn_lift/mach_cfg.rs::build_succs`).
fn mach_cfg_succs(cfg: &FnMachCfg) -> Vec<Vec<usize>> {
    let n = cfg.blocks.len();
    let mut off_to_bid: BTreeMap<usize, usize> = BTreeMap::new();
    for (bid, b) in cfg.blocks.iter().enumerate() {
        off_to_bid.insert(b.start_off, bid);
    }
    let mut succs = vec![Vec::new(); n];
    for (bid, b) in cfg.blocks.iter().enumerate() {
        if b.is_unreachable {
            continue;
        }
        let term_off = b.term_off();
        match &b.term {
            None => {
                if let Some(&tgt) = off_to_bid.get(&term_off) {
                    succs[bid].push(tgt);
                }
            }
            Some(mi)
                if matches!(
                    mi.reloc,
                    RelocExpect::Jump26 { .. }
                        | RelocExpect::Jump26Sret { .. }
                        | RelocExpect::SelfTailCall { .. }
                        | RelocExpect::TailBr { .. }
                        | RelocExpect::Call26 { .. }
                        | RelocExpect::Call26Sret { .. }
                ) => {}
            Some(mi) => match mi.inst {
                Instr::Ret(_) => {}
                Instr::B(imm) => {
                    let tgt = (term_off as u64).wrapping_add(imm) as usize;
                    if let Some(&tbid) = off_to_bid.get(&tgt) {
                        succs[bid].push(tbid);
                    }
                }
                Instr::BCond(_, imm) | Instr::Cbz { imm, .. } | Instr::Tbz { imm, .. } => {
                    let tgt = (term_off as u64).wrapping_add(imm) as usize;
                    let fall = term_off + 4;
                    if let Some(&tbid) = off_to_bid.get(&tgt) {
                        succs[bid].push(tbid);
                    }
                    if let Some(&fbid) = off_to_bid.get(&fall) {
                        succs[bid].push(fbid);
                    }
                }
                _ => {}
            },
        }
    }
    succs
}

/// Forward must-be-materializable GPR transfer for call-argument prefix inference.
///
/// Tracks which GPRs (`x0..x30`) are guaranteed to hold a materializable SSA or stack-pointer
/// value (excluding `Undef`, `SavedCallee`, and `SymPage`) along every path reaching an
/// instruction.
fn step_arg_valid(valid: &mut [bool; 31], mi: &FnMachInst, call_ret_count: usize) {
    let set = |valid: &mut [bool; 31], r: Reg, v: bool| {
        if let Reg::Gpr(d) = r {
            if d < 31 {
                valid[d as usize] = v;
            }
        }
    };
    let read = |valid: &[bool; 31], r: Reg| -> bool {
        match r {
            Reg::Xzr | Reg::Sp => true,
            Reg::Gpr(d) if d < 31 => valid[d as usize],
            _ => false,
        }
    };

    match &mi.reloc {
        RelocExpect::Call26 { .. }
        | RelocExpect::Call26Sret { .. }
        | RelocExpect::SelfCall { .. }
        | RelocExpect::Blr { .. } => {
            for slot in &mut valid[0..=18] {
                *slot = false;
            }
            valid[30] = false;
            if call_ret_count >= 1 {
                valid[0] = true;
            }
            if call_ret_count >= 2 {
                valid[1] = true;
            }
        }
        RelocExpect::Jump26 { .. }
        | RelocExpect::Jump26Sret { .. }
        | RelocExpect::SelfTailCall { .. }
        | RelocExpect::TailBr { .. }
        | RelocExpect::JumpTable { .. }
        | RelocExpect::StackProbeLoop { .. } => {}
        RelocExpect::AdrAnchor { .. } => {
            if let Instr::Adr { rd, .. } = mi.inst {
                set(valid, rd, false);
            }
        }
        RelocExpect::AdrpAdd { rd, .. } | RelocExpect::GotPair { rd, .. } => {
            if *rd < 31 {
                valid[*rd as usize] = true;
            }
        }
        RelocExpect::AdrpPage { rd, .. } | RelocExpect::AdrGotPage { rd, .. } => {
            // `SymPage`/`GotPage` cannot be materialized as a 64-bit call argument.
            set(valid, *rd, false);
        }
        RelocExpect::AddLo12 { rd, .. } | RelocExpect::Ld64GotLo12 { rt: rd, .. } => {
            set(valid, *rd, true);
        }
        RelocExpect::LdstLo12 { .. } => {
            if let Instr::Ldr { rt, .. } = mi.inst {
                set(valid, rt, true);
            }
        }
        RelocExpect::None => match mi.inst {
            Instr::LogicalShift {
                w: RegWidth::W64,
                op: LogicalOp::ORR,
                rd,
                rn: Reg::Xzr,
                rm,
                sh: ShiftType::LSL,
                amt: 0,
            } => {
                let v = read(valid, rm);
                set(valid, rd, v);
            }
            Instr::Adr { rd, .. }
            | Instr::AddSubImm { rd, .. }
            | Instr::AddSubShift { rd, .. }
            | Instr::AddSubExt { rd, .. }
            | Instr::AddSubCarry { rd, .. }
            | Instr::LogicalImm { rd, .. }
            | Instr::LogicalShift { rd, .. }
            | Instr::MoveWide { rd, .. }
            | Instr::CondSelect { rd, .. }
            | Instr::DataProc1 { rd, .. }
            | Instr::DataProc2 { rd, .. }
            | Instr::DataProc3 { rd, .. }
            | Instr::Bitfield { rd, .. }
            | Instr::Extr { rd, .. } => {
                set(valid, rd, true);
            }
            Instr::FmovGprVec {
                opcode: 0b110, rd, ..
            } => {
                set(valid, Reg::from_zr(rd as u32), true);
            }
            Instr::Ldr { rt, addr, .. } => {
                set(valid, rt, true);
                if let AddrMode::PreIndex(rn, _) | AddrMode::PostIndex(rn, _) = addr {
                    set(valid, rn, true);
                }
            }
            Instr::LdrSimd { addr, .. }
            | Instr::StrSimd { addr, .. }
            | Instr::LdpSimd { addr, .. }
            | Instr::StpSimd { addr, .. }
            | Instr::Str { addr, .. }
            | Instr::Stp { addr, .. } => {
                if let AddrMode::PreIndex(rn, _) | AddrMode::PostIndex(rn, _) = addr {
                    set(valid, rn, true);
                }
            }
            Instr::Ldp { rt1, rt2, addr, .. } => {
                set(valid, rt1, true);
                set(valid, rt2, true);
                if let AddrMode::PreIndex(rn, _) | AddrMode::PostIndex(rn, _) = addr {
                    set(valid, rn, true);
                }
            }
            Instr::LdarStlr {
                is_load: true, rt, ..
            }
            | Instr::Ldapr { rt, .. }
            | Instr::Ldxr { rt, .. }
            | Instr::AtomicRmw { rt, .. } => {
                set(valid, rt, true);
            }
            Instr::Stxr { rs, .. } | Instr::Cas { rs, .. } => {
                set(valid, rs, true);
            }
            _ => {}
        },
    }
}

/// Infer conservative per-target and per-indirect-call `arg_count`s from the maximal contiguous
/// materializable `x0..x7` prefix along all paths reaching each call site.
///
/// Passing non-zero `arg_count`s allows `fn_lift::infer_frame_layout` to detect call-site escaped
/// stack allocas (`add x0..x7, sp/x29, #imm`) instead of hiding them behind `arg_count: 0`, while
/// avoiding false failures on registers clobbered to `Undef` by earlier calls.
fn infer_call_arg_counts(
    cfg: &FnMachCfg,
    call_ret_count: usize,
) -> (
    BTreeMap<TargetRef, usize>,
    BTreeMap<usize, usize>,
    BTreeMap<usize, usize>,
) {
    let n = cfg.blocks.len();
    let succs = mach_cfg_succs(cfg);
    let mut in_valid: Vec<Option<[bool; 31]>> = vec![None; n];
    let mut entry = [false; 31];
    for slot in &mut entry[0..8] {
        *slot = true;
    }
    in_valid[cfg.entry] = Some(entry);

    loop {
        let mut changed = false;
        for bid in 0..n {
            let Some(mut cur) = in_valid[bid] else {
                continue;
            };
            for mi in &cfg.blocks[bid].insts {
                step_arg_valid(&mut cur, mi, call_ret_count);
            }
            for &s in &succs[bid] {
                match &mut in_valid[s] {
                    None => {
                        in_valid[s] = Some(cur);
                        changed = true;
                    }
                    Some(prev) => {
                        for i in 0..31 {
                            if prev[i] && !cur[i] {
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

    let valid_prefix = |valid: &[bool; 31]| -> usize { (0..8).take_while(|&i| valid[i]).count() };
    let mut direct_args: BTreeMap<TargetRef, usize> = BTreeMap::new();
    let mut blr_args: BTreeMap<usize, usize> = BTreeMap::new();
    let mut tail_br_args: BTreeMap<usize, usize> = BTreeMap::new();

    for bid in 0..n {
        let Some(mut cur) = in_valid[bid] else {
            continue;
        };
        let mut inst_off = cfg.blocks[bid].start_off;
        for mi in &cfg.blocks[bid].insts {
            match &mi.reloc {
                RelocExpect::Call26 { target, addend, .. }
                | RelocExpect::Call26Sret { target, addend, .. } => {
                    let k = valid_prefix(&cur);
                    let eff = fn_lift::effective_call_target(target, *addend)
                        .unwrap_or_else(|| target.clone());
                    direct_args
                        .entry(eff)
                        .and_modify(|e| *e = (*e).min(k))
                        .or_insert(k);
                }
                RelocExpect::SelfCall { sym_id, .. } => {
                    if let Some(sig) = cfg.sym_sigs.get(*sym_id) {
                        let k = valid_prefix(&cur);
                        direct_args
                            .entry(sig.target.clone())
                            .and_modify(|e| *e = (*e).min(k))
                            .or_insert(k);
                    }
                }
                RelocExpect::Blr { .. } => {
                    blr_args.insert(inst_off, valid_prefix(&cur));
                }
                _ => {}
            }
            step_arg_valid(&mut cur, mi, call_ret_count);
            inst_off += mi.byte_len();
        }
        if let Some(term) = &cfg.blocks[bid].term {
            match &term.reloc {
                RelocExpect::Jump26 { target, addend, .. }
                | RelocExpect::Jump26Sret { target, addend, .. }
                | RelocExpect::Call26 { target, addend, .. }
                | RelocExpect::Call26Sret { target, addend, .. } => {
                    let k = valid_prefix(&cur);
                    let eff = fn_lift::effective_call_target(target, *addend)
                        .unwrap_or_else(|| target.clone());
                    direct_args
                        .entry(eff)
                        .and_modify(|e| *e = (*e).min(k))
                        .or_insert(k);
                }
                RelocExpect::SelfTailCall { sym_id, .. } => {
                    if let Some(sig) = cfg.sym_sigs.get(*sym_id) {
                        let k = valid_prefix(&cur);
                        direct_args
                            .entry(sig.target.clone())
                            .and_modify(|e| *e = (*e).min(k))
                            .or_insert(k);
                    }
                }
                RelocExpect::TailBr { .. } => {
                    tail_br_args.insert(cfg.blocks[bid].term_off(), valid_prefix(&cur));
                }
                _ => {}
            }
        }
    }

    (direct_args, blr_args, tail_br_args)
}

/// Try lifting `bytes` + `atom.relocs` with `fn_lift`, attempting standard AAPCS64 signatures
/// (`x0..x7` entry args; `x0`, void, or `x0,x1` return; 1- or 2-ret callees).
fn try_fn_lift(atom: &ParsedCodeAtom, bytes: &[u8], rodata: &RodataStore) -> Result<IrFn> {
    let std_args: &[u8] = &[0, 1, 2, 3, 4, 5, 6, 7];
    let sret_args: &[u8] = &[0, 1, 2, 3, 4, 5, 6, 7, 8];
    // Try combinations in order: prefer single i64 return (`[0]`), then void (`[]`),
    // trying `call_ret_count = 1` first, then `2`, and finally 2-reg return `[0, 1]`.
    let attempts: &[(&[u8], &[u8], usize)] = &[
        (std_args, &[0], 1),
        (std_args, &[], 1),
        (std_args, &[0], 2),
        (std_args, &[], 2),
        (std_args, &[0, 1], 2),
        (sret_args, &[], 1),
        (sret_args, &[0], 1),
        (sret_args, &[], 2),
        (sret_args, &[0], 2),
        (sret_args, &[0, 1], 2),
    ];
    let empty_args: BTreeMap<TargetRef, usize> = BTreeMap::new();
    let empty_noreturn: BTreeSet<TargetRef> = BTreeSet::new();
    let mut best_err: Option<((u8, u8), anyhow::Error)> = None;
    let err_non_stale_abi = |e: &anyhow::Error| -> u8 {
        let msg = e.to_string();
        if msg.contains("register x8 is not defined")
            || msg.contains("register w8 is not defined")
            || msg.contains("register x0 is not defined")
            || msg.contains("register x1 is not defined")
            || msg.contains("cannot save undefined reg Gpr(8)")
            || msg.contains("cannot save undefined reg Gpr(0)")
            || msg.contains("cannot save undefined reg Gpr(1)")
            || msg.contains("sym_sigs")
        {
            0
        } else {
            1
        }
    };
    let self_target = TargetRef::Atom {
        id_expr: format!("{}AtomId", atom.ident),
        sec_off: 0,
    };
    for &(entry_args, ret_regs, call_ret) in attempts {
        let probe_sigs = synthesize_call_sigs(atom, call_ret, ret_regs.len(), &empty_args);
        let probe_indirect = default_indirect_sigs(call_ret);
        let probe_self = CallSig {
            sym_id: probe_sigs.len(),
            target: self_target.clone(),
            arg_count: 0,
            ret_count: ret_regs.len(),
            varg_count: 0,
            vret_count: 0,
            uses_sret: entry_args.contains(&8),
            sret_override: None,
        };
        let res = (|| -> std::result::Result<IrFn, (u8, anyhow::Error)> {
            let probe_mach = fn_lift::build_fn_mach_cfg_with_self(
                bytes,
                &atom.relocs,
                &probe_sigs,
                &probe_indirect,
                0,
                &empty_noreturn,
                rodata,
                Some(&probe_self),
            )
            .map_err(|e| (0, e))?;
            let (direct_args, blr_args, tail_br_args) =
                infer_call_arg_counts(&probe_mach, call_ret);
            let mut mach = if direct_args.values().all(|&k| k == 0)
                && blr_args.values().all(|&k| k == 0)
                && tail_br_args.values().all(|&k| k == 0)
            {
                probe_mach
            } else {
                let call_sigs =
                    synthesize_call_sigs(atom, call_ret, ret_regs.len(), &direct_args);
                let indirect_sigs = IndirectSigs {
                    blr_by_off: blr_args
                        .into_iter()
                        .map(|(off, k)| (off, (k, call_ret)))
                        .collect(),
                    blr_default: Some((0, call_ret)),
                    tail_br_by_off: tail_br_args,
                    tail_br_default: Some(0),
                    ..IndirectSigs::default()
                };
                let self_sig = CallSig {
                    sym_id: call_sigs.len(),
                    target: self_target.clone(),
                    arg_count: direct_args.get(&self_target).copied().unwrap_or(0),
                    ret_count: ret_regs.len(),
                    varg_count: 0,
                    vret_count: 0,
                    uses_sret: entry_args.contains(&8),
                    sret_override: None,
                };
                fn_lift::build_fn_mach_cfg_with_self(
                    bytes,
                    &atom.relocs,
                    &call_sigs,
                    &indirect_sigs,
                    0,
                    &empty_noreturn,
                    rodata,
                    Some(&self_sig),
                )
                .map_err(|e| (1, e))?
            };
            let layout = fn_lift::infer_frame_layout(&mach, 0, &[]).map_err(|e| (2, e))?;
            let hints = fn_lift::compute_fn_hints_with_masks(&mut mach, layout, entry_args, ret_regs)
                .map_err(|e| (3, e))?;
            fn_lift::lift_fn(&mach, &hints).map_err(|e| (4, e))
        })();
        match res {
            Ok(ir) => return Ok(ir),
            Err((stage, e)) => {
                let score = (stage, err_non_stale_abi(&e));
                if best_err.as_ref().is_none_or(|(best_score, _)| score > *best_score) {
                    best_err = Some((score, e));
                }
            }
        }
    }
    Err(best_err.unwrap().1)
}

/// Compute CFG cyclicity, memory/symbol/store usage, and pure-emit blockers directly on `IrFn`.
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

fn classify_lifted_ir(
    ident: &str,
    ir: &IrFn,
) -> (
    SectionABucket,
    Option<MonadicKind>,
    Option<HighKind>,
    Option<HighKind>,
    Vec<String>,
    bool,
) {
    let mut uses_mem = false;
    let mut uses_sym = false;
    let mut has_store = false;
    let mut has_ret = false;

    let mut has_direct_call = false;
    let mut has_indirect_call = false;
    let mut has_alloca = !ir.allocas.is_empty();
    let mut has_pair_simd_undef = false;
    let mut blocker_tags: BTreeSet<String> = BTreeSet::new();

    if !ir.allocas.is_empty() {
        blocker_tags.insert("allocaAddr".to_string());
    }

    for blk in &ir.blocks {
        for op in &blk.ops {
            match op {
                Op::Pure(PureOp::AllocaAddr(_, _), _) => {
                    has_alloca = true;
                    blocker_tags.insert("allocaAddr".to_string());
                }
                Op::Pure(PureOp::SymAddr(_, _), _) => {
                    uses_sym = true;
                }
                Op::Pure(_, _) => {}
                Op::Load { .. } | Op::LoadPair64 { .. } | Op::LoadD { .. } => {
                    uses_mem = true;
                }
                Op::LoadQ { .. } | Op::LoadPairQ { .. } | Op::LoadVecN { .. } => {
                    uses_mem = true;
                    has_pair_simd_undef = true;
                    blocker_tags.insert("loadQ/loadPairQ".to_string());
                }
                Op::Store { .. } | Op::StorePair64 { .. } => {
                    has_store = true;
                }
                Op::StoreD { .. }
                | Op::StoreQ { .. }
                | Op::StorePairQ { .. }
                | Op::StoreVecN { .. } => {
                    has_store = true;
                    has_pair_simd_undef = true;
                    blocker_tags.insert("storeD/storeQ/storePairQ".to_string());
                }
                Op::LoadAtomic { .. } => {
                    uses_mem = true;
                    has_pair_simd_undef = true;
                    blocker_tags.insert("atomic".to_string());
                }
                Op::StoreAtomic { .. }
                | Op::AtomicRmw { .. }
                | Op::Cas { .. }
                | Op::Stxr { .. } => {
                    uses_mem = true;
                    has_store = true;
                    has_pair_simd_undef = true;
                    blocker_tags.insert("atomic".to_string());
                }
                Op::Undef64 => {
                    has_pair_simd_undef = true;
                    blocker_tags.insert("undef64".to_string());
                }
                Op::Call { .. } => {
                    has_direct_call = true;
                    blocker_tags.insert("call26".to_string());
                }
                Op::CallIndirect { .. } => {
                    has_indirect_call = true;
                    blocker_tags.insert("callIndirect".to_string());
                }
            }
        }
        match &blk.term {
            Term::Ret(_) => {
                has_ret = true;
            }
            Term::Jump { .. }
            | Term::CondBr { .. }
            | Term::Switch { .. }
            | Term::Unreachable => {}
            Term::TailCall { .. } => {
                has_direct_call = true;
                blocker_tags.insert("jump26".to_string());
            }
            Term::CallNoRet { .. } => {
                has_direct_call = true;
                blocker_tags.insert("callNoRet".to_string());
            }
            Term::TailCallIndirect { .. } => {
                has_indirect_call = true;
                blocker_tags.insert("tailCallIndirect".to_string());
            }
        }
    }

    let is_cyclic = is_ir_cyclic(ir);
    let monadic_plan = monadic_emit::validate_monadic_ir(ir).ok();
    let default_hints = DwarfHints::default();
    let high_opts = HighEmitOptions {
        hints: &default_hints,
        emit_lenses: false,
        rodata: None,
        typed_calls: false,
    };
    let high_kind = if high_emit::emit_high_section(ident, ir, &high_opts).is_ok() {
        Some(if is_cyclic {
            HighKind::Cyclic
        } else {
            HighKind::Acyclic
        })
    } else {
        None
    };
    let monadic_high_kind = if high_emit::can_emit_monadic_high(ir) {
        Some(if is_cyclic {
            HighKind::Cyclic
        } else {
            HighKind::Acyclic
        })
    } else {
        None
    };

    // Run `pure_emit::emit_pure_section` directly to match `--emit-pure` acceptance bit-for-bit.
    match pure_emit::emit_pure_section(ident, ir) {
        Ok(_) => {
            let is_void = ir.ret_tys.is_empty();
            let kind = match (is_cyclic, has_store || is_void, uses_mem || uses_sym) {
                (false, true, _) => AcceptedKind::AcyclicRw,
                (false, false, true) => AcceptedKind::AcyclicRo,
                (false, false, false) => AcceptedKind::AcyclicPure,
                (true, true, _) => AcceptedKind::CyclicRw,
                (true, false, true) => AcceptedKind::CyclicRo,
                (true, false, false) => AcceptedKind::CyclicPure,
            };
            let monadic_kind = monadic_plan.map(|_| MonadicKind::Pure);
            (
                SectionABucket::Accepted(kind),
                monadic_kind,
                high_kind,
                monadic_high_kind,
                Vec::new(),
                has_ret,
            )
        }
        Err(e) => {
            let bucket = if has_indirect_call {
                SectionABucket::IndirectCalls
            } else if has_alloca && has_direct_call {
                SectionABucket::Call26PlusAllocaAddr
            } else if has_alloca {
                SectionABucket::OnlyAllocaAddr
            } else if has_direct_call && has_pair_simd_undef {
                SectionABucket::Call26PlusPairsSimdUndef
            } else if has_direct_call {
                SectionABucket::OnlyCallOrJump26
            } else if has_pair_simd_undef {
                SectionABucket::OnlyPairsSimdUndef
            } else {
                blocker_tags.insert(format!("pure_emit:{}", shorten_err(&e.to_string())));
                SectionABucket::OtherPureReject
            };
            let monadic_kind = monadic_plan.map(|plan| {
                if plan.is_call_free() {
                    MonadicKind::AllocaOnly
                } else {
                    MonadicKind::WithCalls
                }
            });
            (
                bucket,
                monadic_kind,
                high_kind,
                monadic_high_kind,
                blocker_tags.into_iter().collect(),
                has_ret,
            )
        }
    }
}

fn shorten_err(msg: &str) -> String {
    let first = msg.lines().next().unwrap_or(msg).trim();
    if first.len() > 80 {
        format!("{}...", &first[..77])
    } else {
        first.to_string()
    }
}

/// Classify a single raw 32-bit AArch64 instruction word when `decode_leaf_word` fails or
/// returns an instruction unsupported by `fn_lift`.
fn classify_raw_word_blocker(w: u32, off: usize, has_reloc_at_off: bool) -> Option<LiftBlocker> {
    // Non-reloc internal `BL` (bits[31:26] = 100101)
    if (w & 0xfc00_0000) == 0x9400_0000 {
        if !has_reloc_at_off {
            return Some(LiftBlocker::NonRelocInternalBl);
        }
        return None;
    }

    match decode_leaf_word(w, off) {
        Ok(inst) => match inst {
            Instr::AddSubShift {
                sh: ShiftType::ROR,
                ..
            } => Some(LiftBlocker::RorShift),
            Instr::LdrSimd {
                sz,
                addr: AddrMode::PreIndex(Reg::Sp, _) | AddrMode::PostIndex(Reg::Sp, _),
                ..
            } if !matches!(sz, crate::decode::SimdMemSize::D64) => {
                Some(LiftBlocker::EscapedAllocaOrFrame)
            }
            Instr::StrSimd {
                sz,
                addr: AddrMode::PreIndex(Reg::Sp, _) | AddrMode::PostIndex(Reg::Sp, _),
                ..
            }
            | Instr::LdpSimd {
                sz,
                addr: AddrMode::PreIndex(Reg::Sp, _) | AddrMode::PostIndex(Reg::Sp, _),
                ..
            }
            | Instr::StpSimd {
                sz,
                addr: AddrMode::PreIndex(Reg::Sp, _) | AddrMode::PostIndex(Reg::Sp, _),
                ..
            } if !matches!(sz, crate::decode::SimdMemSize::D64) => {
                Some(LiftBlocker::EscapedAllocaOrFrame)
            }
            Instr::LdrSimd {
                addr: AddrMode::RegOffset(_, _, _, shift_amt),
                ..
            }
            | Instr::StrSimd {
                addr: AddrMode::RegOffset(_, _, _, shift_amt),
                ..
            } if shift_amt > 4 => Some(LiftBlocker::LdrStrQ128),
            Instr::LogicalImm { op, .. }
                if !matches!(
                    op,
                    LogicalOp::AND | LogicalOp::ANDS | LogicalOp::ORR | LogicalOp::EOR
                ) =>
            {
                Some(LiftBlocker::Other)
            }
            Instr::DataProc1 {
                w: RegWidth::W32,
                op: DataProc1Op::REV32,
                ..
            } => Some(LiftBlocker::Other),
            Instr::AddSubExt { shift, .. } if shift > 4 => Some(LiftBlocker::Other),
            // Single-reg W64 `str [sp, #-K]!` and `ldr [sp], #K` are supported prologue/epilogue forms.
            Instr::Ldr {
                rw: RegWidth::W64,
                mw: MemWidth::X64,
                signed: false,
                addr: AddrMode::PostIndex(Reg::Sp, _),
                ..
            }
            | Instr::Str {
                mw: MemWidth::X64,
                addr: AddrMode::PreIndex(Reg::Sp, _),
                ..
            } => None,
            Instr::Ldr {
                addr: AddrMode::PreIndex(Reg::Sp, _) | AddrMode::PostIndex(Reg::Sp, _),
                ..
            }
            | Instr::Str {
                addr: AddrMode::PreIndex(Reg::Sp, _) | AddrMode::PostIndex(Reg::Sp, _),
                ..
            } => Some(LiftBlocker::EscapedAllocaOrFrame),
            // `Stp`: W64 PreIndex SP is prologue; non-SP Pre/PostIndex, Offset, UnscaledOffset are supported.
            Instr::Stp {
                w: RegWidth::W64,
                addr: AddrMode::PreIndex(Reg::Sp, _),
                ..
            } => None,
            Instr::Stp {
                addr: AddrMode::PreIndex(Reg::Sp, _) | AddrMode::PostIndex(Reg::Sp, _),
                ..
            } => Some(LiftBlocker::EscapedAllocaOrFrame),
            Instr::Stp { .. } => None,
            // `Ldp`: W64 unsigned PostIndex SP is epilogue; non-SP Pre/PostIndex, Offset, UnscaledOffset, and LDPSW are supported.
            Instr::Ldp {
                w: RegWidth::W64,
                signed: false,
                addr: AddrMode::PostIndex(Reg::Sp, _),
                ..
            } => None,
            Instr::Ldp {
                addr: AddrMode::PreIndex(Reg::Sp, _) | AddrMode::PostIndex(Reg::Sp, _),
                ..
            } => Some(LiftBlocker::EscapedAllocaOrFrame),
            Instr::Ldp { .. } => None,
            Instr::FmovGprVec {
                sf,
                ftype,
                rmode,
                opcode,
                ..
            } => {
                if crate::fn_lift::simd::classify_fmov_gpr_vec(sf, ftype, rmode, opcode).is_some() {
                    None
                } else {
                    Some(LiftBlocker::FpScalarVector)
                }
            }
            Instr::SimdImmShift {
                q,
                op,
                immh,
                immb,
                opcode,
                rn,
                ..
            } => {
                let supported = if immh == 0 {
                    crate::fn_lift::simd::eval_simd_movi_imm(q, op, immh, immb, opcode, rn)
                        .is_some()
                        || crate::fn_lift::simd::valid_simd_mod_imm_rmw(opcode)
                } else {
                    crate::fn_lift::simd::valid_simd_imm_shift(q, op, immh, opcode)
                };
                if supported {
                    None
                } else {
                    Some(LiftBlocker::FpScalarVector)
                }
            }
            Instr::SimdInsDup {
                q,
                op,
                imm5,
                imm4,
                ..
            } => {
                if crate::fn_lift::simd::classify_simd_ins_dup(q, op, imm5, imm4).is_some() {
                    None
                } else {
                    Some(LiftBlocker::FpScalarVector)
                }
            }
            Instr::SimdThreeSame {
                q,
                u,
                size,
                opcode,
                ..
            } => {
                if crate::fn_lift::simd::valid_simd_three_same(q, u, size, opcode) {
                    None
                } else {
                    Some(LiftBlocker::FpScalarVector)
                }
            }
            Instr::SimdTwoRegMisc {
                q,
                u,
                size,
                opcode,
                ..
            } => {
                if crate::fn_lift::simd::valid_simd_two_reg_misc(q, u, size, opcode) {
                    None
                } else {
                    Some(LiftBlocker::FpScalarVector)
                }
            }
            Instr::SimdAcrossLanes {
                q,
                u,
                size,
                opcode,
                ..
            } => {
                if crate::fn_lift::simd::valid_simd_across_lanes(q, u, size, opcode) {
                    None
                } else {
                    Some(LiftBlocker::FpScalarVector)
                }
            }
            Instr::SimdPermute {
                q, size, opcode, ..
            } => {
                if crate::fn_lift::simd::valid_simd_permute(q, size, opcode) {
                    None
                } else {
                    Some(LiftBlocker::FpScalarVector)
                }
            }
            Instr::SimdExt { q, imm4, .. } => {
                if crate::fn_lift::simd::valid_simd_ext(q, imm4) {
                    None
                } else {
                    Some(LiftBlocker::FpScalarVector)
                }
            }
            Instr::SimdDupScalar { imm5, .. } => {
                if crate::fn_lift::simd::valid_simd_dup_scalar(imm5) {
                    None
                } else {
                    Some(LiftBlocker::FpScalarVector)
                }
            }
            Instr::St1SinglePost {
                q,
                opcode,
                s_bit,
                size,
                ..
            }
            | Instr::SimdLdSt1Single {
                q,
                opcode,
                s_bit,
                size,
                ..
            } => {
                if crate::fn_lift::simd::simd_ld_st1_single_info(q, opcode, s_bit, size).is_some() {
                    None
                } else {
                    Some(LiftBlocker::FpScalarVector)
                }
            }
            Instr::SimdLdStSingle {
                q,
                selem,
                scale,
                s_bit,
                size,
                ..
            } => {
                if (selem == 2 || selem == 4)
                    && crate::fn_lift::simd::simd_ld_st_single_info(q, scale, s_bit, size).is_some()
                {
                    None
                } else {
                    Some(LiftBlocker::FpScalarVector)
                }
            }
            Instr::Bl(_) => Some(LiftBlocker::NonRelocInternalBl),
            _ => None,
        },
        Err(_) => Some(classify_undecoded_word(w)),
    }
}

fn classify_undecoded_word(w: u32) -> LiftBlocker {
    // 1. Atomics:
    //   - Load/Store exclusive, ordered, CAS/CASP: bits[29:24] == 001000 (`(w & 0x3f00_0000) == 0x0800_0000`)
    //   - LSE atomics (`LDADD`/`SWP`/`LDSET`/`LDCLR`/`LDEOR`/`LDAPR`...): `(w & 0x3b20_0c00) == 0x3820_0000`
    if (w & 0x3f00_0000) == 0x0800_0000 || (w & 0x3b20_0c00) == 0x3820_0000 {
        return LiftBlocker::Atomics;
    }

    // 2. SIMD/FP Load/Store Pair (`LDP`/`STP` Q128 / D64 / S32):
    //   bits[29:25] == 10110 (`(w & 0x3e00_0000) == 0x2c00_0000`)
    if (w & 0x3e00_0000) == 0x2c00_0000 {
        let opc = (w >> 30) & 3;
        if opc == 2 {
            return LiftBlocker::LdpStpQ128;
        }
        return LiftBlocker::FpScalarVector;
    }

    // 3. SIMD/FP Load/Store Register (unsigned imm / unscaled / pre / post / reg-offset) & literal:
    //   - Register: `(w & 0x3e00_0000) == 0x3c00_0000`
    //     Q128 has `size == 0` (bits[31:30]==0) and `opc[1] == 1` (bit 23 == 1).
    if (w & 0x3e00_0000) == 0x3c00_0000 {
        let size = (w >> 30) & 3;
        let opc = (w >> 22) & 3;
        if size == 0 && (opc & 2) == 2 {
            return LiftBlocker::LdrStrQ128;
        }
        return LiftBlocker::FpScalarVector;
    }
    //   - PC-relative literal SIMD/FP load (`LDR Qt/Dt/St, label`): `(w & 0x3f00_0000) == 0x1c00_0000`
    if (w & 0x3f00_0000) == 0x1c00_0000 {
        let opc = (w >> 30) & 3;
        if opc == 2 {
            return LiftBlocker::LdrStrQ128;
        }
        return LiftBlocker::FpScalarVector;
    }

    // 4. `BFM` (`BFI`/`BFXIL`/`BFC`):
    //   `(w & 0x7f80_0000) == 0x3300_0000`
    if (w & 0x7f80_0000) == 0x3300_0000 {
        return LiftBlocker::BfmBfi;
    }

    // 6. Exception generation (`SVC`/`HVC`/`SMC` vs `BRK`/`HLT`) & System (`MRS`/`MSR`/`SYS`/barriers):
    if (w & 0xff00_0000) == 0xd400_0000 {
        // `SVC`: `(w & 0xffe0_001f) == 0xd400_0001`
        if (w & 0xffe0_001f) == 0xd400_0001 {
            return LiftBlocker::SvcMrsMsr;
        }
        // `BRK` / `HLT`
        return LiftBlocker::TrapOrBrk;
    }
    // `UDF`: `(w & 0xffff_0000) == 0x0000_0000`
    if (w & 0xffff_0000) == 0x0000_0000 {
        return LiftBlocker::TrapOrBrk;
    }
    // System instructions (`MRS`, `MSR`, `SYS`, `SYSL`, `DMB`/`DSB`/`ISB`, `HINT` other than NOP):
    //   `(w & 0xffc0_0000) == 0xd500_0000`
    if (w & 0xffc0_0000) == 0xd500_0000 {
        // Memory barriers (`DMB`/`DSB`/`ISB`): `(w & 0xffff_f01f) == 0xd503_301f`
        if (w & 0xffff_f01f) == 0xd503_301f {
            return LiftBlocker::Atomics;
        }
        return LiftBlocker::SvcMrsMsr;
    }

    // 7. Data processing — Scalar Floating-Point & Advanced SIMD (`bits[27:25] == 111`)
    //    and Advanced SIMD load/store multiple/single structures (`LD1`/`ST1`/..):
    if (w & 0x0e00_0000) == 0x0e00_0000 || (w & 0xbe00_0000) == 0x0c00_0000 {
        return LiftBlocker::FpScalarVector;
    }

    LiftBlocker::Other
}

fn classify_fn_lift_error(err: &str) -> LiftBlocker {
    let e = err;
    if e.contains("unsupported relocation kind") {
        if e.contains("ldst128") || e.contains("Ldst128") {
            return LiftBlocker::LdrStrQ128;
        }
        if e.contains("Got")
            || e.contains("got")
            || e.contains("Tls")
            || e.contains("tls")
            || e.contains("tprel")
            || e.contains("Tprel")
        {
            return LiftBlocker::GotTlsReloc;
        }
        return LiftBlocker::Other;
    }
    if e.contains("ROR shift unsupported") {
        return LiftBlocker::RorShift;
    }
    if e.contains("addSubCarry") {
        return LiftBlocker::AdcSbc;
    }
    if e.contains("falls off end of atom without terminator") {
        return LiftBlocker::NoreturnFallthrough;
    }
    if e.contains("tailBr") && (e.contains("spOff") || e.contains("callee-saved")) {
        return LiftBlocker::JumpTableOrTailBrFrame;
    }
    if e.contains("vreg v")
        || e.contains("write_vreg")
        || e.contains("register x8 is not defined")
        || e.contains("register w8 is not defined")
        || e.contains("Loc::Vreg")
    {
        return LiftBlocker::V0X8Abi;
    }
    if e.contains("spOff")
        || e.contains("sp_off")
        || e.contains("frame")
        || e.contains("alloca")
        || e.contains("entrySp")
        || e.contains("private slot")
        || e.contains("Slot(")
        || e.contains("PreIndex SP")
        || e.contains("PostIndex SP")
        || e.contains("symbolic SP")
        || e.contains("callee-saved")
        || e.contains("cannot save undefined reg")
        || e.contains("savedCallee")
        || e.contains("stp PreIndex")
        || e.contains("ldp PostIndex")
    {
        return LiftBlocker::EscapedAllocaOrFrame;
    }
    if e.contains("fmovGprVec")
        || e.contains("simdImmShift")
        || e.contains("simdInsDup")
        || e.contains("simdThreeSame")
        || e.contains("simdTwoRegMisc")
        || e.contains("simdAcrossLanes")
        || e.contains("LdrSimd")
    {
        return LiftBlocker::FpScalarVector;
    }
    if e.contains("unsupported instruction Bl(") {
        return LiftBlocker::NonRelocInternalBl;
    }
    LiftBlocker::Other
}

/// Collect ALL lift blockers present in a failed-lift atom (scanning relocs, every 4-byte word,
/// and the `fn_lift` error when all instructions/relocs were otherwise supported).
fn collect_failed_lift_blockers(
    atom: &ParsedCodeAtom,
    bytes: &[u8],
    err: &str,
) -> BTreeSet<LiftBlocker> {
    let mut blockers = BTreeSet::new();
    let mut reloc_offs: BTreeSet<usize> = BTreeSet::new();

    for r in &atom.relocs {
        reloc_offs.insert(r.offset);
        if let RelocKind::Other(ref k) = r.kind {
            if k.contains("ldst128") || k.contains("Ldst128") {
                blockers.insert(LiftBlocker::LdrStrQ128);
            } else if k.contains("Got")
                || k.contains("got")
                || k.contains("Tls")
                || k.contains("tls")
                || k.contains("tprel")
                || k.contains("Tprel")
            {
                blockers.insert(LiftBlocker::GotTlsReloc);
            } else {
                blockers.insert(LiftBlocker::Other);
            }
        }
    }

    let mut off = 0usize;
    while off + 4 <= bytes.len() {
        let w = u32::from_le_bytes([bytes[off], bytes[off + 1], bytes[off + 2], bytes[off + 3]]);
        if let Some(b) = classify_raw_word_blocker(w, off, reloc_offs.contains(&off)) {
            blockers.insert(b);
        }
        off += 4;
    }

    // If all raw words/relocs decoded cleanly (so the failure occurred in CFG/frame/liveness/lift),
    // or if the error points to an ABI/frame/jump-table/reloc issue, record the error-level blocker.
    let err_blocker = classify_fn_lift_error(err);
    if blockers.is_empty()
        || matches!(
            err_blocker,
            LiftBlocker::EscapedAllocaOrFrame
                | LiftBlocker::V0X8Abi
                | LiftBlocker::JumpTableOrTailBrFrame
                | LiftBlocker::GotTlsReloc
        )
    {
        blockers.insert(err_blocker);
    }

    blockers
}

fn is_noreturn_name(name: &str) -> bool {
    fn_lift::is_noreturn_symbol(name)
}

fn is_alloc_free_or_memop_name(name: &str) -> bool {
    let base = name.trim_start_matches('_');
    matches!(
        base,
        "malloc"
            | "calloc"
            | "realloc"
            | "free"
            | "aligned_alloc"
            | "posix_memalign"
            | "zcalloc"
            | "zcfree"
            | "memcpy"
            | "memmove"
            | "memset"
            | "memcmp"
            | "bzero"
            | "mmap"
            | "munmap"
            | "madvise"
            | "mremap"
    ) || name.contains("je_malloc")
        || name.contains("je_free")
        || name.contains("je_calloc")
        || name.contains("je_realloc")
        || name.contains("mallocx")
        || name.contains("dallocx")
        || name.contains("sdallocx")
}

/// Resolve a `TargetRef` to an index in `records` within the same `*Atoms.lean` suite.
pub struct SuiteSymbolTable {
    by_ident: BTreeMap<String, usize>,
    by_export: BTreeMap<String, usize>,
    by_debug_sym: BTreeMap<String, usize>,
}

impl SuiteSymbolTable {
    fn build(records: &[AtomCensusRecord], export_sym_map: &BTreeMap<String, String>) -> Self {
        let mut by_ident = BTreeMap::new();
        let mut by_debug_sym = BTreeMap::new();
        for (idx, rec) in records.iter().enumerate() {
            by_ident.entry(rec.ident.clone()).or_insert(idx);
            if let Some(sym) = strip_text_section_prefix(&rec.debug_name) {
                by_debug_sym.entry(sym.to_string()).or_insert(idx);
            }
        }
        let mut by_export = BTreeMap::new();
        for (sym, ident) in export_sym_map {
            if let Some(&idx) = by_ident.get(ident) {
                by_export.insert(sym.clone(), idx);
            }
        }
        SuiteSymbolTable {
            by_ident,
            by_export,
            by_debug_sym,
        }
    }

    fn resolve(&self, target: &TargetRef) -> Option<usize> {
        match target {
            TargetRef::Atom { id_expr, sec_off } => {
                if *sec_off != 0 {
                    return None;
                }
                let short = id_expr.rsplit('.').next().unwrap_or(id_expr);
                let ident = short.strip_suffix("AtomId").unwrap_or(short);
                self.by_ident.get(ident).copied()
            }
            TargetRef::Sym { name, .. } => self
                .by_export
                .get(name)
                .copied()
                .or_else(|| self.by_debug_sym.get(name).copied())
                .or_else(|| self.by_ident.get(name).copied()),
        }
    }
}

fn target_display_name(t: &TargetRef) -> &str {
    match t {
        TargetRef::Sym { name, .. } => name.as_str(),
        TargetRef::Atom { id_expr, .. } => {
            let short = id_expr.rsplit('.').next().unwrap_or(id_expr);
            short.strip_suffix("AtomId").unwrap_or(short)
        }
    }
}

/// Analyze a single `*Atoms.lean` suite from source text + `lean_dir` (for companion `.bin` files).
#[allow(dead_code)]
pub fn analyze_suite_str(
    suite: &str,
    src: &str,
    lean_dir: &Path,
) -> Result<(Vec<AtomCensusRecord>, SuiteSymbolTable)> {
    analyze_suite_str_with_dwarf(suite, src, lean_dir, None)
}

/// Analyze a single `*Atoms.lean` suite, optionally matching each atom against a pre-loaded
/// [`DwarfObject`] to record DWARF parameter-name and struct-lens availability.
pub fn analyze_suite_str_with_dwarf(
    suite: &str,
    src: &str,
    lean_dir: &Path,
    dwarf_obj: Option<&DwarfObject>,
) -> Result<(Vec<AtomCensusRecord>, SuiteSymbolTable)> {
    let parsed = parse_atoms_str(src)?;
    let data_atoms = parse_data_atoms_str(src)?;
    let export_offsets = parse_export_offsets(src);
    let rodata = RodataStore::from_parsed(&data_atoms, &export_offsets, lean_dir);
    let export_sym_map = parse_export_sym_map(src);
    let mut exports_by_ident: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (sym, ident) in &export_sym_map {
        exports_by_ident
            .entry(ident.clone())
            .or_default()
            .push(sym.clone());
    }
    let has_dwarf_data = dwarf_obj
        .is_some_and(|obj| !obj.functions.is_empty() || !obj.layouts.is_empty());
    let mut records = Vec::new();

    for atom in &parsed {
        let bytes = atom
            .load_bytes(lean_dir)
            .with_context(|| format!("loading bytes for {}::{}", suite, atom.ident))?;
        if bytes.is_empty() {
            continue;
        }
        let insns = bytes.len() / 4;

        let (has_dwarf_params, has_dwarf_struct_lens) = if let (true, Some(obj)) =
            (has_dwarf_data, dwarf_obj)
        {
            let mut cands: Vec<&str> = vec![&atom.debug_name, &atom.ident];
            if let Some(exps) = exports_by_ident.get(&atom.ident) {
                for sym in exps {
                    cands.push(sym.as_str());
                }
            }
            let h = dwarf_hints::hints_from_dwarf_object(obj, &cands, &[]);
            (!h.param_names.is_empty(), h.has_param_struct_lens())
        } else {
            (false, false)
        };

        let mut direct_calls = Vec::new();
        let mut tail_jumps = Vec::new();
        for r in &atom.relocs {
            if let Some(t) = &r.target {
                match r.kind {
                    RelocKind::Call26 => direct_calls.push(t.clone()),
                    RelocKind::Jump26 => tail_jumps.push(t.clone()),
                    _ => {}
                }
            }
        }

        match try_fn_lift(atom, &bytes, &rodata) {
            Ok(ir) => {
                let (bucket, monadic_kind, high_kind, monadic_high_kind, pure_blockers, has_ret) =
                    classify_lifted_ir(&atom.ident, &ir);
                records.push(AtomCensusRecord {
                    suite: suite.to_string(),
                    ident: atom.ident.clone(),
                    debug_name: atom.debug_name.clone(),
                    insns,
                    bucket,
                    monadic_kind,
                    high_kind,
                    monadic_high_kind,
                    has_dwarf_params,
                    has_dwarf_struct_lens,
                    pure_blockers,
                    lift_error: None,
                    lift_blockers: BTreeSet::new(),
                    direct_calls,
                    tail_jumps,
                    has_ret,
                });
            }
            Err(e) => {
                let err_str = e.to_string();
                let lift_blockers = collect_failed_lift_blockers(atom, &bytes, &err_str);
                records.push(AtomCensusRecord {
                    suite: suite.to_string(),
                    ident: atom.ident.clone(),
                    debug_name: atom.debug_name.clone(),
                    insns,
                    bucket: SectionABucket::FailedFnLift,
                    monadic_kind: None,
                    high_kind: None,
                    monadic_high_kind: None,
                    has_dwarf_params,
                    has_dwarf_struct_lens,
                    pure_blockers: Vec::new(),
                    lift_error: Some(shorten_err(&err_str)),
                    lift_blockers,
                    direct_calls,
                    tail_jumps,
                    has_ret: false,
                });
            }
        }
    }

    let sym_table = SuiteSymbolTable::build(&records, &export_sym_map);
    Ok((records, sym_table))
}

fn classify_caller(
    rec: &AtomCensusRecord,
    suite_records: &[AtomCensusRecord],
    sym_table: &SuiteSymbolTable,
) -> (CalleeClass, Vec<String>) {
    let mut callee_names = Vec::new();
    let mut all_targets: Vec<&TargetRef> = Vec::new();
    for t in &rec.direct_calls {
        all_targets.push(t);
    }
    for t in &rec.tail_jumps {
        all_targets.push(t);
    }

    let tail_only = rec.direct_calls.is_empty() && !rec.tail_jumps.is_empty();
    let mut any_noreturn = false;
    let mut any_ext_or_alloc = false;
    let mut any_complex = false;
    let mut all_pure = !all_targets.is_empty();
    let mut all_accepted_no_alloc = !all_targets.is_empty();

    let mut seen = BTreeSet::new();
    for t in all_targets {
        let name = target_display_name(t).to_string();
        if seen.insert(name.clone()) {
            callee_names.push(name.clone());
        }
        if is_noreturn_name(&name) {
            any_noreturn = true;
            all_pure = false;
            all_accepted_no_alloc = false;
            continue;
        }
        if is_alloc_free_or_memop_name(&name) {
            any_ext_or_alloc = true;
            all_pure = false;
            all_accepted_no_alloc = false;
            continue;
        }
        match sym_table.resolve(t) {
            None => {
                any_ext_or_alloc = true;
                all_pure = false;
                all_accepted_no_alloc = false;
            }
            Some(cidx) => {
                let callee = &suite_records[cidx];
                match callee.bucket {
                    SectionABucket::Accepted(ak) => {
                        if !callee.has_ret {
                            any_noreturn = true;
                            all_pure = false;
                            all_accepted_no_alloc = false;
                        } else if !ak.is_pure_zero_mem() {
                            all_pure = false;
                        }
                    }
                    _ => {
                        any_complex = true;
                        all_pure = false;
                        all_accepted_no_alloc = false;
                    }
                }
            }
        }
    }

    let cls = if tail_only {
        CalleeClass::TailOnly
    } else if all_pure {
        CalleeClass::PureScalarCallees
    } else if all_accepted_no_alloc {
        CalleeClass::RoOrRwCallees
    } else if any_noreturn {
        CalleeClass::NoreturnOrCallNoRet
    } else if any_ext_or_alloc {
        CalleeClass::ExternalOrAllocFree
    } else {
        let _ = any_complex;
        CalleeClass::ComplexOrUnliftedCallee
    };
    (cls, callee_names)
}

fn pct(part: usize, total: usize) -> f64 {
    if total == 0 {
        0.0
    } else {
        (part as f64) * 100.0 / (total as f64)
    }
}

/// Run the full deterministic census over `paths` and return the formatted Markdown report.
pub fn run_census(paths: &[PathBuf], detail: bool) -> Result<String> {
    let mut suite_data: Vec<(String, Vec<AtomCensusRecord>, SuiteSymbolTable)> = Vec::new();
    let mut suite_dwarf: BTreeMap<String, SuiteDwarfSummary> = BTreeMap::new();
    for path in paths {
        let suite = suite_label_for_path(path);
        let src = fs::read_to_string(path)
            .with_context(|| format!("failed to read `{}`", path.display()))?;
        let lean_dir = path.parent().unwrap_or_else(|| Path::new("."));
        let dwarf_sources = dwarf::discover_dwarf_sources(path);
        let dwarf_obj = if !dwarf_sources.is_empty() {
            let auto_refs: Vec<&Path> = dwarf_sources.iter().map(PathBuf::as_path).collect();
            let (obj, _warnings) =
                dwarf_hints::load_dwarf_object_from_sources(&[], &auto_refs)?;
            let (struct_layouts, lens_eligible_structs) =
                dwarf_hints::count_lens_eligible_structs(&obj);
            suite_dwarf.insert(
                suite.clone(),
                SuiteDwarfSummary {
                    source_count: dwarf_sources.len(),
                    struct_layouts,
                    lens_eligible_structs,
                },
            );
            Some(obj)
        } else {
            suite_dwarf.insert(suite.clone(), SuiteDwarfSummary::default());
            None
        };
        let (records, sym_table) =
            analyze_suite_str_with_dwarf(&suite, &src, lean_dir, dwarf_obj.as_ref())?;
        suite_data.push((suite, records, sym_table));
    }
    Ok(format_census_report_with_dwarf(&suite_data, &suite_dwarf, detail))
}

#[allow(dead_code)]
pub fn format_census_report(
    suite_data: &[(String, Vec<AtomCensusRecord>, SuiteSymbolTable)],
    detail: bool,
) -> String {
    format_census_report_with_dwarf(suite_data, &BTreeMap::new(), detail)
}

pub fn format_census_report_with_dwarf(
    suite_data: &[(String, Vec<AtomCensusRecord>, SuiteSymbolTable)],
    suite_dwarf: &BTreeMap<String, SuiteDwarfSummary>,
    detail: bool,
) -> String {
    let mut out = String::new();
    let total_atoms: usize = suite_data.iter().map(|(_, rs, _)| rs.len()).sum();
    let total_insns: usize = suite_data
        .iter()
        .flat_map(|(_, rs, _)| rs.iter())
        .map(|r| r.insns)
        .sum();

    writeln!(
        out,
        "# ARM64 Decompiler Census ({} suites, {} non-empty atoms, {} instructions)\n",
        suite_data.len(),
        total_atoms,
        total_insns
    )
    .unwrap();

    // Per-suite overview
    writeln!(out, "## Per-Suite Overview\n").unwrap();
    writeln!(
        out,
        "| Suite | Atoms | Insns | Accepted Atoms | Accepted Insns (%) | HighIR (`--emit-high`) Insns (%) | Lifted (`--mode fn`) Insns (%) |"
    )
    .unwrap();
    writeln!(
        out,
        "| --- | ---: | ---: | ---: | ---: | ---: | ---: |"
    )
    .unwrap();
    for (suite, rs, _) in suite_data {
        let s_atoms = rs.len();
        let s_insns: usize = rs.iter().map(|r| r.insns).sum();
        let mut acc = CountStat::default();
        let mut high = CountStat::default();
        let mut lifted_insns = 0usize;
        for r in rs {
            if matches!(r.bucket, SectionABucket::Accepted(_)) {
                acc.add(r.insns);
            }
            if r.is_unified_high_eligible() {
                high.add(r.insns);
            }
            if !matches!(r.bucket, SectionABucket::FailedFnLift) {
                lifted_insns += r.insns;
            }
        }
        writeln!(
            out,
            "| `{}` | {} | {} | {} ({:.1}%) | {} ({:.1}%) | {} ({:.1}%) | {} ({:.1}%) |",
            suite,
            s_atoms,
            s_insns,
            acc.atoms,
            pct(acc.atoms, s_atoms),
            acc.insns,
            pct(acc.insns, s_insns),
            high.insns,
            pct(high.insns, s_insns),
            lifted_insns,
            pct(lifted_insns, s_insns),
        )
        .unwrap();
    }
    writeln!(out).unwrap();

    // -------------------------------------------------------------------------
    // Section A: Blocker Census (Gates G0 & G2)
    // -------------------------------------------------------------------------
    writeln!(out, "## Section A: Blocker Census (Gates G0 & G2)\n").unwrap();

    let mut row_stats: BTreeMap<SectionARow, CountStat> = BTreeMap::new();
    let mut acc_sub_stats: BTreeMap<AcceptedKind, CountStat> = BTreeMap::new();
    let mut g2_atoms: Vec<&AtomCensusRecord> = Vec::new();

    for (_, rs, _) in suite_data {
        for r in rs {
            row_stats
                .entry(SectionARow::from_bucket(r.bucket))
                .or_default()
                .add(r.insns);
            if let SectionABucket::Accepted(ak) = r.bucket {
                acc_sub_stats.entry(ak).or_default().add(r.insns);
            }
            if matches!(r.bucket, SectionABucket::OnlyPairsSimdUndef) {
                g2_atoms.push(r);
            }
        }
    }

    writeln!(
        out,
        "| Bucket | Atoms | % Atoms | Insns | % Insns |"
    )
    .unwrap();
    writeln!(out, "| --- | ---: | ---: | ---: | ---: |").unwrap();
    for row in SectionARow::ALL {
        let st = row_stats.get(&row).cloned().unwrap_or_default();
        if row == SectionARow::OtherPureReject && st.atoms == 0 {
            continue;
        }
        writeln!(
            out,
            "| {} | {} | {:.1}% | {} | {:.1}% |",
            row.label(),
            st.atoms,
            pct(st.atoms, total_atoms),
            st.insns,
            pct(st.insns, total_insns),
        )
        .unwrap();
    }
    writeln!(
        out,
        "| **Total** | **{}** | **100.0%** | **{}** | **100.0%** |",
        total_atoms, total_insns
    )
    .unwrap();
    writeln!(out).unwrap();

    // Accepted breakdown
    let acc_total = row_stats
        .get(&SectionARow::Accepted)
        .cloned()
        .unwrap_or_default();
    writeln!(out, "### Accepted (`--emit-pure`) Breakdown\n").unwrap();
    writeln!(
        out,
        "| Sub-Bucket | Atoms | % Accepted Atoms | Insns | % Accepted Insns | % Total Insns |"
    )
    .unwrap();
    writeln!(out, "| --- | ---: | ---: | ---: | ---: | ---: |").unwrap();
    for ak in AcceptedKind::ALL {
        let st = acc_sub_stats.get(&ak).cloned().unwrap_or_default();
        writeln!(
            out,
            "| {} | {} | {:.1}% | {} | {:.1}% | {:.1}% |",
            ak.label(),
            st.atoms,
            pct(st.atoms, acc_total.atoms),
            st.insns,
            pct(st.insns, acc_total.insns),
            pct(st.insns, total_insns),
        )
        .unwrap();
    }
    writeln!(out).unwrap();

    // Monadic (`--emit-monadic`) & escaped-alloca coverage breakdown
    let mut monadic_stats: BTreeMap<MonadicKind, CountStat> = BTreeMap::new();
    let mut monadic_total = CountStat::default();
    for (_, rs, _) in suite_data {
        for r in rs {
            if let Some(mk) = r.monadic_kind {
                monadic_stats.entry(mk).or_default().add(r.insns);
                monadic_total.add(r.insns);
            }
        }
    }
    writeln!(
        out,
        "### Monadic Extraction (`--emit-monadic`) & Escaped-Alloca Coverage\n"
    )
    .unwrap();
    writeln!(
        out,
        "| Bucket | Atoms | % Total Atoms | Insns | % Total Insns |"
    )
    .unwrap();
    writeln!(out, "| --- | ---: | ---: | ---: | ---: |").unwrap();
    for mk in MonadicKind::ALL {
        let st = monadic_stats.get(&mk).cloned().unwrap_or_default();
        writeln!(
            out,
            "| {} | {} | {:.1}% | {} | {:.1}% |",
            mk.label(),
            st.atoms,
            pct(st.atoms, total_atoms),
            st.insns,
            pct(st.insns, total_insns),
        )
        .unwrap();
    }
    writeln!(
        out,
        "| **`extract_monadic` (Total)** | **{}** | **{:.1}%** | **{}** | **{:.1}%** |",
        monadic_total.atoms,
        pct(monadic_total.atoms, total_atoms),
        monadic_total.insns,
        pct(monadic_total.insns, total_insns),
    )
    .unwrap();
    writeln!(out).unwrap();

    // HighIR (`--emit-high`) eligibility breakdown: Pure/State + Unified Monadic HighIR
    let mut high_stats: BTreeMap<HighKind, CountStat> = BTreeMap::new();
    let mut high_pure_total = CountStat::default();
    let mut monadic_high_fallback_stats: BTreeMap<HighKind, CountStat> = BTreeMap::new();
    let mut monadic_high_fallback_total = CountStat::default();
    let mut monadic_high_all_total = CountStat::default();
    let mut unified_high_total = CountStat::default();
    let mut lifted_total = CountStat::default();
    for (_, rs, _) in suite_data {
        for r in rs {
            if !matches!(r.bucket, SectionABucket::FailedFnLift) {
                lifted_total.add(r.insns);
            }
            if let Some(hk) = r.high_kind {
                high_stats.entry(hk).or_default().add(r.insns);
                high_pure_total.add(r.insns);
            }
            if let Some(mhk) = r.monadic_high_kind {
                monadic_high_all_total.add(r.insns);
                if r.high_kind.is_none() {
                    monadic_high_fallback_stats
                        .entry(mhk)
                        .or_default()
                        .add(r.insns);
                    monadic_high_fallback_total.add(r.insns);
                }
            }
            if r.is_unified_high_eligible() {
                unified_high_total.add(r.insns);
            }
        }
    }
    writeln!(out, "### HighIR Eligibility (`--emit-high`)\n").unwrap();
    writeln!(
        out,
        "| Bucket | Atoms | % Total Atoms | Insns | % Total Insns |"
    )
    .unwrap();
    writeln!(out, "| --- | ---: | ---: | ---: | ---: |").unwrap();
    for hk in HighKind::ALL {
        let st = high_stats.get(&hk).cloned().unwrap_or_default();
        writeln!(
            out,
            "| {} | {} | {:.1}% | {} | {:.1}% |",
            hk.label(),
            st.atoms,
            pct(st.atoms, total_atoms),
            st.insns,
            pct(st.insns, total_insns),
        )
        .unwrap();
    }
    writeln!(
        out,
        "| **`emit_high` Pure/State (Subtotal)** | **{}** | **{:.1}%** | **{}** | **{:.1}%** |",
        high_pure_total.atoms,
        pct(high_pure_total.atoms, total_atoms),
        high_pure_total.insns,
        pct(high_pure_total.insns, total_insns),
    )
    .unwrap();
    for (hk, label) in [
        (
            HighKind::Acyclic,
            "`high_monadic_acyclic` (unified `--emit-high` monadic fallback, acyclic)",
        ),
        (
            HighKind::Cyclic,
            "`high_monadic_cyclic` (unified `--emit-high` monadic fallback, cyclic / `whileStepM`)",
        ),
    ] {
        let st = monadic_high_fallback_stats
            .get(&hk)
            .cloned()
            .unwrap_or_default();
        writeln!(
            out,
            "| {} | {} | {:.1}% | {} | {:.1}% |",
            label,
            st.atoms,
            pct(st.atoms, total_atoms),
            st.insns,
            pct(st.insns, total_insns),
        )
        .unwrap();
    }
    writeln!(
        out,
        "| **`emit_high` Unified Monadic (`can_emit_monadic_high`)** | **{}** | **{:.1}%** | **{}** | **{:.1}%** |",
        monadic_high_all_total.atoms,
        pct(monadic_high_all_total.atoms, total_atoms),
        monadic_high_all_total.insns,
        pct(monadic_high_all_total.insns, total_insns),
    )
    .unwrap();
    writeln!(
        out,
        "| **`emit_high` Unified (Total)** | **{}** | **{:.1}%** | **{}** | **{:.1}%** |",
        unified_high_total.atoms,
        pct(unified_high_total.atoms, total_atoms),
        unified_high_total.insns,
        pct(unified_high_total.insns, total_insns),
    )
    .unwrap();
    writeln!(
        out,
        "\nUnified `--emit-high` covers **{}/{} ({:.1}%)** of all lifted `--mode fn` atoms (**{}** pure/state + **{}** monadic fallback; **{}** total `can_emit_monadic_high`-eligible).\n",
        unified_high_total.atoms,
        lifted_total.atoms,
        pct(unified_high_total.atoms, lifted_total.atoms),
        high_pure_total.atoms,
        monadic_high_fallback_total.atoms,
        monadic_high_all_total.atoms,
    )
    .unwrap();

    // DWARF hint & struct-lens availability (`--emit-lenses`)
    let any_dwarf_sources = suite_dwarf.values().any(|s| s.source_count > 0);
    let any_dwarf_hits = suite_data
        .iter()
        .flat_map(|(_, rs, _)| rs.iter())
        .any(|r| r.has_dwarf_params || r.has_dwarf_struct_lens);
    writeln!(
        out,
        "### DWARF Hint & Struct-Lens Availability (`--emit-lenses`)\n"
    )
    .unwrap();
    if any_dwarf_sources || any_dwarf_hits {
        writeln!(
            out,
            "| Suite | DWARF Sources | Lens-Eligible Structs | Atoms w/ DWARF Params | Insns w/ DWARF Params | Atoms w/ Struct Lenses | Insns w/ Struct Lenses |"
        )
        .unwrap();
        writeln!(
            out,
            "| --- | ---: | ---: | ---: | ---: | ---: | ---: |"
        )
        .unwrap();
        let mut tot_sources = 0usize;
        let mut tot_lens_structs = 0usize;
        let mut tot_param_stat = CountStat::default();
        let mut tot_lens_stat = CountStat::default();
        for (suite, rs, _) in suite_data {
            let dw = suite_dwarf.get(suite).cloned().unwrap_or_default();
            let mut param_stat = CountStat::default();
            let mut lens_stat = CountStat::default();
            for r in rs {
                if r.has_dwarf_params {
                    param_stat.add(r.insns);
                }
                if r.has_dwarf_struct_lens {
                    lens_stat.add(r.insns);
                }
            }
            tot_sources += dw.source_count;
            tot_lens_structs += dw.lens_eligible_structs;
            tot_param_stat.atoms += param_stat.atoms;
            tot_param_stat.insns += param_stat.insns;
            tot_lens_stat.atoms += lens_stat.atoms;
            tot_lens_stat.insns += lens_stat.insns;
            writeln!(
                out,
                "| `{}` | {} | {} | {} ({:.1}%) | {} | {} ({:.1}%) | {} |",
                suite,
                dw.source_count,
                dw.lens_eligible_structs,
                param_stat.atoms,
                pct(param_stat.atoms, rs.len()),
                param_stat.insns,
                lens_stat.atoms,
                pct(lens_stat.atoms, rs.len()),
                lens_stat.insns,
            )
            .unwrap();
        }
        writeln!(
            out,
            "| **Total** | **{}** | **{}** | **{} ({:.1}%)** | **{}** | **{} ({:.1}%)** | **{}** |",
            tot_sources,
            tot_lens_structs,
            tot_param_stat.atoms,
            pct(tot_param_stat.atoms, total_atoms),
            tot_param_stat.insns,
            tot_lens_stat.atoms,
            pct(tot_lens_stat.atoms, total_atoms),
            tot_lens_stat.insns,
        )
        .unwrap();
        writeln!(out).unwrap();
    } else {
        writeln!(
            out,
            "No DWARF sources discovered alongside the analyzed `*Atoms.lean` suites (0 atoms with DWARF parameter names or `--emit-lenses` struct hints).\n"
        )
        .unwrap();
    }

    if detail {
        g2_atoms.sort_by(|a, b| {
            b.insns
                .cmp(&a.insns)
                .then_with(|| a.suite.cmp(&b.suite))
                .then_with(|| a.ident.cmp(&b.ident))
        });
        writeln!(
            out,
            "### Gate G2 Target List: ONLY pairs/SIMD/undef ({} atoms, {} insns)\n",
            g2_atoms.len(),
            g2_atoms.iter().map(|r| r.insns).sum::<usize>()
        )
        .unwrap();
        writeln!(out, "| Suite | Atom | Insns | Blockers |").unwrap();
        writeln!(out, "| --- | --- | ---: | --- |").unwrap();
        for r in &g2_atoms {
            writeln!(
                out,
                "| `{}` | `{}` | {} | `{}` |",
                r.suite,
                r.ident,
                r.insns,
                r.pure_blockers.join(", ")
            )
            .unwrap();
        }
        writeln!(out).unwrap();
    }

    // -------------------------------------------------------------------------
    // Section B: Failed-Lift Sub-Census (Gate G6)
    // -------------------------------------------------------------------------
    writeln!(out, "## Section B: Failed-Lift Sub-Census (Gate G6)\n").unwrap();

    let mut failed_total = CountStat::default();
    let mut single_blocker_stats: BTreeMap<LiftBlocker, CountStat> = BTreeMap::new();
    let mut overall_blocker_stats: BTreeMap<LiftBlocker, CountStat> = BTreeMap::new();
    let mut multi_blocker_stat = CountStat::default();

    for (_, rs, _) in suite_data {
        for r in rs {
            if !matches!(r.bucket, SectionABucket::FailedFnLift) {
                continue;
            }
            failed_total.add(r.insns);
            for &b in &r.lift_blockers {
                overall_blocker_stats.entry(b).or_default().add(r.insns);
            }
            if r.lift_blockers.len() == 1 {
                let b = *r.lift_blockers.iter().next().unwrap();
                single_blocker_stats.entry(b).or_default().add(r.insns);
            } else {
                multi_blocker_stat.add(r.insns);
            }
        }
    }

    writeln!(
        out,
        "Total failed `--mode fn` lift: **{} atoms ({} insns, {:.1}% of total)**; single-blocker: **{} atoms ({} insns)**; multi-blocker: **{} atoms ({} insns)**.\n",
        failed_total.atoms,
        failed_total.insns,
        pct(failed_total.insns, total_insns),
        failed_total.atoms.saturating_sub(multi_blocker_stat.atoms),
        failed_total.insns.saturating_sub(multi_blocker_stat.insns),
        multi_blocker_stat.atoms,
        multi_blocker_stat.insns,
    )
    .unwrap();

    // Table B1: Single-blocker ranking by instructions freed
    let mut single_ranked: Vec<(LiftBlocker, CountStat)> = single_blocker_stats.into_iter().collect();
    single_ranked.sort_by(|a, b| {
        b.1.insns
            .cmp(&a.1.insns)
            .then_with(|| b.1.atoms.cmp(&a.1.atoms))
            .then_with(|| a.0.cmp(&b.0))
    });
    writeln!(
        out,
        "### Table B1: Single-Blocker Ranking by Instructions Freed\n"
    )
    .unwrap();
    writeln!(
        out,
        "| Rank | Blocker | Atoms Freed | Insns Freed | % Failed Insns | % Total Insns |"
    )
    .unwrap();
    writeln!(out, "| ---: | --- | ---: | ---: | ---: | ---: |").unwrap();
    for (idx, (b, st)) in single_ranked.iter().enumerate() {
        writeln!(
            out,
            "| {} | {} | {} | {} | {:.1}% | {:.1}% |",
            idx + 1,
            b.label(),
            st.atoms,
            st.insns,
            pct(st.insns, failed_total.insns),
            pct(st.insns, total_insns),
        )
        .unwrap();
    }
    writeln!(out).unwrap();

    // Table B2: Overall blocker frequency
    let mut overall_ranked: Vec<(LiftBlocker, CountStat)> =
        overall_blocker_stats.into_iter().collect();
    overall_ranked.sort_by(|a, b| {
        b.1.insns
            .cmp(&a.1.insns)
            .then_with(|| b.1.atoms.cmp(&a.1.atoms))
            .then_with(|| a.0.cmp(&b.0))
    });
    writeln!(
        out,
        "### Table B2: Overall Blocker Frequency (Non-Exclusive Across Failed-Lift Atoms)\n"
    )
    .unwrap();
    writeln!(
        out,
        "| Blocker | Atoms Mentioning | Insns Mentioning | % Failed Insns | % Total Insns |"
    )
    .unwrap();
    writeln!(out, "| --- | ---: | ---: | ---: | ---: |").unwrap();
    for (b, st) in &overall_ranked {
        writeln!(
            out,
            "| {} | {} | {} | {:.1}% | {:.1}% |",
            b.label(),
            st.atoms,
            st.insns,
            pct(st.insns, failed_total.insns),
            pct(st.insns, total_insns),
        )
        .unwrap();
    }
    writeln!(out).unwrap();

    if detail {
        for (title, target_blocker) in [
            ("Other", LiftBlocker::Other),
            ("Escaped-alloca / frame", LiftBlocker::EscapedAllocaOrFrame),
        ] {
            let mut samples: Vec<(&AtomCensusRecord, &str)> = Vec::new();
            for (_, rs, _) in suite_data {
                for r in rs {
                    if matches!(r.bucket, SectionABucket::FailedFnLift)
                        && r.lift_blockers.contains(&target_blocker)
                    {
                        let err = r.lift_error.as_deref().unwrap_or("<unknown>");
                        samples.push((r, err));
                    }
                }
            }
            samples.sort_by(|a, b| {
                b.0.insns
                    .cmp(&a.0.insns)
                    .then_with(|| a.0.suite.cmp(&b.0.suite))
                    .then_with(|| a.0.ident.cmp(&b.0.ident))
            });
            if !samples.is_empty() {
                writeln!(
                    out,
                    "### Sample `{}` Failed-Lift Atoms (top {} of {})\n",
                    title,
                    samples.len().min(30),
                    samples.len()
                )
                .unwrap();
                writeln!(out, "| Suite | Atom | Insns | First `fn_lift` Error |").unwrap();
                writeln!(out, "| --- | --- | ---: | --- |").unwrap();
                for (r, err) in samples.iter().take(30) {
                    writeln!(
                        out,
                        "| `{}` | `{}` | {} | `{}` |",
                        r.suite,
                        r.ident,
                        r.insns,
                        err.replace('|', "\\|")
                    )
                    .unwrap();
                }
                writeln!(out).unwrap();
            }
        }
    }

    // -------------------------------------------------------------------------
    // Section C: Callee Census (Gate G4 Pre-Classification)
    // -------------------------------------------------------------------------
    writeln!(out, "## Section C: Callee Census (Gate G4 Pre-Classification)\n").unwrap();

    let mut c_total = CountStat::default();
    let mut c_stats: BTreeMap<CalleeClass, CountStat> = BTreeMap::new();
    let mut top_pure_or_rorw: Vec<(&AtomCensusRecord, CalleeClass, Vec<String>)> = Vec::new();

    for (_, rs, sym_table) in suite_data {
        for r in rs {
            if !matches!(
                r.bucket,
                SectionABucket::OnlyCallOrJump26 | SectionABucket::Call26PlusPairsSimdUndef
            ) {
                continue;
            }
            c_total.add(r.insns);
            let (cls, callees) = classify_caller(r, rs, sym_table);
            c_stats.entry(cls).or_default().add(r.insns);
            if matches!(
                cls,
                CalleeClass::PureScalarCallees | CalleeClass::RoOrRwCallees
            ) {
                top_pure_or_rorw.push((r, cls, callees));
            }
        }
    }

    writeln!(
        out,
        "Scope: `ONLY .call26/.jump26` + `.call26 + pairs/SIMD/undef` (**{} atoms, {} insns, {:.1}% of total**).\n",
        c_total.atoms,
        c_total.insns,
        pct(c_total.insns, total_insns)
    )
    .unwrap();
    writeln!(
        out,
        "| Callee Class | Atoms | % Scope Atoms | Insns | % Scope Insns | % Total Insns |"
    )
    .unwrap();
    writeln!(out, "| --- | ---: | ---: | ---: | ---: | ---: |").unwrap();
    for cls in CalleeClass::ALL {
        let st = c_stats.get(&cls).cloned().unwrap_or_default();
        writeln!(
            out,
            "| {} | {} | {:.1}% | {} | {:.1}% | {:.1}% |",
            cls.label(),
            st.atoms,
            pct(st.atoms, c_total.atoms),
            st.insns,
            pct(st.insns, c_total.insns),
            pct(st.insns, total_insns),
        )
        .unwrap();
    }
    writeln!(
        out,
        "| **Total Scope** | **{}** | **100.0%** | **{}** | **100.0%** | **{:.1}%** |",
        c_total.atoms,
        c_total.insns,
        pct(c_total.insns, total_insns)
    )
    .unwrap();
    writeln!(out).unwrap();

    top_pure_or_rorw.sort_by(|a, b| {
        b.0.insns
            .cmp(&a.0.insns)
            .then_with(|| a.0.suite.cmp(&b.0.suite))
            .then_with(|| a.0.ident.cmp(&b.0.ident))
    });
    let show_limit = if detail { top_pure_or_rorw.len() } else { 25 };
    writeln!(
        out,
        "### Top Callers with Pure / RO / RW Callees (showing {} of {})\n",
        top_pure_or_rorw.len().min(show_limit),
        top_pure_or_rorw.len()
    )
    .unwrap();
    writeln!(out, "| Suite | Caller | Insns | Class | Callees |").unwrap();
    writeln!(out, "| --- | --- | ---: | --- | --- |").unwrap();
    for (r, cls, callees) in top_pure_or_rorw.iter().take(show_limit) {
        let cls_short = match cls {
            CalleeClass::PureScalarCallees => "pure-scalar",
            CalleeClass::RoOrRwCallees => "ro-or-rw",
            _ => "other",
        };
        writeln!(
            out,
            "| `{}` | `{}` | {} | `{}` | `{}` |",
            r.suite,
            r.ident,
            r.insns,
            cls_short,
            callees.join(", ")
        )
        .unwrap();
    }

    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fmt_words(words: &[u32]) -> String {
        let mut bs = Vec::with_capacity(words.len() * 4);
        for &w in words {
            bs.extend_from_slice(&w.to_le_bytes());
        }
        bs.into_iter()
            .map(|b| format!("0x{:02x}#8", b))
            .collect::<Vec<_>>()
            .join(", ")
    }

    #[test]
    fn census_classifies_pure_pair_call_and_failed_lift_deterministically() {
        // 1. `pure_add`: add x0, x0, x1; ret  -> Accepted(AcyclicPure)
        let pure_words = [0x8b010000u32, 0xd65f03c0];
        // 2. `pair_load`: ldp x8, x9, [x0]; add x0, x8, x9; ret -> Accepted(AcyclicRo)
        let pair_words = [0xa9402408u32, 0x8b090100, 0xd65f03c0];
        // 3. `call_pure`: stp x29, x30, [sp, #-16]!; bl #0 (.call26 -> pure_add); ldp x29, x30, [sp], #16; ret
        //    -> OnlyCallOrJump26, and in Section C: PureScalarCallees!
        let call_words = [0xa9bf7bfdu32, 0x94000000, 0xa8c17bfd, 0xd65f03c0];
        // 4. `atomic_fail`: ldxp x0, x1, [x2]; ret -> FailedFnLift with single blocker Atomics
        let atomic_words = [0xc87f0440u32, 0xd65f03c0];
        // 5. `empty_stub`: 0 bytes -> skipped
        let atoms_src = format!(
            r#"
namespace Synth
@[expose] def pure_addAtom : AtomSep.ObjLink.CodeAtom := {{
  debugName := ".text.pure_add",
  bytes := [{}],
  relocs := []
}}
@[expose] def pair_loadAtom : AtomSep.ObjLink.CodeAtom := {{
  debugName := ".text.pair_load",
  bytes := [{}],
  relocs := []
}}
@[expose] def call_pureAtom : AtomSep.ObjLink.CodeAtom := {{
  debugName := ".text.call_pure",
  bytes := [{}],
  relocs := [
    {{ offset := 4, kind := .call26, target := .sym "pure_add" false, addend := 0 }}
  ]
}}
@[expose] def atomic_failAtom : AtomSep.ObjLink.CodeAtom := {{
  debugName := ".text.atomic_fail",
  bytes := [{}],
  relocs := []
}}
@[expose] def empty_stubAtom : AtomSep.ObjLink.CodeAtom := {{
  debugName := ".text.empty_stub",
  bytes := [],
  relocs := []
}}
@[expose] def pure_addExport : AtomSep.ObjLink.ExportDef :=
  {{ name := "pure_add", atom := pure_addAtomId, offset := 0, weak := false }}
"#,
            fmt_words(&pure_words),
            fmt_words(&pair_words),
            fmt_words(&call_words),
            fmt_words(&atomic_words),
        );

        let (records, sym_table) =
            analyze_suite_str("synth", &atoms_src, Path::new(".")).unwrap();
        assert_eq!(records.len(), 4, "empty_stub must be skipped");

        assert_eq!(
            records[0].bucket,
            SectionABucket::Accepted(AcceptedKind::AcyclicPure)
        );
        assert_eq!(
            records[1].bucket,
            SectionABucket::Accepted(AcceptedKind::AcyclicRo)
        );
        assert!(records[1].pure_blockers.is_empty());
        assert_eq!(records[2].bucket, SectionABucket::OnlyCallOrJump26);
        assert_eq!(records[3].bucket, SectionABucket::FailedFnLift);
        assert_eq!(
            records[3].lift_blockers,
            BTreeSet::from([LiftBlocker::Atomics])
        );

        let (cls, callees) = classify_caller(&records[2], &records, &sym_table);
        assert_eq!(cls, CalleeClass::PureScalarCallees);
        assert_eq!(callees, vec!["pure_add".to_string()]);

        let report1 = format_census_report(&[("synth".to_string(), records.clone(), sym_table)], true);
        assert!(report1.contains("Section A: Blocker Census"));
        assert!(report1.contains("Section B: Failed-Lift Sub-Census"));
        assert!(report1.contains("Section C: Callee Census"));
        assert!(report1.contains("`call_pure`"));
    }

    #[test]
    fn census_classifies_tail_external_ro_and_single_vs_multi_lift_blockers() {
        // 1. `ro_load`: ldr x0, [x0]; ret -> Accepted(AcyclicRo)
        let ro_words = [0xf9400000u32, 0xd65f03c0];
        // 2. `tail_wrap`: b #0 (.jump26 -> ro_load) -> OnlyCallOrJump26, Section C: TailOnly
        let tail_words = [0x14000000u32];
        // 3. `call_ro`: stp x29, x30, [sp, #-16]!; bl #0 (.call26 -> .atom ro_loadAtomId 0); ldp x29, x30, [sp], #16; ret
        //    -> OnlyCallOrJump26, Section C: RoOrRwCallees
        let call_ro_words = [0xa9bf7bfdu32, 0x94000000, 0xa8c17bfd, 0xd65f03c0];
        // 4. `call_ext`: stp x29, x30, [sp, #-16]!; bl #0 (.call26 -> sym "malloc"); ldp x29, x30, [sp], #16; ret
        //    -> OnlyCallOrJump26, Section C: ExternalOrAllocFree
        let call_ext_words = [0xa9bf7bfdu32, 0x94000000, 0xa8c17bfd, 0xd65f03c0];
        // 5. `multi_fail`: svc #0; ldxp x0, x1, [x2]; ret -> FailedFnLift with {Atomics, SvcMrsMsr}
        let multi_fail_words = [0xd4000001u32, 0xc87f0440, 0xd65f03c0];

        let atoms_src = format!(
            r#"
namespace Synth2
@[expose] def ro_loadAtom : AtomSep.ObjLink.CodeAtom := {{
  debugName := ".text.ro_load",
  bytes := [{}],
  relocs := []
}}
@[expose] def tail_wrapAtom : AtomSep.ObjLink.CodeAtom := {{
  debugName := ".text.tail_wrap",
  bytes := [{}],
  relocs := [
    {{ offset := 0, kind := .jump26, target := .sym "ro_load" false, addend := 0 }}
  ]
}}
@[expose] def call_roAtom : AtomSep.ObjLink.CodeAtom := {{
  debugName := ".text.call_ro",
  bytes := [{}],
  relocs := [
    {{ offset := 4, kind := .call26, target := .atom ro_loadAtomId 0, addend := 0 }}
  ]
}}
@[expose] def call_extAtom : AtomSep.ObjLink.CodeAtom := {{
  debugName := ".text.call_ext",
  bytes := [{}],
  relocs := [
    {{ offset := 4, kind := .call26, target := .sym "malloc" false, addend := 0 }}
  ]
}}
@[expose] def multi_failAtom : AtomSep.ObjLink.CodeAtom := {{
  debugName := ".text.multi_fail",
  bytes := [{}],
  relocs := []
}}
"#,
            fmt_words(&ro_words),
            fmt_words(&tail_words),
            fmt_words(&call_ro_words),
            fmt_words(&call_ext_words),
            fmt_words(&multi_fail_words),
        );

        let (records, sym_table) =
            analyze_suite_str("synth2", &atoms_src, Path::new(".")).unwrap();
        assert_eq!(records.len(), 5);
        assert_eq!(
            records[0].bucket,
            SectionABucket::Accepted(AcceptedKind::AcyclicRo)
        );
        assert_eq!(
            classify_caller(&records[1], &records, &sym_table).0,
            CalleeClass::TailOnly
        );
        assert_eq!(
            classify_caller(&records[2], &records, &sym_table).0,
            CalleeClass::RoOrRwCallees
        );
        assert_eq!(
            classify_caller(&records[3], &records, &sym_table).0,
            CalleeClass::ExternalOrAllocFree
        );
        assert_eq!(records[4].bucket, SectionABucket::FailedFnLift);
        assert_eq!(
            records[4].lift_blockers,
            BTreeSet::from([LiftBlocker::Atomics, LiftBlocker::SvcMrsMsr])
        );
    }

    #[test]
    fn census_detects_call_site_escaped_stack_alloca_and_clobbered_arg_prefix() {
        // 1. `callee_ok`: add x0, x0, x1; ret -> Accepted(AcyclicPure)
        let callee_words = [0x8b01_0000u32, 0xd65f_03c0];
        // 2. `call_alloca`:
        //    stp x29, x30, [sp, #-32]!
        //    add x0, sp, #16
        //    bl #0 (.call26 -> callee_ok)
        //    ldp x29, x30, [sp], #32
        //    ret
        //    Must be classified as `Call26PlusAllocaAddr` (not `OnlyCallOrJump26`).
        let call_alloca_words = [
            0xa9be_7bfdu32,
            0x9100_43e0,
            0x9400_0000,
            0xa8c2_7bfd,
            0xd65f_03c0,
        ];
        // 3. `two_calls_alloca`:
        //    stp x29, x30, [sp, #-32]!
        //    bl #0 (.call26 -> first_fn)   // clobbers x1..x7 to Undef, returns x0
        //    add x1, sp, #16               // now x0, x1 are defined; x2..x7 remain Undef
        //    bl #0 (.call26 -> second_fn)  // inferred arg_count == 2 -> detects alloca in x1
        //    ldp x29, x30, [sp], #32
        //    ret
        let two_calls_alloca_words = [
            0xa9be_7bfdu32,
            0x9400_0000,
            0x9100_43e1,
            0x9400_0000,
            0xa8c2_7bfd,
            0xd65f_03c0,
        ];

        let atoms_src = format!(
            r#"
namespace SynthCallAlloca
@[expose] def callee_okAtom : AtomSep.ObjLink.CodeAtom := {{
  debugName := ".text.callee_ok",
  bytes := [{}],
  relocs := []
}}
@[expose] def call_allocaAtom : AtomSep.ObjLink.CodeAtom := {{
  debugName := ".text.call_alloca",
  bytes := [{}],
  relocs := [
    {{ offset := 8, kind := .call26, target := .sym "callee_ok" false, addend := 0 }}
  ]
}}
@[expose] def two_calls_allocaAtom : AtomSep.ObjLink.CodeAtom := {{
  debugName := ".text.two_calls_alloca",
  bytes := [{}],
  relocs := [
    {{ offset := 4, kind := .call26, target := .sym "first_fn" false, addend := 0 }},
    {{ offset := 12, kind := .call26, target := .sym "second_fn" false, addend := 0 }}
  ]
}}
"#,
            fmt_words(&callee_words),
            fmt_words(&call_alloca_words),
            fmt_words(&two_calls_alloca_words),
        );

        let (records, _) = analyze_suite_str("synth_alloca", &atoms_src, Path::new(".")).unwrap();
        assert_eq!(records.len(), 3);
        assert_eq!(
            records[1].bucket,
            SectionABucket::Call26PlusAllocaAddr,
            "passing `add x0, sp, #16` to `.call26` must classify as Call26PlusAllocaAddr, got {:?} (err={:?})",
            records[1].bucket,
            records[1].lift_error,
        );
        assert!(records[1].pure_blockers.contains(&"allocaAddr".to_string()));
        assert_eq!(
            records[2].bucket,
            SectionABucket::Call26PlusAllocaAddr,
            "multi-call with clobbered x2..x7 and `add x1, sp, #16` must lift as Call26PlusAllocaAddr, got {:?} (err={:?})",
            records[2].bucket,
            records[2].lift_error,
        );
    }

    #[test]
    fn census_blocker_classifier_matches_simd_movi_ldp_stp_and_single_struct_ld1() {
        // 1. `SimdImmShift` cmode/o2 matching `eval_simd_movi_imm`:
        //    - Supported: MOVI v0.16b, #0 (opcode=0x1c, cmode=0b1110, o2=0)
        assert_eq!(classify_raw_word_blocker(0x4f00_e400, 0, false), None);
        //    - Supported: MOVI v0.8b, #0x42 (immb != 0, opcode=0x1c, cmode=0b1110, o2=0)
        assert_eq!(classify_raw_word_blocker(0x0f02_e440, 0, false), None);
        //    - Supported: MOVI v0.4s, #1, lsl #8 (op=0, opcode=0x04, cmode=0b0010, o2=0)
        assert_eq!(classify_raw_word_blocker(0x4f00_2420, 0, false), None);
        //    - Supported: ORR v0.2s, #0, lsl #24 (op=0, opcode=0x0e, cmode=0b0111, o2=0)
        assert_eq!(classify_raw_word_blocker(0x0f00_7400, 0, false), None);
        //    - Supported: FMOV v0.2s, #2.0 (op=0, opcode=0x1e, cmode=0b1111, o2=0)
        assert_eq!(classify_raw_word_blocker(0x0f00_f400, 0, false), None);
        //    - Unsupported: architecturally undefined q=0, op=1, cmode=0b1111, o2=0
        assert_eq!(
            classify_raw_word_blocker(0x2f00_f400, 0, false),
            Some(LiftBlocker::FpScalarVector)
        );
        //    - Unsupported: opcode=0x1d (cmode=0b1110, o2=1)
        assert_eq!(
            classify_raw_word_blocker(0x0f00_ec00, 0, false),
            Some(LiftBlocker::FpScalarVector)
        );

        // 2. `Ldp`/`Stp` variants: W7-3 unlocks LDPSW and non-SP Pre/PostIndex LDP/STP, while
        //    non-prologue/epilogue SP writeback (`STP x0, x1, [sp], #16`) remains blocked:
        //    - Supported: LDPSW x0, x1, [x2]
        assert_eq!(classify_raw_word_blocker(0x6940_0440, 0, false), None);
        //    - Supported: LDP x0, x1, [x2, #16]! (non-SP PreIndex)
        assert_eq!(classify_raw_word_blocker(0xa9c1_0440, 0, false), None);
        //    - Supported: LDP x0, x1, [x2], #16 (non-SP PostIndex)
        assert_eq!(classify_raw_word_blocker(0xa8c1_0440, 0, false), None);
        //    - Supported: STP x0, x1, [x2, #-16]! (non-SP PreIndex)
        assert_eq!(classify_raw_word_blocker(0xa9bf_0440, 0, false), None);
        //    - Unsupported: STP x0, x1, [sp], #16 (PostIndex SP)
        assert_eq!(
            classify_raw_word_blocker(0xa881_07e0, 0, false),
            Some(LiftBlocker::EscapedAllocaOrFrame)
        );
        //    - Supported: STP x29, x30, [sp, #-16]! and LDP x29, x30, [sp], #16
        assert_eq!(classify_raw_word_blocker(0xa9bf_7bfd, 0, false), None);
        assert_eq!(classify_raw_word_blocker(0xa8c1_7bfd, 0, false), None);

        //    - Both `LDPSW` and logical shifted-register ROR (`orr x0, x0, x1, ror #3`) are now
        //      supported, so both atoms lift cleanly and are accepted by `VDec.Extract`.
        let ldpsw_and_ror = [0x6940_0440u32, 0x8ac1_0c00, 0xd65f_03c0];
        let atoms_src = format!(
            r#"
namespace SynthLdpSw
@[expose] def ldpsw_rorAtom : AtomSep.ObjLink.CodeAtom := {{
  debugName := ".text.ldpsw_ror",
  bytes := [{}],
  relocs := []
}}
@[expose] def pure_logical_rorAtom : AtomSep.ObjLink.CodeAtom := {{
  debugName := ".text.pure_logical_ror",
  bytes := [{}],
  relocs := []
}}
"#,
            fmt_words(&ldpsw_and_ror),
            fmt_words(&[0x8ac1_0c00u32, 0x4ac1_0c00, 0xd65f_03c0]),
        );
        let (records, _) = analyze_suite_str("synth_ldpsw", &atoms_src, Path::new(".")).unwrap();
        assert!(matches!(records[0].bucket, SectionABucket::Accepted(_)));
        assert!(records[0].lift_blockers.is_empty());
        assert!(matches!(records[1].bucket, SectionABucket::Accepted(_)));
        assert!(records[1].lift_blockers.is_empty());

        // 3. AdvSIMD single-structure `LD1`/`ST1` (`0x0d...` / `0x4d...`) must classify as FpScalarVector.
        assert_eq!(
            classify_undecoded_word(0x0d40_0000),
            LiftBlocker::FpScalarVector
        );
        assert_eq!(
            classify_undecoded_word(0x4d40_0000),
            LiftBlocker::FpScalarVector
        );
        assert_eq!(
            classify_undecoded_word(0x0d00_0000),
            LiftBlocker::FpScalarVector
        );
    }

    #[test]
    fn census_reports_monadic_pure_alloca_only_and_with_calls_buckets() {
        // 1. Pure scalar function: `add x0, x0, x1; ret`
        let pure_words = [0x8b01_0000u32, 0xd65f_03c0];
        // 2. Call-free escaped-alloca function:
        //    sub sp, sp, #32
        //    add x1, sp, #16      (escaped alloca pointer!)
        //    str x0, [x1]
        //    ldr x0, [x1]
        //    add sp, sp, #32
        //    ret
        let alloca_only_words = [
            0xd100_83ffu32, // sub sp, sp, #32
            0x9100_43e1,    // add x1, sp, #16
            0xf900_0020,    // str x0, [x1]
            0xf940_0020,    // ldr x0, [x1]
            0x9100_83ff,    // add sp, sp, #32
            0xd65f_03c0,    // ret
        ];
        // 3. Caller with escaped alloca + BL:
        //    sub sp, sp, #32
        //    stp x29, x30, [sp, #16]
        //    add x0, sp, #0
        //    bl callee
        //    ldp x29, x30, [sp, #16]
        //    add sp, sp, #32
        //    ret
        let call_words = [
            0xd100_83ffu32, // sub sp, sp, #32
            0xa901_7bfdu32, // stp x29, x30, [sp, #16]
            0x9100_03e0u32, // add x0, sp, #0
            0x9400_0000u32, // bl callee (reloc at +12)
            0xa941_7bfdu32, // ldp x29, x30, [sp, #16]
            0x9100_83ffu32, // add sp, sp, #32
            0xd65f_03c0u32, // ret
        ];

        let atoms_src = format!(
            r#"
namespace SynthMonadic
@[expose] def pure_fnAtom : AtomSep.ObjLink.CodeAtom := {{
  debugName := ".text.pure_fn",
  bytes := [{}],
  relocs := []
}}
@[expose] def alloca_only_fnAtom : AtomSep.ObjLink.CodeAtom := {{
  debugName := ".text.alloca_only_fn",
  bytes := [{}],
  relocs := []
}}
@[expose] def call_with_allocaAtom : AtomSep.ObjLink.CodeAtom := {{
  debugName := ".text.call_with_alloca",
  bytes := [{}],
  relocs := [
    {{ offset := 12, kind := .call26, target := .sym "pure_fn" false, addend := 0 }}
  ]
}}
"#,
            fmt_words(&pure_words),
            fmt_words(&alloca_only_words),
            fmt_words(&call_words),
        );

        let (records, sym_table) =
            analyze_suite_str("synth_monadic", &atoms_src, Path::new(".")).unwrap();
        assert_eq!(records.len(), 3);
        assert_eq!(records[0].monadic_kind, Some(MonadicKind::Pure));
        assert_eq!(records[1].monadic_kind, Some(MonadicKind::AllocaOnly));
        assert_eq!(records[2].monadic_kind, Some(MonadicKind::WithCalls));

        let report =
            format_census_report(&[("synth_monadic".to_string(), records, sym_table)], false);
        assert!(report.contains("Monadic Extraction (`--emit-monadic`) & Escaped-Alloca Coverage"));
        assert!(report.contains("`extract_pure`"));
        assert!(report.contains("`extract_monadic_alloca_only`"));
        assert!(report.contains("`extract_monadic_with_calls`"));
        assert!(report.contains("**`extract_monadic` (Total)** | **3**"));
    }

    #[test]
    fn census_reports_high_ir_eligibility_and_dwarf_lens_availability() {
        let scratch = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../target/test-tmp/census_high_dwarf_test");
        let gen_dir = scratch.join("Pkg/Generated");
        let _ = fs::remove_dir_all(&scratch);
        fs::create_dir_all(&gen_dir).unwrap();

        // 1. `read_ctr`: acyclic RO (`ldr x0, [x0, #8]; ret`) -> HighKind::Acyclic + DWARF struct lens
        let acyclic_words = [0xf940_0400u32, 0xd65f_03c0];
        // 2. `spin_down`: cyclic pure (`subs x0, x0, #1; b.ne #-4; ret`) -> HighKind::Cyclic + DWARF param
        let cyclic_words = [0xf100_0400u32, 0x54ff_ffe1, 0xd65f_03c0];
        // 3. `call_wrap`: calls `read_ctr` -> currently rejected by `--emit-high` (high_kind == None)
        let call_words = [0xa9bf_7bfdu32, 0x9400_0000, 0xa8c1_7bfd, 0xd65f_03c0];

        let atoms_src = format!(
            r#"
namespace SynthHighDwarf
@[expose] def read_ctrAtom : AtomSep.ObjLink.CodeAtom := {{
  debugName := ".text.read_ctr",
  bytes := [{}],
  relocs := []
}}
@[expose] def spin_downAtom : AtomSep.ObjLink.CodeAtom := {{
  debugName := ".text.spin_down",
  bytes := [{}],
  relocs := []
}}
@[expose] def call_wrapAtom : AtomSep.ObjLink.CodeAtom := {{
  debugName := ".text.call_wrap",
  bytes := [{}],
  relocs := [
    {{ offset := 4, kind := .call26, target := .sym "read_ctr" false, addend := 0 }}
  ]
}}
"#,
            fmt_words(&acyclic_words),
            fmt_words(&cyclic_words),
            fmt_words(&call_words),
        );
        let atoms_path = gen_dir.join("SynthHighAtoms.lean");
        fs::write(&atoms_path, &atoms_src).unwrap();

        let idx_path = gen_dir.join("SynthHighIndex.json");
        fs::write(
            &idx_path,
            r#"{
                "functions": [
                    {
                        "name": "read_ctr",
                        "dwarf": {
                            "name": "read_ctr",
                            "return_type": "uint64_t",
                            "params": [
                                { "name": "ctr", "c_type": "struct Counter *", "byte_size": 8, "pointee": "struct Counter" }
                            ]
                        }
                    },
                    {
                        "name": "spin_down",
                        "dwarf": {
                            "name": "spin_down",
                            "return_type": "uint64_t",
                            "params": [
                                { "name": "iters", "c_type": "uint64_t", "byte_size": 8 }
                            ]
                        }
                    }
                ],
                "dwarf_types": [
                    {
                        "name": "struct Counter",
                        "kind": "struct",
                        "byte_size": 16,
                        "members": [
                            { "name": "tag", "byte_offset": 0, "byte_size": 4, "c_type": "uint32_t" },
                            { "name": "total", "byte_offset": 8, "byte_size": 8, "c_type": "uint64_t" }
                        ]
                    }
                ]
            }"#,
        )
        .unwrap();

        let obj = dwarf_hints::load_dwarf_object_from_path(&idx_path).unwrap();
        let (records, _) =
            analyze_suite_str_with_dwarf("synth_high", &atoms_src, &gen_dir, Some(&obj)).unwrap();
        assert_eq!(records.len(), 3);
        assert_eq!(records[0].high_kind, Some(HighKind::Acyclic));
        assert_eq!(records[0].monadic_high_kind, Some(HighKind::Acyclic));
        assert!(records[0].has_dwarf_params);
        assert!(records[0].has_dwarf_struct_lens);
        assert_eq!(records[1].high_kind, Some(HighKind::Cyclic));
        assert_eq!(records[1].monadic_high_kind, Some(HighKind::Cyclic));
        assert!(records[1].has_dwarf_params);
        assert!(!records[1].has_dwarf_struct_lens);
        assert_eq!(records[2].high_kind, None);
        assert_eq!(records[2].monadic_high_kind, Some(HighKind::Acyclic));
        assert!(records[2].is_unified_high_eligible());
        assert!(!records[2].has_dwarf_params);
        assert!(!records[2].has_dwarf_struct_lens);

        let report = run_census(&[atoms_path], false).unwrap();
        assert!(report.contains("HighIR Eligibility (`--emit-high`)"));
        assert!(report.contains("`high_acyclic`"));
        assert!(report.contains("`high_cyclic`"));
        assert!(report.contains("**`emit_high` Pure/State (Subtotal)** | **2**"));
        assert!(report.contains("`high_monadic_acyclic`"));
        assert!(report.contains("**`emit_high` Unified Monadic (`can_emit_monadic_high`)** | **3**"));
        assert!(report.contains("**`emit_high` Unified (Total)** | **3**"));
        assert!(report.contains("Unified `--emit-high` covers **3/3 (100.0%)**"));
        assert!(report.contains("DWARF Hint & Struct-Lens Availability (`--emit-lenses`)"));
        assert!(report.contains("| `SynthHigh` | 1 | 1 | 2 (66.7%) | 5 | 1 (33.3%) | 2 |"));

        let _ = fs::remove_dir_all(&scratch);
    }

    #[test]
    fn census_lifts_atomics_and_reports_deepest_error_past_stale_x8() {
        // 1. `atomic_add`: dmb ish; ldaddal x1, x0, [x0]; ret -> lifts cleanly (OnlyPairsSimdUndef)
        let atomic_add_words = [0xd503_3bbfu32, 0xf8e1_0000, 0xd65f_03c0];
        // 2. `sret_simd_fail`: uses `x8` (sret) first, then hits unsupported vector-FP
        //    `fadd v0.4s, v0.4s, v1.4s` (`0x4e21d400`, decoded as `SimdThreeSame` and rejected
        //    with `unsupported simdThreeSame`). Attempt 0 (without `x8`) fails on
        //    `register x8 is not defined`; deepest-error selection MUST report
        //    `unsupported simdThreeSame`, not stale `x8`.
        let sret_simd_fail_words = [
            0xf900_0100u32, // str x0, [x8]
            0x4e21_d400,    // fadd v0.4s, v0.4s, v1.4s (unsupported vector-FP simdThreeSame)
            0xd65f_03c0,    // ret
        ];
        let atoms_src = format!(
            r#"
namespace SynthW75
@[expose] def atomic_addAtom : AtomSep.ObjLink.CodeAtom := {{
  debugName := ".text.atomic_add",
  bytes := [{}],
  relocs := []
}}
@[expose] def sret_simd_failAtom : AtomSep.ObjLink.CodeAtom := {{
  debugName := ".text.sret_simd_fail",
  bytes := [{}],
  relocs := []
}}
"#,
            fmt_words(&atomic_add_words),
            fmt_words(&sret_simd_fail_words),
        );
        let (records, _) = analyze_suite_str("synth_w75", &atoms_src, Path::new(".")).unwrap();
        assert_eq!(records.len(), 2);
        assert_eq!(records[0].bucket, SectionABucket::OnlyPairsSimdUndef);
        assert_eq!(records[1].bucket, SectionABucket::FailedFnLift);
        assert!(
            records[1]
                .lift_error
                .as_deref()
                .is_some_and(|e| e.contains("simdThreeSame")),
            "expected deepest error `unsupported simdThreeSame`, got {:?}",
            records[1].lift_error
        );
        assert_eq!(
            records[1].lift_blockers,
            BTreeSet::from([LiftBlocker::FpScalarVector])
        );
    }
}
