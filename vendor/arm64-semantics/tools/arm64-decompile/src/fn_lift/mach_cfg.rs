// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Full-function machine CFG construction (`FnMachCfg`) and successor edge computation.

use super::jump_table::{RecoveredJumpTables, recover_jump_tables};
use super::{
    CallSig, FnMachBlock, FnMachCfg, FnMachInst, IndirectSigs, RelocExpect, effective_call_target,
    is_noreturn_target,
};
use crate::atoms::{ParsedReloc, RelocKind, RodataStore, TargetRef};
use crate::decode::{
    AddrMode, AddSubOp, CondCode, ExtendType, Instr, LogicalOp, MemWidth, MoveWideOp, Reg,
    RegWidth, SimdMemSize, decode_leaf_word,
};
use anyhow::{Result, bail};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

/// True if `w` is an AArch64 trap instruction (`BRK`, `HLT`, or `UDF`).
pub(crate) fn is_trap_word(w: u32) -> bool {
    (w & 0xffe0_001f) == 0xd420_0000
        || (w & 0xffe0_001f) == 0xd440_0000
        || (w & 0xffff_0000) == 0x0000_0000
}

fn sign_ext(v: u64, bits: u32) -> u64 {
    let shift = 64 - bits;
    ((v << shift) as i64 >> shift) as u64
}

/// Decode raw PC-relative branch target `(target_off, is_conditional)` without full decoding.
fn raw_branch_info(off: usize, w: u32) -> Option<(usize, bool)> {
    let (imm, is_cond) = if (w & 0xfc00_0000) == 0x1400_0000 {
        (sign_ext((w & 0x03ff_ffff) as u64, 26).wrapping_shl(2), false)
    } else if (w & 0x7e00_0000) == 0x3400_0000 || (w & 0xff00_0010) == 0x5400_0000 {
        (sign_ext(((w >> 5) & 0x7_ffff) as u64, 19).wrapping_shl(2), true)
    } else if (w & 0x7e00_0000) == 0x3600_0000 {
        (sign_ext(((w >> 5) & 0x3fff) as u64, 14).wrapping_shl(2), true)
    } else {
        return None;
    };
    Some((branch_target(off, imm), is_cond))
}

/// Match a 4-word inline stack-probe loop at `off`:
/// `sub sp, sp, #step_pages, lsl #12; cmp sp, x_lim; str xzr, [sp]; b.ne #-12`
/// (or with `str` and `cmp` swapped when `str_before_cmp = true`), with no relocations on any word.
fn match_stack_probe_loop(
    bytes: &[u8],
    off: usize,
    reloc_map: &BTreeMap<usize, &ParsedReloc>,
) -> Option<(Instr, u8, u16, bool)> {
    if off + 16 > bytes.len()
        || reloc_map.contains_key(&off)
        || reloc_map.contains_key(&(off + 4))
        || reloc_map.contains_key(&(off + 8))
        || reloc_map.contains_key(&(off + 12))
    {
        return None;
    }
    let word_at = |o: usize| u32::from_le_bytes([bytes[o], bytes[o + 1], bytes[o + 2], bytes[o + 3]]);
    let i0 = decode_leaf_word(word_at(off), off).ok()?;
    let Instr::AddSubImm {
        w: RegWidth::W64,
        op: AddSubOp::SUB,
        rd: Reg::Sp,
        rn: Reg::Sp,
        imm12: step_pages,
        shift12: true,
    } = i0
    else {
        return None;
    };
    if step_pages == 0 {
        return None;
    }
    let i3 = decode_leaf_word(word_at(off + 12), off + 12).ok()?;
    if !matches!(i3, Instr::BCond(CondCode::NE, imm) if imm == (-12i64) as u64) {
        return None;
    }
    let i1 = decode_leaf_word(word_at(off + 4), off + 4).ok()?;
    let i2 = decode_leaf_word(word_at(off + 8), off + 8).ok()?;
    let match_cmp = |inst: Instr| -> Option<u8> {
        match inst {
            Instr::AddSubExt {
                w: RegWidth::W64,
                op: AddSubOp::SUBS,
                set_flags: true,
                rd: Reg::Xzr,
                rn: Reg::Sp,
                rm: Reg::Gpr(lim_reg),
                ext: ExtendType::UXTX,
                shift: 0,
            } if lim_reg < 31 => Some(lim_reg),
            _ => None,
        }
    };
    let is_str_probe = |inst: Instr| -> bool {
        matches!(
            inst,
            Instr::Str {
                mw: MemWidth::X64,
                rt: Reg::Xzr,
                addr: AddrMode::Offset(Reg::Sp, 0),
            }
        )
    };
    if let Some(lim_reg) = match_cmp(i1) {
        if is_str_probe(i2) {
            return Some((i0, lim_reg, step_pages, false));
        }
    } else if is_str_probe(i1) {
        if let Some(lim_reg) = match_cmp(i2) {
            return Some((i0, lim_reg, step_pages, true));
        }
    }
    None
}

/// Find all valid 16-byte inline stack-probe loops in `bytes` that have no relocations on their
/// four words and no branch or jump-table target landing inside `+4`, `+8`, or `+12`.
fn find_stack_probe_loops(
    bytes: &[u8],
    reloc_map: &BTreeMap<usize, &ParsedReloc>,
    recovered_jt: &RecoveredJumpTables,
) -> BTreeMap<usize, (Instr, u8, u16, bool)> {
    let n = bytes.len();
    let mut cands = BTreeMap::new();
    for off in (0..n).step_by(4) {
        if let Some(m) = match_stack_probe_loop(bytes, off, reloc_map) {
            cands.insert(off, m);
        }
    }
    if cands.is_empty() {
        return cands;
    }
    let word_at = |o: usize| u32::from_le_bytes([bytes[o], bytes[o + 1], bytes[o + 2], bytes[o + 3]]);
    let mut targets = BTreeSet::new();
    for cases in recovered_jt.jump_tables.values() {
        for &(_, tgt) in cases {
            targets.insert(tgt);
        }
    }
    for boff in (0..n).step_by(4) {
        if reloc_map.contains_key(&boff) || (boff >= 12 && cands.contains_key(&(boff - 12))) {
            continue;
        }
        if let Some((tgt, _)) = raw_branch_info(boff, word_at(boff)) {
            targets.insert(tgt);
        }
    }
    cands.retain(|&off, _| {
        !targets.contains(&(off + 4))
            && !targets.contains(&(off + 8))
            && !targets.contains(&(off + 12))
    });
    cands
}

/// Return `true` when the entry straight-line block at offset `0` allocates a stack frame
/// (`sub sp, sp, #N` or pre-indexed `stp`/`str` with `imm < 0` or inline stack-probe loop).
/// Used to distinguish post-epilogue self-tail-calls `b 0` from frameless leaf self-loops.
fn entry_allocates_frame(
    bytes: &[u8],
    reloc_map: &BTreeMap<usize, &ParsedReloc>,
    stack_probes: &BTreeMap<usize, (Instr, u8, u16, bool)>,
) -> bool {
    let n = bytes.len();
    let mut off = 0usize;
    while off + 4 <= n {
        if stack_probes.contains_key(&off) {
            return true;
        }
        if let Some(r) = reloc_map.get(&off) {
            if r.kind == RelocKind::Jump26 {
                break;
            }
            off += 4;
            continue;
        }
        let w = u32::from_le_bytes([bytes[off], bytes[off + 1], bytes[off + 2], bytes[off + 3]]);
        if is_trap_word(w) {
            break;
        }
        let Ok(inst) = decode_leaf_word(w, off) else {
            break;
        };
        match inst {
            Instr::AddSubImm {
                op: AddSubOp::SUB,
                rd: Reg::Sp,
                rn: Reg::Sp,
                imm12,
                ..
            } if imm12 > 0 => return true,
            Instr::Stp {
                addr: AddrMode::PreIndex(Reg::Sp, imm),
                ..
            }
            | Instr::Str {
                addr: AddrMode::PreIndex(Reg::Sp, imm),
                ..
            }
            | Instr::StpSimd {
                addr: AddrMode::PreIndex(Reg::Sp, imm),
                ..
            }
            | Instr::StrSimd {
                addr: AddrMode::PreIndex(Reg::Sp, imm),
                ..
            } if (imm as i64) < 0 => return true,
            _ => {}
        }
        if inst.is_terminator() {
            break;
        }
        off += 4;
    }
    false
}

/// Partition `bytes` into reachable `(start_off, end_off, is_cold)` spans at the raw-opcode level,
/// seeded from `entry_off`.
fn is_effective_noreturn(
    target: &TargetRef,
    extra_noreturn: &BTreeSet<TargetRef>,
    override_returning: &BTreeSet<TargetRef>,
) -> bool {
    (!override_returning.contains(target) && is_noreturn_target(target))
        || extra_noreturn.contains(target)
}

#[allow(clippy::too_many_arguments)]
fn scan_raw_blocks(
    bytes: &[u8],
    reloc_map: &BTreeMap<usize, &ParsedReloc>,
    extra_noreturn: &BTreeSet<TargetRef>,
    override_returning: &BTreeSet<TargetRef>,
    recovered_jt: &RecoveredJumpTables,
    stack_probes: &BTreeMap<usize, (Instr, u8, u16, bool)>,
    entry_off: usize,
    treat_b0_as_self_tail: bool,
) -> Vec<(usize, usize, bool)> {
    let n = bytes.len();
    let word_at = |o: usize| u32::from_le_bytes([bytes[o], bytes[o + 1], bytes[o + 2], bytes[o + 3]]);
    let is_ret_or_br = |w: u32| (w & 0xffff_fc1f) == 0xd65f_0000 || (w & 0xffff_fc1f) == 0xd61f_0000;
    let mut leaders = BTreeSet::from([entry_off]);
    for cases in recovered_jt.jump_tables.values() {
        for &(_, tgt) in cases {
            if tgt < n && tgt % 4 == 0 {
                leaders.insert(tgt);
            }
        }
    }
    let mut cold_terms = BTreeSet::new();
    for off in (0..n).step_by(4) {
        if off >= 12 && stack_probes.contains_key(&(off - 12)) {
            continue;
        }
        let w = word_at(off);
        let mut split_after = false;
        if let Some(r) = reloc_map.get(&off) {
            let is_noret = r
                .target
                .as_ref()
                .and_then(|t| effective_call_target(t, r.addend))
                .is_some_and(|t| is_effective_noreturn(&t, extra_noreturn, override_returning));
            match r.kind {
                RelocKind::Call26
                    if (w & 0xfc00_0000) == 0x9400_0000 && (is_noret || off + 4 == n) =>
                {
                    cold_terms.insert(off);
                    split_after = true;
                }
                RelocKind::Jump26 => {
                    if (w & 0xfc00_0000) == 0x1400_0000 && is_noret {
                        cold_terms.insert(off);
                    }
                    split_after = true;
                }
                _ => {}
            }
        } else if is_trap_word(w) {
            cold_terms.insert(off);
            split_after = true;
        } else if is_ret_or_br(w) {
            split_after = true;
        } else if let Some((tgt, is_cond)) = raw_branch_info(off, w) {
            let is_self_tail = !is_cond && tgt == 0 && entry_off == 0 && off > 0 && treat_b0_as_self_tail;
            if !is_self_tail && tgt < n && tgt % 4 == 0 {
                leaders.insert(tgt);
            }
            split_after = true;
        }
        if split_after && off + 4 < n {
            leaders.insert(off + 4);
        }
    }
    let raw_leaders: Vec<usize> = leaders.into_iter().collect();
    let rcnt = raw_leaders.len();
    let off_to_rid: BTreeMap<usize, usize> =
        raw_leaders.iter().enumerate().map(|(i, &s)| (s, i)).collect();
    let entry_rid = off_to_rid[&entry_off];
    let mut is_cold = vec![false; rcnt];
    let mut complete = vec![true; rcnt];
    let mut succs: Vec<Vec<usize>> = vec![Vec::new(); rcnt];
    for rid in 0..rcnt {
        let last_off = raw_leaders.get(rid + 1).copied().unwrap_or(n) - 4;
        if cold_terms.contains(&last_off) {
            if rid != entry_rid {
                is_cold[rid] = true;
            }
            continue;
        }
        let w = word_at(last_off);
        if last_off >= 12 && stack_probes.contains_key(&(last_off - 12)) {
            if rid + 1 < rcnt {
                succs[rid].push(rid + 1);
            }
        } else if let Some(r) = reloc_map.get(&last_off) {
            if r.kind != RelocKind::Jump26 && rid + 1 < rcnt {
                succs[rid].push(rid + 1);
            }
        } else if let Some(cases) = recovered_jt.jump_tables.get(&last_off) {
            for &(_, tgt) in cases {
                if let Some(&tbid) = off_to_rid.get(&tgt) {
                    if !succs[rid].contains(&tbid) {
                        succs[rid].push(tbid);
                    }
                } else {
                    complete[rid] = false;
                }
            }
        } else if !is_ret_or_br(w) {
            if let Some((tgt, is_cond)) = raw_branch_info(last_off, w) {
                let is_self_tail =
                    !is_cond && tgt == 0 && entry_off == 0 && last_off > 0 && treat_b0_as_self_tail;
                if !is_self_tail {
                    if let Some(&tbid) = off_to_rid.get(&tgt) {
                        succs[rid].push(tbid);
                    } else {
                        complete[rid] = false;
                    }
                    if is_cond {
                        if rid + 1 < rcnt {
                            succs[rid].push(rid + 1);
                        } else {
                            complete[rid] = false;
                        }
                    }
                }
            } else if rid + 1 < rcnt {
                succs[rid].push(rid + 1);
            }
        }
    }
    // Full co-reachability backward cold propagation: any non-entry block that cannot reach a
    // returning/normal exit AND can reach a cold terminator becomes `is_cold = true`. This catches
    // cyclic drop-loop -> panic cold paths (common in shrink-wrapped Rust frames) while preserving
    // intentional infinite loops that have no path to any cold terminator.
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); rcnt];
    for u in 0..rcnt {
        for &s in &succs[u] {
            preds[s].push(u);
        }
    }
    let mut can_reach_exit = vec![false; rcnt];
    let mut exit_q = VecDeque::new();
    for rid in 0..rcnt {
        if !is_cold[rid] && (!complete[rid] || succs[rid].is_empty()) {
            can_reach_exit[rid] = true;
            exit_q.push_back(rid);
        }
    }
    while let Some(v) = exit_q.pop_front() {
        for &p in &preds[v] {
            if !is_cold[p] && !can_reach_exit[p] {
                can_reach_exit[p] = true;
                exit_q.push_back(p);
            }
        }
    }
    let mut can_reach_cold = vec![false; rcnt];
    let mut cold_q = VecDeque::new();
    for rid in 0..rcnt {
        if is_cold[rid] {
            can_reach_cold[rid] = true;
            cold_q.push_back(rid);
        }
    }
    while let Some(v) = cold_q.pop_front() {
        for &p in &preds[v] {
            if !can_reach_cold[p] {
                can_reach_cold[p] = true;
                cold_q.push_back(p);
            }
        }
    }
    for rid in 0..rcnt {
        if rid != entry_rid && !can_reach_exit[rid] && can_reach_cold[rid] {
            is_cold[rid] = true;
        }
    }
    let mut reachable = vec![false; rcnt];
    let mut q = VecDeque::from([entry_rid]);
    reachable[entry_rid] = true;
    while let Some(u) = q.pop_front() {
        if !is_cold[u] {
            for &s in &succs[u] {
                if !reachable[s] {
                    reachable[s] = true;
                    q.push_back(s);
                }
            }
        }
    }
    (0..rcnt)
        .filter(|&rid| reachable[rid])
        .map(|rid| (raw_leaders[rid], raw_leaders.get(rid + 1).copied().unwrap_or(n), is_cold[rid]))
        .collect()
}

/// Return `(reads_nzcv, writes_nzcv)` for a machine instruction.
/// Used by synthetic block splitting so splits are only inserted where NZCV is dead.
fn inst_nzcv_effects(mi: &FnMachInst) -> (bool, bool) {
    match mi.reloc {
        RelocExpect::Call26 { .. }
        | RelocExpect::Call26Sret { .. }
        | RelocExpect::SelfCall { .. }
        | RelocExpect::Blr { .. }
        | RelocExpect::StackProbeLoop { .. } => (false, true),
        RelocExpect::Jump26 { .. }
        | RelocExpect::Jump26Sret { .. }
        | RelocExpect::SelfTailCall { .. }
        | RelocExpect::TailBr { .. }
        | RelocExpect::AdrpAdd { .. }
        | RelocExpect::AdrpPage { .. }
        | RelocExpect::AddLo12 { .. }
        | RelocExpect::LdstLo12 { .. }
        | RelocExpect::GotPair { .. }
        | RelocExpect::AdrGotPage { .. }
        | RelocExpect::Ld64GotLo12 { .. }
        | RelocExpect::AdrAnchor { .. }
        | RelocExpect::JumpTable { .. } => (false, false),
        RelocExpect::None => match mi.inst {
            Instr::BCond(_, _) | Instr::CondSelect { .. } => (true, false),
            Instr::CondCompareReg { .. } | Instr::CondCompareImm { .. } => (true, true),
            Instr::AddSubCarry { op, .. } => (true, op.sets_flags()),
            Instr::AddSubImm { op, .. }
            | Instr::AddSubShift { op, .. }
            | Instr::AddSubExt { op, .. } => (false, op.sets_flags()),
            Instr::LogicalImm { op, .. } | Instr::LogicalShift { op, .. } => {
                (false, matches!(op, LogicalOp::ANDS | LogicalOp::BICS))
            }
            _ => (false, false),
        },
    }
}

pub(super) fn ldst_reloc_matches_width(kind: &RelocKind, mw: MemWidth) -> bool {
    matches!(
        (kind, mw),
        (RelocKind::Ldst8Lo12, MemWidth::B8)
            | (RelocKind::Ldst16Lo12, MemWidth::H16)
            | (RelocKind::Ldst32Lo12, MemWidth::W32)
            | (RelocKind::Ldst64Lo12, MemWidth::X64)
    )
}

fn intern_data_sym(
    sym_sigs: &mut Vec<CallSig>,
    data_sym_map: &mut BTreeMap<TargetRef, usize>,
    target: &TargetRef,
) -> usize {
    if let Some(&existing) = data_sym_map.get(target) {
        existing
    } else {
        let new_id = sym_sigs.len();
        sym_sigs.push(CallSig {
            sym_id: new_id,
            target: target.clone(),
            arg_count: 0,
            ret_count: 0,
            varg_count: 0,
            vret_count: 0,
            uses_sret: false,
            sret_override: None,
        });
        data_sym_map.insert(target.clone(), new_id);
        new_id
    }
}

fn intern_got_sym(
    sym_sigs: &mut Vec<CallSig>,
    sig_map: &BTreeMap<TargetRef, usize>,
    data_sym_map: &mut BTreeMap<TargetRef, usize>,
    target: &TargetRef,
) -> usize {
    if let Some(&existing) = sig_map.get(target) {
        existing
    } else {
        intern_data_sym(sym_sigs, data_sym_map, target)
    }
}

pub(super) fn branch_target(pc_off: usize, imm: u64) -> usize {
    (pc_off as u64).wrapping_add(imm) as usize
}

/// Build a `FnMachCfg` allowing mid-block `.call26`/`.blr`, `.jump26`/`.tailBr`, 8-byte paired
/// `.adrpAdd` relocations, and fallthrough blocks (`term = None`), with no synthetic block splits.
pub fn build_fn_mach_cfg(
    bytes: &[u8],
    relocs: &[ParsedReloc],
    call_sigs: &[CallSig],
    indirect_sigs: &IndirectSigs,
) -> Result<FnMachCfg> {
    build_fn_mach_cfg_with_options(bytes, relocs, call_sigs, indirect_sigs, 0, &BTreeSet::new())
}

/// Build a `FnMachCfg`, additionally inserting synthetic fallthrough block leaders (`term = None`)
/// every `max_block_insns` instructions inside long straight-line runs whenever `NZCV` flags are
/// dead (stretching past `max_block_insns` across live flag/carry chains). `0` disables splitting.
pub fn build_fn_mach_cfg_with_max_block(
    bytes: &[u8],
    relocs: &[ParsedReloc],
    call_sigs: &[CallSig],
    indirect_sigs: &IndirectSigs,
    max_block_insns: usize,
) -> Result<FnMachCfg> {
    build_fn_mach_cfg_with_options(
        bytes,
        relocs,
        call_sigs,
        indirect_sigs,
        max_block_insns,
        &BTreeSet::new(),
    )
}

/// Build a `FnMachCfg` with custom synthetic block-splitting threshold and additional DWARF-discovered
/// `noreturn` targets.
pub fn build_fn_mach_cfg_with_options(
    bytes: &[u8],
    relocs: &[ParsedReloc],
    call_sigs: &[CallSig],
    indirect_sigs: &IndirectSigs,
    max_block_insns: usize,
    extra_noreturn: &BTreeSet<TargetRef>,
) -> Result<FnMachCfg> {
    build_fn_mach_cfg_with_rodata(
        bytes,
        relocs,
        call_sigs,
        indirect_sigs,
        max_block_insns,
        extra_noreturn,
        &RodataStore::default(),
    )
}

/// Build a `FnMachCfg` with automatic jump-table recovery using `.rodata` `ObjDataAtom` bytes.
pub fn build_fn_mach_cfg_with_rodata(
    bytes: &[u8],
    relocs: &[ParsedReloc],
    call_sigs: &[CallSig],
    indirect_sigs: &IndirectSigs,
    max_block_insns: usize,
    extra_noreturn: &BTreeSet<TargetRef>,
    rodata: &RodataStore,
) -> Result<FnMachCfg> {
    build_fn_mach_cfg_with_self(
        bytes,
        relocs,
        call_sigs,
        indirect_sigs,
        max_block_insns,
        extra_noreturn,
        rodata,
        None,
    )
}

/// Build a `FnMachCfg` with automatic jump-table recovery and optional self-call signature
/// for non-relocated self-recursive `BL` / post-epilogue `B` instructions targeting offset `0`.
#[allow(clippy::too_many_arguments)]
pub fn build_fn_mach_cfg_with_self(
    bytes: &[u8],
    relocs: &[ParsedReloc],
    call_sigs: &[CallSig],
    indirect_sigs: &IndirectSigs,
    max_block_insns: usize,
    extra_noreturn: &BTreeSet<TargetRef>,
    rodata: &RodataStore,
    self_sig: Option<&CallSig>,
) -> Result<FnMachCfg> {
    build_fn_mach_cfg_ex(
        bytes,
        relocs,
        call_sigs,
        indirect_sigs,
        max_block_insns,
        extra_noreturn,
        rodata,
        self_sig,
        0,
        &BTreeSet::new(),
    )
}

/// Extended `FnMachCfg` builder supporting alternate entry byte offsets (`entry_off`) within
/// merged multi-entry section atoms and user-specified `unreachable_blocks` (marked cold
/// `Term.unreachable` with orphaned downstream blocks pruned).
#[allow(clippy::too_many_arguments)]
pub fn build_fn_mach_cfg_ex(
    bytes: &[u8],
    relocs: &[ParsedReloc],
    call_sigs: &[CallSig],
    indirect_sigs: &IndirectSigs,
    max_block_insns: usize,
    extra_noreturn: &BTreeSet<TargetRef>,
    rodata: &RodataStore,
    self_sig: Option<&CallSig>,
    entry_off: usize,
    unreachable_blocks: &BTreeSet<usize>,
) -> Result<FnMachCfg> {
    build_fn_mach_cfg_with_overrides(
        bytes,
        relocs,
        call_sigs,
        indirect_sigs,
        max_block_insns,
        extra_noreturn,
        &BTreeSet::new(),
        rodata,
        self_sig,
        entry_off,
        unreachable_blocks,
    )
}

/// Like `build_fn_mach_cfg_ex`, additionally accepting `override_returning`: targets with explicit
/// user `--call-sig` overrides that suppress the `is_noreturn_target` substring heuristic
/// (e.g. returning functions whose mangled names contain `"abort"` or `"panic"` such as
/// `WriteTransaction::abort` or `core::panic::location::Location`). Explicit entries in
/// `extra_noreturn` still take precedence.
#[allow(clippy::too_many_arguments)]
pub fn build_fn_mach_cfg_with_overrides(
    bytes: &[u8],
    relocs: &[ParsedReloc],
    call_sigs: &[CallSig],
    indirect_sigs: &IndirectSigs,
    max_block_insns: usize,
    extra_noreturn: &BTreeSet<TargetRef>,
    override_returning: &BTreeSet<TargetRef>,
    rodata: &RodataStore,
    self_sig: Option<&CallSig>,
    entry_off: usize,
    unreachable_blocks: &BTreeSet<usize>,
) -> Result<FnMachCfg> {
    if bytes.is_empty() || bytes.len() % 4 != 0 {
        bail!(
            "atom byte length {} is not a positive multiple of 4",
            bytes.len()
        );
    }
    if entry_off >= bytes.len() || entry_off % 4 != 0 {
        bail!(
            "entry_off +{:#x} is out of bounds or unaligned for atom of {} bytes",
            entry_off,
            bytes.len()
        );
    }
    let mut reloc_map: BTreeMap<usize, &ParsedReloc> = BTreeMap::new();
    for r in relocs {
        if reloc_map.insert(r.offset, r).is_some() {
            bail!("duplicate relocation at offset +{:#x}", r.offset);
        }
    }

    let recovered_jt = recover_jump_tables(bytes, &reloc_map, rodata);

    let mut sym_sigs: Vec<CallSig> = Vec::with_capacity(call_sigs.len());
    let mut sig_map: BTreeMap<TargetRef, usize> = BTreeMap::new();
    let mut data_sym_map: BTreeMap<TargetRef, usize> = BTreeMap::new();
    for (idx, cs) in call_sigs.iter().enumerate() {
        let mut entry = cs.clone();
        entry.sym_id = idx;
        if sig_map.insert(entry.target.clone(), idx).is_some() {
            bail!("duplicate --call-sig for target `{}`", entry.target);
        }
        if entry.arg_count == 0
            && entry.ret_count == 0
            && entry.varg_count == 0
            && entry.vret_count == 0
        {
            data_sym_map.insert(entry.target.clone(), idx);
        }
        sym_sigs.push(entry);
    }

    let stack_probes = find_stack_probe_loops(bytes, &reloc_map, &recovered_jt);
    let treat_b0_as_self_tail = entry_off == 0
        && self_sig.is_some()
        && entry_allocates_frame(bytes, &reloc_map, &stack_probes);
    let raw_blocks = scan_raw_blocks(
        bytes,
        &reloc_map,
        extra_noreturn,
        override_returning,
        &recovered_jt,
        &stack_probes,
        entry_off,
        treat_b0_as_self_tail,
    );
    let cold_starts: BTreeSet<usize> = raw_blocks
        .iter()
        .filter(|&&(_, _, is_cold)| is_cold)
        .map(|&(s, _, _)| s)
        .collect();
    let valid_starts: BTreeSet<usize> = raw_blocks.iter().map(|&(s, _, _)| s).collect();

    let mut decoded: Vec<(usize, usize, FnMachInst)> = Vec::with_capacity(bytes.len() / 4);
    let mut deferred_missing_sigs: BTreeMap<usize, String> = BTreeMap::new();
    let mut span_decoded: Vec<(usize, usize, bool, usize, usize)> =
        Vec::with_capacity(raw_blocks.len());
    for &(span_start, span_end, is_cold) in &raw_blocks {
        if is_cold {
            span_decoded.push((span_start, span_end, true, decoded.len(), decoded.len()));
            continue;
        }
        let d_start = decoded.len();
        let mut off = span_start;
        while off < span_end {
            if let Some(&(inst, lim_reg, step_pages, str_before_cmp)) = stack_probes.get(&off) {
                if off + 16 <= span_end {
                    decoded.push((
                        off,
                        16,
                        FnMachInst {
                            inst,
                            reloc: RelocExpect::StackProbeLoop {
                                lim_reg,
                                step_pages,
                                str_before_cmp,
                            },
                        },
                    ));
                    off += 16;
                    continue;
                }
            }
            let w = u32::from_le_bytes([bytes[off], bytes[off + 1], bytes[off + 2], bytes[off + 3]]);
        if let Some(r) = reloc_map.get(&off) {
            match r.kind {
                RelocKind::Call26 => {
                    if (w & 0xfc00_0000) != 0x9400_0000 {
                        bail!("call26 reloc at +{:#x} on non-BL word {:#010x}", off, w);
                    }
                    let Some(target) = r.target.as_ref() else {
                        bail!("call26 reloc at +{:#x} has unsupported TargetRef", off);
                    };
                    let Some(eff_target) = effective_call_target(target, r.addend) else {
                        bail!(
                            "call26 reloc at +{:#x} has unsupported addend {} for target `{}`",
                            off,
                            r.addend,
                            target
                        );
                    };
                    let inst = decode_leaf_word(w, off)?;
                    let reloc = if let Some(&sig_idx) = sig_map.get(&eff_target) {
                        let sig = &sym_sigs[sig_idx];
                        if sig.uses_sret {
                            RelocExpect::Call26Sret {
                                sym_id: sig.sym_id,
                                target: target.clone(),
                                arg_count: sig.arg_count,
                                ret_count: sig.ret_count,
                                preserve_d_mask: 0,
                                addend: r.addend,
                                varg_count: sig.varg_count,
                                vret_count: sig.vret_count,
                            }
                        } else {
                            RelocExpect::Call26 {
                                sym_id: sig.sym_id,
                                target: target.clone(),
                                arg_count: sig.arg_count,
                                ret_count: sig.ret_count,
                                preserve_d_mask: 0,
                                addend: r.addend,
                                varg_count: sig.varg_count,
                                vret_count: sig.vret_count,
                            }
                        }
                    } else if !unreachable_blocks.is_empty() {
                        deferred_missing_sigs.insert(
                            off,
                            format!(
                                "missing --call-sig for callee `{}` (referenced at +{:#x}); pass --call-sig {}:args:rets",
                                eff_target, off, eff_target
                            ),
                        );
                        RelocExpect::Call26 {
                            sym_id: usize::MAX,
                            target: target.clone(),
                            arg_count: 0,
                            ret_count: 0,
                            preserve_d_mask: 0,
                            addend: r.addend,
                            varg_count: 0,
                            vret_count: 0,
                        }
                    } else {
                        bail!(
                            "missing --call-sig for callee `{}` (referenced at +{:#x}); pass --call-sig {}:args:rets",
                            eff_target,
                            off,
                            eff_target
                        );
                    };
                    decoded.push((off, 4, FnMachInst { inst, reloc }));
                    off += 4;
                }
                RelocKind::Jump26 => {
                    if (w & 0xfc00_0000) != 0x1400_0000 {
                        bail!("jump26 reloc at +{:#x} on non-B word {:#010x}", off, w);
                    }
                    let Some(target) = r.target.as_ref() else {
                        bail!("jump26 reloc at +{:#x} has unsupported TargetRef", off);
                    };
                    let Some(eff_target) = effective_call_target(target, r.addend) else {
                        bail!(
                            "jump26 reloc at +{:#x} has unsupported addend {} for target `{}`",
                            off,
                            r.addend,
                            target
                        );
                    };
                    let inst = decode_leaf_word(w, off)?;
                    let reloc = if let Some(&sig_idx) = sig_map.get(&eff_target) {
                        let sig = &sym_sigs[sig_idx];
                        if sig.arg_count > 8 || sig.ret_count > 2 || sig.varg_count > 8 || sig.vret_count > 8 {
                            bail!(
                                "jump26 reloc for `{}` at +{:#x} out of AAPCS64 range (args={}, rets={}, vargs={}, vrets={})",
                                eff_target,
                                off,
                                sig.arg_count,
                                sig.ret_count,
                                sig.varg_count,
                                sig.vret_count
                            );
                        }
                        if sig.uses_sret {
                            RelocExpect::Jump26Sret {
                                sym_id: sig.sym_id,
                                target: target.clone(),
                                arg_count: sig.arg_count,
                                addend: r.addend,
                                varg_count: sig.varg_count,
                            }
                        } else {
                            RelocExpect::Jump26 {
                                sym_id: sig.sym_id,
                                target: target.clone(),
                                arg_count: sig.arg_count,
                                addend: r.addend,
                                varg_count: sig.varg_count,
                            }
                        }
                    } else if !unreachable_blocks.is_empty() {
                        deferred_missing_sigs.insert(
                            off,
                            format!(
                                "missing --call-sig for tail-callee `{}` (referenced at +{:#x}); pass --call-sig {}:args:rets",
                                eff_target, off, eff_target
                            ),
                        );
                        RelocExpect::Jump26 {
                            sym_id: usize::MAX,
                            target: target.clone(),
                            arg_count: 0,
                            addend: r.addend,
                            varg_count: 0,
                        }
                    } else {
                        bail!(
                            "missing --call-sig for tail-callee `{}` (referenced at +{:#x}); pass --call-sig {}:args:rets",
                            eff_target,
                            off,
                            eff_target
                        );
                    };
                    decoded.push((off, 4, FnMachInst { inst, reloc }));
                    off += 4;
                }
                RelocKind::AdrpHi21 => {
                    let Some(target) = r.target.as_ref() else {
                        bail!("adrpHi21 reloc at +{:#x} has unsupported TargetRef", off);
                    };
                    let inst0 = decode_leaf_word(w, off)?;
                    let Instr::Adr {
                        is_page: true,
                        rd: Reg::Gpr(rd0),
                        imm: 0,
                    } = inst0
                    else {
                        bail!(
                            "adrpHi21 reloc at +{:#x} must be `ADRP Xd, #0` (rd != 31), got {:?}",
                            off,
                            inst0
                        );
                    };
                    if rd0 >= 31 {
                        bail!("adrpHi21 reloc at +{:#x} targets invalid rd {}", off, rd0);
                    }
                    let paired_adrp_add = if off + 8 <= span_end {
                        if let Some(r2) = reloc_map.get(&(off + 4)) {
                            if r2.kind == RelocKind::AddLo12
                                && r2.target.as_ref() == Some(target)
                                && r2.addend == r.addend
                            {
                                let w1 = u32::from_le_bytes([
                                    bytes[off + 4],
                                    bytes[off + 5],
                                    bytes[off + 6],
                                    bytes[off + 7],
                                ]);
                                matches!(
                                    decode_leaf_word(w1, off + 4),
                                    Ok(Instr::AddSubImm {
                                        w: RegWidth::W64,
                                        op: AddSubOp::ADD,
                                        rd: Reg::Gpr(rd1),
                                        rn: Reg::Gpr(rn1),
                                        imm12: 0,
                                        shift12: false,
                                    }) if rd1 == rd0 && rn1 == rd0
                                )
                            } else {
                                false
                            }
                        } else {
                            false
                        }
                    } else {
                        false
                    };
                    let sym_id = intern_data_sym(&mut sym_sigs, &mut data_sym_map, target);
                    if paired_adrp_add {
                        decoded.push((
                            off,
                            8,
                            FnMachInst {
                                inst: Instr::Nop,
                                reloc: RelocExpect::AdrpAdd {
                                    sym_id,
                                    target: target.clone(),
                                    addend: r.addend,
                                    rd: rd0,
                                },
                            },
                        ));
                        off += 8;
                    } else {
                        decoded.push((
                            off,
                            4,
                            FnMachInst {
                                inst: inst0,
                                reloc: RelocExpect::AdrpPage {
                                    sym_id,
                                    target: target.clone(),
                                    addend: r.addend,
                                    rd: Reg::Gpr(rd0),
                                },
                            },
                        ));
                        off += 4;
                    }
                }
                RelocKind::AddLo12 => {
                    let Some(target) = r.target.as_ref() else {
                        bail!("addLo12 reloc at +{:#x} has unsupported TargetRef", off);
                    };
                    let inst = decode_leaf_word(w, off)?;
                    let Instr::AddSubImm {
                        w: RegWidth::W64,
                        op: AddSubOp::ADD,
                        rd: Reg::Gpr(rd),
                        rn: Reg::Gpr(rn),
                        imm12: 0,
                        shift12: false,
                    } = inst
                    else {
                        bail!(
                            "addLo12 reloc at +{:#x} must be `ADD Xd, Xn, #0`, got {:?}",
                            off,
                            inst
                        );
                    };
                    if rd >= 31 || rn >= 31 {
                        bail!(
                            "addLo12 reloc at +{:#x} targets invalid rd={} rn={}",
                            off,
                            rd,
                            rn
                        );
                    }
                    let sym_id = intern_data_sym(&mut sym_sigs, &mut data_sym_map, target);
                    decoded.push((
                        off,
                        4,
                        FnMachInst {
                            inst,
                            reloc: RelocExpect::AddLo12 {
                                sym_id,
                                target: target.clone(),
                                addend: r.addend,
                                rd: Reg::Gpr(rd),
                                rn: Reg::Gpr(rn),
                            },
                        },
                    ));
                    off += 4;
                }
                RelocKind::Ldst8Lo12
                | RelocKind::Ldst16Lo12
                | RelocKind::Ldst32Lo12
                | RelocKind::Ldst64Lo12
                | RelocKind::Ldst128Lo12 => {
                    let Some(target) = r.target.as_ref() else {
                        bail!(
                            "{:?} reloc at +{:#x} has unsupported TargetRef",
                            r.kind,
                            off
                        );
                    };
                    let inst = decode_leaf_word(w, off)?;
                    let valid = match inst {
                        Instr::Ldr {
                            mw,
                            addr: AddrMode::Offset(Reg::Gpr(rn), 0),
                            ..
                        }
                        | Instr::Str {
                            mw,
                            addr: AddrMode::Offset(Reg::Gpr(rn), 0),
                            ..
                        } => rn < 31 && ldst_reloc_matches_width(&r.kind, mw),
                        Instr::LdrSimd {
                            sz,
                            vt,
                            addr: AddrMode::Offset(Reg::Gpr(rn), 0),
                        } => {
                            let kind_ok = matches!(
                                (&r.kind, sz),
                                (RelocKind::Ldst128Lo12, SimdMemSize::Q128)
                                    | (RelocKind::Ldst64Lo12, SimdMemSize::D64)
                            );
                            kind_ok && rn < 31 && vt < 32
                        }
                        Instr::StrSimd {
                            sz,
                            vt,
                            addr: AddrMode::Offset(Reg::Gpr(rn), 0),
                        } => {
                            let kind_ok = matches!(
                                (&r.kind, sz),
                                (RelocKind::Ldst128Lo12, SimdMemSize::Q128)
                                    | (RelocKind::Ldst64Lo12, SimdMemSize::D64)
                            );
                            kind_ok && rn < 31 && vt < 32
                        }
                        _ => false,
                    };
                    if !valid {
                        bail!(
                            "{:?} reloc at +{:#x} requires matching-width LDR/STR with `[Xn, #0]`, got {:?}",
                            r.kind,
                            off,
                            inst
                        );
                    }
                    let sym_id = intern_data_sym(&mut sym_sigs, &mut data_sym_map, target);
                    decoded.push((
                        off,
                        4,
                        FnMachInst {
                            inst,
                            reloc: RelocExpect::LdstLo12 {
                                sym_id,
                                target: target.clone(),
                                addend: r.addend,
                                kind: r.kind.clone(),
                            },
                        },
                    ));
                    off += 4;
                }
                RelocKind::AdrGotPage => {
                    let Some(target) = r.target.as_ref() else {
                        bail!("adrGotPage reloc at +{:#x} has unsupported TargetRef", off);
                    };
                    if r.addend != 0 {
                        bail!(
                            "adrGotPage reloc at +{:#x} must have addend 0, got {}",
                            off,
                            r.addend
                        );
                    }
                    let inst0 = decode_leaf_word(w, off)?;
                    let Instr::Adr {
                        is_page: true,
                        rd: Reg::Gpr(rd0),
                        imm: 0,
                    } = inst0
                    else {
                        bail!(
                            "adrGotPage reloc at +{:#x} must be `ADRP Xd, #0` (rd != 31), got {:?}",
                            off,
                            inst0
                        );
                    };
                    if rd0 >= 31 {
                        bail!("adrGotPage reloc at +{:#x} targets invalid rd {}", off, rd0);
                    }
                    let paired_got = if off + 8 <= span_end {
                        if let Some(r2) = reloc_map.get(&(off + 4)) {
                            if r2.kind == RelocKind::Ld64GotLo12Nc
                                && r2.target.as_ref() == Some(target)
                                && r2.addend == 0
                            {
                                let w1 = u32::from_le_bytes([
                                    bytes[off + 4],
                                    bytes[off + 5],
                                    bytes[off + 6],
                                    bytes[off + 7],
                                ]);
                                matches!(
                                    decode_leaf_word(w1, off + 4),
                                    Ok(Instr::Ldr {
                                        rw: RegWidth::W64,
                                        mw: MemWidth::X64,
                                        signed: false,
                                        rt: Reg::Gpr(rt1),
                                        addr: AddrMode::Offset(Reg::Gpr(rn1), 0),
                                    }) if rt1 == rd0 && rn1 == rd0
                                )
                            } else {
                                false
                            }
                        } else {
                            false
                        }
                    } else {
                        false
                    };
                    let sym_id = intern_got_sym(&mut sym_sigs, &sig_map, &mut data_sym_map, target);
                    if paired_got {
                        decoded.push((
                            off,
                            8,
                            FnMachInst {
                                inst: Instr::Nop,
                                reloc: RelocExpect::GotPair {
                                    sym_id,
                                    target: target.clone(),
                                    rd: rd0,
                                },
                            },
                        ));
                        off += 8;
                    } else {
                        decoded.push((
                            off,
                            4,
                            FnMachInst {
                                inst: inst0,
                                reloc: RelocExpect::AdrGotPage {
                                    sym_id,
                                    target: target.clone(),
                                    rd: Reg::Gpr(rd0),
                                },
                            },
                        ));
                        off += 4;
                    }
                }
                RelocKind::Ld64GotLo12Nc => {
                    let Some(target) = r.target.as_ref() else {
                        bail!(
                            "ld64GotLo12Nc reloc at +{:#x} has unsupported TargetRef",
                            off
                        );
                    };
                    if r.addend != 0 {
                        bail!(
                            "ld64GotLo12Nc reloc at +{:#x} must have addend 0, got {}",
                            off,
                            r.addend
                        );
                    }
                    let inst = decode_leaf_word(w, off)?;
                    let Instr::Ldr {
                        rw: RegWidth::W64,
                        mw: MemWidth::X64,
                        signed: false,
                        rt: Reg::Gpr(rt),
                        addr: AddrMode::Offset(Reg::Gpr(rn), 0),
                    } = inst
                    else {
                        bail!(
                            "ld64GotLo12Nc reloc at +{:#x} must be `LDR Xt, [Xn, #0]`, got {:?}",
                            off,
                            inst
                        );
                    };
                    if rt >= 31 || rn >= 31 {
                        bail!(
                            "ld64GotLo12Nc reloc at +{:#x} targets invalid rt={} rn={}",
                            off,
                            rt,
                            rn
                        );
                    }
                    let sym_id = intern_got_sym(&mut sym_sigs, &sig_map, &mut data_sym_map, target);
                    decoded.push((
                        off,
                        4,
                        FnMachInst {
                            inst,
                            reloc: RelocExpect::Ld64GotLo12 {
                                sym_id,
                                target: target.clone(),
                                rt: Reg::Gpr(rt),
                                rn: Reg::Gpr(rn),
                            },
                        },
                    ));
                    off += 4;
                }
                RelocKind::Other(ref kind) => bail!(
                    "unsupported relocation kind {:?} at +{:#x} in --mode fn",
                    kind,
                    off
                ),
            }
        } else {
            let inst = match decode_leaf_word(w, off) {
                Ok(inst) => inst,
                Err(e) if !unreachable_blocks.is_empty() => {
                    deferred_missing_sigs.insert(off, e.to_string());
                    Instr::Nop
                }
                Err(e) => return Err(e),
            };
            let reloc = match inst {
                Instr::Blr(_) => {
                    let Some((arg_count, ret_count)) = indirect_sigs.lookup_blr(off) else {
                        bail!(
                            "missing --indirect-sig for `blr` at +{:#x}; pass --indirect-sig {:#x}:args:rets or --indirect-sig default:args:rets",
                            off,
                            off
                        );
                    };
                    let (varg_count, vret_count) = indirect_sigs.lookup_blr_v(off);
                    if arg_count > 8 || ret_count > 2 || varg_count > 8 || vret_count > 8 {
                        bail!(
                            "indirect blr sig at +{:#x} out of AAPCS64 range (args={}, rets={}, vargs={}, vrets={})",
                            off,
                            arg_count,
                            ret_count,
                            varg_count,
                            vret_count
                        );
                    }
                    RelocExpect::Blr {
                        arg_count,
                        ret_count,
                        preserve_d_mask: 0,
                        is_sret: indirect_sigs.lookup_blr_sret(off).unwrap_or(false),
                        varg_count,
                        vret_count,
                    }
                }
                Instr::Br(_) => {
                    if let Some(cases) = recovered_jt.jump_tables.get(&off) {
                        RelocExpect::JumpTable {
                            cases: cases.clone(),
                        }
                    } else {
                        let Some(arg_count) = indirect_sigs.lookup_tail_br(off) else {
                            bail!(
                                "missing --indirect-sig for `br` at +{:#x}; pass --indirect-sig tail:{:#x}:args or --indirect-sig tail-default:args",
                                off,
                                off
                            );
                        };
                        let varg_count = indirect_sigs.lookup_tail_br_v(off);
                        if arg_count > 8 || varg_count > 8 {
                            bail!(
                                "indirect tail br sig at +{:#x} out of AAPCS64 range (args={}, vargs={})",
                                off,
                                arg_count,
                                varg_count
                            );
                        }
                        RelocExpect::TailBr {
                            arg_count,
                            varg_count,
                        }
                    }
                }
                Instr::Adr { is_page: false, .. } => {
                    if let Some(&anchor_off) = recovered_jt.adr_anchors.get(&off) {
                        RelocExpect::AdrAnchor { anchor_off }
                    } else {
                        RelocExpect::None
                    }
                }
                Instr::Bl(imm) if entry_off == 0 && branch_target(off, imm) == 0 => {
                    let Some(ss) = self_sig else {
                        bail!(
                            "self-recursive `bl` at +{:#x} requires self signature",
                            off
                        );
                    };
                    if ss.arg_count > 8 || ss.ret_count > 2 || ss.varg_count > 8 || ss.vret_count > 8 {
                        bail!(
                            "selfCall sig at +{:#x} out of AAPCS64 range (args={}, rets={}, vargs={}, vrets={})",
                            off,
                            ss.arg_count,
                            ss.ret_count,
                            ss.varg_count,
                            ss.vret_count
                        );
                    }
                    let sym_id = if let Some(&existing) = sig_map.get(&ss.target) {
                        existing
                    } else {
                        let new_id = sym_sigs.len();
                        let mut entry = ss.clone();
                        entry.sym_id = new_id;
                        sig_map.insert(entry.target.clone(), new_id);
                        sym_sigs.push(entry);
                        new_id
                    };
                    let sig = &sym_sigs[sym_id];
                    RelocExpect::SelfCall {
                        sym_id: sig.sym_id,
                        arg_count: sig.arg_count,
                        ret_count: sig.ret_count,
                        is_sret: sig.uses_sret,
                        preserve_d_mask: 0,
                        varg_count: sig.varg_count,
                        vret_count: sig.vret_count,
                    }
                }
                Instr::B(imm)
                    if treat_b0_as_self_tail && off > 0 && branch_target(off, imm) == 0 =>
                {
                    let Some(ss) = self_sig else {
                        bail!(
                            "self-tail-call `b` at +{:#x} requires self signature",
                            off
                        );
                    };
                    if ss.arg_count > 8 || ss.ret_count > 2 || ss.varg_count > 8 || ss.vret_count > 8 {
                        bail!(
                            "selfTailCall sig at +{:#x} out of AAPCS64 range (args={}, rets={}, vargs={}, vrets={})",
                            off,
                            ss.arg_count,
                            ss.ret_count,
                            ss.varg_count,
                            ss.vret_count
                        );
                    }
                    let sym_id = if let Some(&existing) = sig_map.get(&ss.target) {
                        existing
                    } else {
                        let new_id = sym_sigs.len();
                        let mut entry = ss.clone();
                        entry.sym_id = new_id;
                        sig_map.insert(entry.target.clone(), new_id);
                        sym_sigs.push(entry);
                        new_id
                    };
                    let sig = &sym_sigs[sym_id];
                    RelocExpect::SelfTailCall {
                        sym_id: sig.sym_id,
                        arg_count: sig.arg_count,
                        is_sret: sig.uses_sret,
                        varg_count: sig.varg_count,
                    }
                }
                _ => RelocExpect::None,
            };
            decoded.push((off, 4, FnMachInst { inst, reloc }));
            off += 4;
        }
        }
        span_decoded.push((span_start, span_end, false, d_start, decoded.len()));
    }

    let mut off_to_idx: BTreeMap<usize, usize> = BTreeMap::new();
    for (idx, &(ioff, _, _)) in decoded.iter().enumerate() {
        off_to_idx.insert(ioff, idx);
    }

    for &(ioff, blen, ref mi) in &decoded {
        if mi.reloc != RelocExpect::None {
            continue;
        }
        match mi.inst {
            Instr::B(imm) => {
                let tgt = branch_target(ioff, imm);
                if tgt >= bytes.len() || (!off_to_idx.contains_key(&tgt) && !cold_starts.contains(&tgt)) {
                    bail!(
                        "branch at +{:#x} targets invalid/mid-pair offset {:#x}",
                        ioff,
                        tgt
                    );
                }
            }
            Instr::BCond(_, imm) | Instr::Cbz { imm, .. } | Instr::Tbz { imm, .. } => {
                let tgt = branch_target(ioff, imm);
                if tgt >= bytes.len() || (!off_to_idx.contains_key(&tgt) && !cold_starts.contains(&tgt)) {
                    bail!(
                        "cond branch at +{:#x} targets invalid/mid-pair offset {:#x}",
                        ioff,
                        tgt
                    );
                }
                if ioff + blen >= bytes.len() {
                    bail!("cond branch at +{:#x} falls off end of atom", ioff);
                }
            }
            _ => {}
        }
    }

    let mut blocks = Vec::with_capacity(span_decoded.len());
    for &(span_start, span_end, is_cold, start_idx, end_idx) in &span_decoded {
        if is_cold {
            blocks.push(FnMachBlock {
                start_off: span_start,
                insts: Vec::new(),
                term: None,
                is_unreachable: true,
            });
            continue;
        }
        if end_idx <= start_idx {
            bail!("empty basic block at +{:#x}", span_start);
        }
        // Host-only synthetic block splits for long straight-line runs (`max_block_insns > 0`),
        // self-referencing shift-ALU diamonds, or dense `MOVK` chains.
        // Never split inside a block terminating in a jump table so `CodeTarget` stays block-local.
        let mut sub_starts = vec![start_idx];
        let span_len = end_idx - start_idx;
        let ends_with_jt = matches!(
            decoded[end_idx - 1].2.reloc,
            RelocExpect::JumpTable { .. }
        );
        if max_block_insns > 0 && span_len > 1 && !ends_with_jt {
            let mut nzcv_live_before = vec![false; span_len];
            let mut live = false;
            for local in (0..span_len).rev() {
                let (reads, writes) = inst_nzcv_effects(&decoded[start_idx + local].2);
                if writes {
                    live = false;
                }
                if reads {
                    live = true;
                }
                nzcv_live_before[local] = live;
            }
            let weighted_cap = max_block_insns.max(16) * 2;
            const MAX_STORES_PER_BLOCK: usize = 12;
            let mut last_split = 0usize;
            let mut self_ref_diamonds = 0usize;
            let mut weighted_ops = 0usize;
            let mut store_ops = 0usize;
            for local in 0..span_len {
                if local > last_split
                    && !nzcv_live_before[local]
                    && (local - last_split >= max_block_insns
                        || self_ref_diamonds >= 4
                        || weighted_ops >= weighted_cap
                        || store_ops >= MAX_STORES_PER_BLOCK)
                {
                    sub_starts.push(start_idx + local);
                    last_split = local;
                    self_ref_diamonds = 0;
                    weighted_ops = 0;
                    store_ops = 0;
                }
                let mi = &decoded[start_idx + local].2;
                if mi.reloc == RelocExpect::None {
                    match mi.inst {
                        Instr::LogicalShift { rn, rm, .. } | Instr::AddSubShift { rn, rm, .. }
                            if rn == rm && rn != Reg::Xzr =>
                        {
                            self_ref_diamonds += 1;
                            weighted_ops += 1;
                        }
                        Instr::MoveWide {
                            op: MoveWideOp::MOVK,
                            ..
                        } => {
                            weighted_ops += 4;
                        }
                        Instr::Str { addr, .. }
                        | Instr::Stp { addr, .. }
                        | Instr::StrSimd { addr, .. }
                        | Instr::StpSimd { addr, .. } => {
                            let base = match addr {
                                AddrMode::Offset(rn, _)
                                | AddrMode::UnscaledOffset(rn, _)
                                | AddrMode::PreIndex(rn, _)
                                | AddrMode::PostIndex(rn, _)
                                | AddrMode::RegOffset(rn, _, _, _) => rn,
                            };
                            // `sp`-based stores lower to SSA frame slots rather than
                            // heap `Op.store` chains, so only count non-`sp` stores.
                            if base != Reg::Sp {
                                store_ops += 1;
                            }
                            weighted_ops += 1;
                        }
                        Instr::SimdLdSt1Multi {
                            is_load: false, rn, ..
                        }
                        | Instr::SimdLdStMulti {
                            is_load: false, rn, ..
                        }
                        | Instr::SimdLdSt1Single {
                            is_load: false, rn, ..
                        }
                        | Instr::SimdLdStSingle {
                            is_load: false, rn, ..
                        }
                        | Instr::Stxr { rn, .. } => {
                            if rn != Reg::Sp {
                                store_ops += 1;
                            }
                            weighted_ops += 1;
                        }
                        _ => {
                            weighted_ops += 1;
                        }
                    }
                } else {
                    if matches!(mi.reloc, RelocExpect::LdstLo12 { .. })
                        && matches!(mi.inst, Instr::Str { .. } | Instr::StrSimd { .. })
                    {
                        store_ops += 1;
                    }
                    weighted_ops += 1;
                }
            }
        }
        for (si, &sub_s) in sub_starts.iter().enumerate() {
            let sub_e = sub_starts.get(si + 1).copied().unwrap_or(end_idx);
            let sub_start_off = decoded[sub_s].0;
            let sub_end_off = if sub_e < end_idx {
                decoded[sub_e].0
            } else {
                span_end
            };
            let mut insts = Vec::with_capacity(sub_e - sub_s);
            for &(ioff, _, ref mi) in &decoded[sub_s..sub_e - 1] {
                let is_term = matches!(
                    mi.reloc,
                    RelocExpect::Jump26 { .. }
                        | RelocExpect::Jump26Sret { .. }
                        | RelocExpect::SelfTailCall { .. }
                        | RelocExpect::TailBr { .. }
                        | RelocExpect::JumpTable { .. }
                ) || (mi.reloc == RelocExpect::None && mi.inst.is_terminator());
                if is_term {
                    bail!("terminator in middle of block at +{:#x}", ioff);
                }
                insts.push(mi.clone());
            }
            let (_, _, last) = &decoded[sub_e - 1];
            let last_is_noreturn_call = si + 1 == sub_starts.len()
                && match &last.reloc {
                    RelocExpect::Call26 { target, addend, .. }
                    | RelocExpect::Call26Sret { target, addend, .. } => {
                        effective_call_target(target, *addend).is_some_and(|t| {
                            is_effective_noreturn(&t, extra_noreturn, override_returning)
                        })
                    }
                    _ => false,
                };
            let last_is_term = matches!(
                last.reloc,
                RelocExpect::Jump26 { .. }
                    | RelocExpect::Jump26Sret { .. }
                    | RelocExpect::SelfTailCall { .. }
                    | RelocExpect::TailBr { .. }
                    | RelocExpect::JumpTable { .. }
            ) || last_is_noreturn_call
                || (last.reloc == RelocExpect::None && last.inst.is_terminator());
            let term = if last_is_term {
                Some(last.clone())
            } else {
                if si + 1 == sub_starts.len() && !valid_starts.contains(&sub_end_off) {
                    bail!(
                        "last block {} (+{:#x}..+{:#x}) falls off end of atom without terminator",
                        blocks.len(),
                        sub_start_off,
                        sub_end_off
                    );
                }
                insts.push(last.clone());
                None
            };
            blocks.push(FnMachBlock {
                start_off: sub_start_off,
                insts,
                term,
                is_unreachable: false,
            });
        }
    }

    let mut entry = blocks
        .iter()
        .position(|b| b.start_off == entry_off)
        .ok_or_else(|| anyhow::anyhow!("missing entry block at +{:#x}", entry_off))?;

    if !unreachable_blocks.is_empty() {
        for &ub in unreachable_blocks {
            if ub >= blocks.len() {
                bail!(
                    "unreachable_blocks index {} out of range (CFG has {} blocks)",
                    ub,
                    blocks.len()
                );
            }
            if ub == entry {
                bail!("unreachable_blocks cannot mark entry block {} unreachable", ub);
            }
            blocks[ub].insts.clear();
            blocks[ub].term = None;
            blocks[ub].is_unreachable = true;
        }
        let tmp_cfg = FnMachCfg {
            entry,
            entry_off,
            sym_sigs: Vec::new(),
            sret_syms: Vec::new(),
            blocks: blocks.clone(),
        };
        let succs = build_succs(&tmp_cfg)?;
        let mut reachable = vec![false; blocks.len()];
        let mut q = VecDeque::from([entry]);
        reachable[entry] = true;
        while let Some(u) = q.pop_front() {
            for &s in &succs[u] {
                if !reachable[s] {
                    reachable[s] = true;
                    q.push_back(s);
                }
            }
        }
        blocks = blocks
            .into_iter()
            .enumerate()
            .filter_map(|(i, b)| reachable[i].then_some(b))
            .collect();
        entry = blocks
            .iter()
            .position(|b| b.start_off == entry_off)
            .ok_or_else(|| anyhow::anyhow!("missing entry block at +{:#x} after pruning", entry_off))?;
    }

    if !deferred_missing_sigs.is_empty() {
        for b in &blocks {
            if b.is_unreachable {
                continue;
            }
            let mut ioff = b.start_off;
            for mi in &b.insts {
                if let Some(msg) = deferred_missing_sigs.get(&ioff) {
                    bail!("{msg}");
                }
                ioff += mi.byte_len();
            }
            if b.term.is_some() {
                if let Some(msg) = deferred_missing_sigs.get(&ioff) {
                    bail!("{msg}");
                }
            }
        }
    }

    let mut sret_set: BTreeSet<usize> = BTreeSet::new();
    for b in &blocks {
        for mi in &b.insts {
            if let RelocExpect::Call26Sret { sym_id, .. }
            | RelocExpect::SelfCall {
                sym_id,
                is_sret: true,
                ..
            } = mi.reloc
            {
                sret_set.insert(sym_id);
            }
        }
        if let Some(t) = &b.term {
            if let RelocExpect::Jump26Sret { sym_id, .. }
            | RelocExpect::Call26Sret { sym_id, .. }
            | RelocExpect::SelfTailCall {
                sym_id,
                is_sret: true,
                ..
            } = t.reloc
            {
                sret_set.insert(sym_id);
            }
        }
    }

    let mut cfg = FnMachCfg {
        entry,
        entry_off,
        sym_sigs,
        sret_syms: sret_set.into_iter().collect(),
        blocks,
    };
    super::liveness::split_undef_vreg_rmw_blocks(&mut cfg);
    Ok(cfg)
}

pub(crate) fn build_succs(cfg: &FnMachCfg) -> Result<Vec<Vec<usize>>> {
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
                let tgt = *off_to_bid.get(&term_off).ok_or_else(|| {
                    anyhow::anyhow!("missing fallthrough block at +{:#x}", term_off)
                })?;
                succs[bid].push(tgt);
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
            Some(FnMachInst {
                reloc: RelocExpect::JumpTable { cases },
                ..
            }) => {
                for &(_, tgt) in cases {
                    let tbid = *off_to_bid.get(&tgt).ok_or_else(|| {
                        anyhow::anyhow!("missing block for jumpTable target +{:#x}", tgt)
                    })?;
                    if !succs[bid].contains(&tbid) {
                        succs[bid].push(tbid);
                    }
                }
            }
            Some(mi) => match mi.inst {
                Instr::Ret(_) => {}
                Instr::B(imm) => {
                    let tgt = branch_target(term_off, imm);
                    let tbid = *off_to_bid.get(&tgt).ok_or_else(|| {
                        anyhow::anyhow!("missing block for branch target +{:#x}", tgt)
                    })?;
                    succs[bid].push(tbid);
                }
                Instr::BCond(_, imm) | Instr::Cbz { imm, .. } | Instr::Tbz { imm, .. } => {
                    let tgt = branch_target(term_off, imm);
                    let fall = term_off + 4;
                    let tbid = *off_to_bid.get(&tgt).ok_or_else(|| {
                        anyhow::anyhow!("missing block for branch target +{:#x}", tgt)
                    })?;
                    let fbid = *off_to_bid.get(&fall).ok_or_else(|| {
                        anyhow::anyhow!("missing block for fallthrough +{:#x}", fall)
                    })?;
                    succs[bid].push(tbid);
                    succs[bid].push(fbid);
                }
                other => bail!("unsupported terminator {:?} in block {}", other, bid),
            },
        }
    }
    Ok(succs)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::atoms::ParsedReloc;
    use crate::fn_lift::is_noreturn_symbol;

    fn words_to_bytes(words: &[u32]) -> Vec<u8> {
        words.iter().flat_map(|w| w.to_le_bytes()).collect()
    }

    #[test]
    fn trailing_bl_in_nonzero_block_becomes_cold_noreturn_and_something_went_wrong_detected() {
        assert!(is_noreturn_symbol(
            "_RNvNtCs1234_8bytemuck8internal20something_went_wrongNtB2_12PodCastError"
        ));

        // 0x00: cbz x0, +0x08  (jumps to cold block at 0x08)
        // 0x04: ret
        // 0x08: bl <unknown_panic_fn>  (at end of atom: off + 4 == 12, rid != 0)
        let bytes = words_to_bytes(&[
            0xb400_0040, // cbz x0, +8 -> 0x08
            0xd65f_03c0, // ret
            0x9400_0000, // bl (relocated)
        ]);
        let relocs = vec![ParsedReloc {
            offset: 8,
            kind: RelocKind::Call26,
            target: Some(TargetRef::Sym {
                name: "opaque_cold_helper".to_string(),
                weak: false,
            }),
            addend: 0,
        }];
        let cfg = build_fn_mach_cfg(&bytes, &relocs, &[], &IndirectSigs::default())
            .expect("trailing BL at atom end in rid != 0 should be treated as cold noreturn");
        assert!(
            cfg.blocks
                .iter()
                .any(|b| b.start_off == 8 && b.is_unreachable),
            "expected cold unreachable block for trailing BL at +0x8: {:?}",
            cfg.blocks
        );

        // Single-block atom (rid == 0) ending with BL must NOT be silently turned into cold trap.
        let single_bytes = words_to_bytes(&[0x9400_0000]);
        let single_relocs = vec![ParsedReloc {
            offset: 0,
            kind: RelocKind::Call26,
            target: Some(TargetRef::Sym {
                name: "opaque_cold_helper".to_string(),
                weak: false,
            }),
            addend: 0,
        }];
        let err = build_fn_mach_cfg(&single_bytes, &single_relocs, &[], &IndirectSigs::default());
        assert!(
            err.is_err(),
            "single-block trailing BL (rid == 0) should not become cold unreachable"
        );
    }

    #[test]
    fn got_adjacent_pair_and_split_relocs_build_expected_mach_cfg() {
        let weak_hook = TargetRef::Sym {
            name: "weak_hook".to_string(),
            weak: true,
        };
        let other_hook = TargetRef::Sym {
            name: "other_hook".to_string(),
            weak: true,
        };
        let bytes = words_to_bytes(&[
            0x9000_0008, // 0x00: adrp x8, #0 [AdrGotPage weak_hook]
            0xf940_0108, // 0x04: ldr x8, [x8] [Ld64GotLo12Nc weak_hook]  (adjacent GotPair)
            0x9000_0009, // 0x08: adrp x9, #0 [AdrGotPage other_hook]
            0xd503_201f, // 0x0c: nop (splits the second GOT pair)
            0xf940_0129, // 0x10: ldr x9, [x9] [Ld64GotLo12Nc other_hook] (split Ld64GotLo12)
            0x9400_0000, // 0x14: bl weak_hook (reuses weak_hook sym_id)
            0xd65f_03c0, // 0x18: ret
        ]);
        let relocs = vec![
            ParsedReloc {
                offset: 0x00,
                kind: RelocKind::AdrGotPage,
                target: Some(weak_hook.clone()),
                addend: 0,
            },
            ParsedReloc {
                offset: 0x04,
                kind: RelocKind::Ld64GotLo12Nc,
                target: Some(weak_hook.clone()),
                addend: 0,
            },
            ParsedReloc {
                offset: 0x08,
                kind: RelocKind::AdrGotPage,
                target: Some(other_hook.clone()),
                addend: 0,
            },
            ParsedReloc {
                offset: 0x10,
                kind: RelocKind::Ld64GotLo12Nc,
                target: Some(other_hook.clone()),
                addend: 0,
            },
            ParsedReloc {
                offset: 0x14,
                kind: RelocKind::Call26,
                target: Some(weak_hook.clone()),
                addend: 0,
            },
        ];
        let sigs = vec![CallSig {
            sym_id: 0,
            target: weak_hook.clone(),
            arg_count: 1,
            ret_count: 1,
            varg_count: 0,
            vret_count: 0,
            uses_sret: false,
            sret_override: None,
        }];
        let cfg = build_fn_mach_cfg(&bytes, &relocs, &sigs, &IndirectSigs::default()).unwrap();
        assert!(cfg.has_got_relocs());
        assert_eq!(cfg.sym_sigs.len(), 2);
        let insts = &cfg.blocks[0].insts;
        assert!(matches!(
            insts[0].reloc,
            RelocExpect::GotPair { rd: 8, sym_id: 0, .. }
        ));
        assert!(matches!(
            insts[1].reloc,
            RelocExpect::AdrGotPage { rd: Reg::Gpr(9), sym_id: 1, .. }
        ));
        assert!(matches!(
            insts[3].reloc,
            RelocExpect::Ld64GotLo12 { rt: Reg::Gpr(9), rn: Reg::Gpr(9), sym_id: 1, .. }
        ));
    }

    #[test]
    fn store_heavy_straight_line_block_auto_splits() {
        // 16 consecutive `stp xzr, xzr, [x0, #off]` stores + `ret` exceed MAX_STORES_PER_BLOCK.
        let mut words: Vec<u32> = (0..16u32)
            .map(|k| 0xa900_7c1f | ((2 * k) << 15))
            .collect();
        words.push(0xd65f_03c0); // ret
        let bytes = words_to_bytes(&words);
        let cfg = build_fn_mach_cfg_with_max_block(&bytes, &[], &[], &IndirectSigs::default(), 64)
            .unwrap();
        assert!(
            cfg.blocks.len() >= 2,
            "expected store-heavy block to auto-split into >=2 blocks, got {}",
            cfg.blocks.len()
        );
    }

    #[test]
    fn sp_stack_spills_do_not_trigger_store_split() {
        // 16 `stp x9, x10, [sp, #off]` frame spills + `ret` lower to SSA frame slots,
        // not heap `Op.store` chains, so they must remain in a single block under cap 64.
        let mut words: Vec<u32> = (0..16u32)
            .map(|k| 0xa900_2be9 | ((2 * k) << 15))
            .collect();
        words.push(0xd65f_03c0); // ret
        let bytes = words_to_bytes(&words);
        let cfg = build_fn_mach_cfg_with_max_block(&bytes, &[], &[], &IndirectSigs::default(), 64)
            .unwrap();
        assert_eq!(
            cfg.blocks.len(),
            1,
            "expected sp-relative stack spills not to split block, got {}",
            cfg.blocks.len()
        );
    }

    #[test]
    fn self_tail_call_b0_requires_entry_frame_while_frameless_stays_internal_loop() {
        let self_sig = CallSig {
            sym_id: 0,
            target: TargetRef::Atom {
                id_expr: "recAtomId".to_string(),
                sec_off: 0,
            },
            arg_count: 1,
            ret_count: 1,
            varg_count: 0,
            vret_count: 0,
            uses_sret: false,
            sret_override: None,
        };
        let framed_words = [
            0xa9bf_7bfdu32, // +0x00: stp x29, x30, [sp, #-16]!
            0xb400_0080,    // +0x04: cbz x0, +16 -> +0x14
            0xd100_0400,    // +0x08: sub x0, x0, #1
            0xa8c1_7bfd,    // +0x0c: ldp x29, x30, [sp], #16
            0x17ff_fffc,    // +0x10: b -16 -> +0x00
            0xa8c1_7bfd,    // +0x14: ldp x29, x30, [sp], #16
            0xd65f_03c0,    // +0x18: ret
        ];
        let framed_bytes = words_to_bytes(&framed_words);
        let framed_cfg = build_fn_mach_cfg_with_self(
            &framed_bytes,
            &[],
            &[],
            &IndirectSigs::default(),
            64,
            &BTreeSet::new(),
            &RodataStore::default(),
            Some(&self_sig),
        )
        .unwrap();
        assert!(framed_cfg.blocks.iter().any(|b| matches!(
            b.term.as_ref().map(|t| &t.reloc),
            Some(RelocExpect::SelfTailCall { arg_count: 1, is_sret: false, .. })
        )));

        let leaf_words = [
            0xb400_0060u32, // +0x00: cbz x0, +12 -> +0x0c
            0xd100_0400,    // +0x04: sub x0, x0, #1
            0x17ff_fffe,    // +0x08: b -8 -> +0x00
            0xd65f_03c0,    // +0x0c: ret
        ];
        let leaf_bytes = words_to_bytes(&leaf_words);
        let leaf_cfg = build_fn_mach_cfg_with_self(
            &leaf_bytes,
            &[],
            &[],
            &IndirectSigs::default(),
            64,
            &BTreeSet::new(),
            &RodataStore::default(),
            Some(&self_sig),
        )
        .unwrap();
        assert!(leaf_cfg.blocks.iter().all(|b| !matches!(
            b.term.as_ref().map(|t| &t.reloc),
            Some(RelocExpect::SelfTailCall { .. })
        )));
    }

    #[test]
    fn nonzero_call26_addend_and_multi_entry_offset_skip_inactive_copy() {
        let merged_words = [
            0x9100_0400u32, // +0x00: add x0, x0, #1
            0xd65f_03c0,    // +0x04: ret
            0x9100_0800,    // +0x08: add x0, x0, #2
            0xd65f_03c0,    // +0x0c: ret
        ];
        let merged_bytes = words_to_bytes(&merged_words);
        let cfg0 = build_fn_mach_cfg_ex(
            &merged_bytes,
            &[],
            &[],
            &IndirectSigs::default(),
            64,
            &BTreeSet::new(),
            &RodataStore::default(),
            None,
            0,
            &BTreeSet::new(),
        )
        .unwrap();
        assert_eq!(cfg0.entry_off, 0);
        assert_eq!(cfg0.blocks.len(), 1);
        assert_eq!(cfg0.blocks[0].start_off, 0);

        let cfg8 = build_fn_mach_cfg_ex(
            &merged_bytes,
            &[],
            &[],
            &IndirectSigs::default(),
            64,
            &BTreeSet::new(),
            &RodataStore::default(),
            None,
            8,
            &BTreeSet::new(),
        )
        .unwrap();
        assert_eq!(cfg8.entry_off, 8);
        assert_eq!(cfg8.blocks.len(), 1);
        assert_eq!(cfg8.blocks[0].start_off, 8);

        let caller_words = [
            0xa9bf_7bfdu32, // +0x00: stp x29, x30, [sp, #-16]!
            0x9400_0000,    // +0x04: bl merged+8
            0xa8c1_7bfd,    // +0x08: ldp x29, x30, [sp], #16
            0xd65f_03c0,    // +0x0c: ret
        ];
        let caller_bytes = words_to_bytes(&caller_words);
        let relocs = vec![ParsedReloc {
            offset: 0x04,
            kind: RelocKind::Call26,
            target: Some(TargetRef::Atom {
                id_expr: "mergedAtomId".to_string(),
                sec_off: 0,
            }),
            addend: 8,
        }];
        let sigs = vec![CallSig {
            sym_id: 0,
            target: TargetRef::Atom {
                id_expr: "mergedAtomId".to_string(),
                sec_off: 8,
            },
            arg_count: 1,
            ret_count: 1,
            varg_count: 0,
            vret_count: 0,
            uses_sret: false,
            sret_override: None,
        }];
        let caller_cfg = build_fn_mach_cfg(&caller_bytes, &relocs, &sigs, &IndirectSigs::default())
            .unwrap();
        assert!(matches!(
            &caller_cfg.blocks[0].insts[1].reloc,
            RelocExpect::Call26 {
                addend: 8,
                target: TargetRef::Atom { sec_off: 0, .. },
                ..
            }
        ));
    }

    #[test]
    fn unreachable_blocks_prunes_cold_slow_path_and_deferred_callee() {
        let words = [
            0xb400_0040u32, // +0x00: cbz x0, +8 -> +0x08
            0xd65f_03c0,    // +0x04: ret
            0xa9bf_7bfd,    // +0x08: stp x29, x30, [sp, #-16]!
            0x9400_0000,    // +0x0c: bl cold_free
            0xa8c1_7bfd,    // +0x10: ldp x29, x30, [sp], #16
            0xd65f_03c0,    // +0x14: ret
        ];
        let bytes = words_to_bytes(&words);
        let relocs = vec![ParsedReloc {
            offset: 0x0c,
            kind: RelocKind::Call26,
            target: Some(TargetRef::Sym {
                name: "cold_free".to_string(),
                weak: false,
            }),
            addend: 0,
        }];
        let ub = BTreeSet::from([2usize]);
        let cfg = build_fn_mach_cfg_ex(
            &bytes,
            &relocs,
            &[],
            &IndirectSigs::default(),
            64,
            &BTreeSet::new(),
            &RodataStore::default(),
            None,
            0,
            &ub,
        )
        .unwrap();
        assert_eq!(cfg.blocks.len(), 3);
        assert!(cfg.blocks[2].is_unreachable);
        assert!(cfg.blocks[2].insts.is_empty());
    }

    #[test]
    fn unreachable_blocks_prunes_unsupported_cold_insn() {
        let words = [
            0xb400_0040u32, // +0x00: cbz x0, +8 -> +0x08
            0xd65f_03c0,    // +0x04: ret
            0xd920_0908,    // +0x08: stg x8, [x8] (unsupported MTE leaf insn in cold block)
            0xd65f_03c0,    // +0x0c: ret
        ];
        let bytes = words_to_bytes(&words);
        // Without marking block 2 unreachable, lifting fails with unsupported leaf instruction.
        assert!(build_fn_mach_cfg_ex(
            &bytes,
            &[],
            &[],
            &IndirectSigs::default(),
            64,
            &BTreeSet::new(),
            &RodataStore::default(),
            None,
            0,
            &BTreeSet::new(),
        )
        .is_err());
        // Marking block 2 unreachable prunes it cleanly.
        let ub = BTreeSet::from([2usize]);
        let cfg = build_fn_mach_cfg_ex(
            &bytes,
            &[],
            &[],
            &IndirectSigs::default(),
            64,
            &BTreeSet::new(),
            &RodataStore::default(),
            None,
            0,
            &ub,
        )
        .unwrap();
        assert_eq!(cfg.blocks.len(), 3);
        assert!(cfg.blocks[2].is_unreachable);
        assert!(cfg.blocks[2].insts.is_empty());
    }

    #[test]
    fn override_returning_suppresses_noreturn_heuristic_for_explicit_call_sigs() {
        let abort_sym = TargetRef::Sym {
            name: "_ZN4redb16WriteTransaction5abort17h0123456789abcdefE".to_string(),
            weak: false,
        };
        let loc_sym = TargetRef::Sym {
            name: "_ZN4core6option15Option$LT$T$GT$14unwrap_or_else17h5panic8location8LocationE"
                .to_string(),
            weak: false,
        };
        let real_panic = TargetRef::Sym {
            name: "rust_begin_unwind".to_string(),
            weak: false,
        };
        assert!(is_noreturn_target(&abort_sym));
        assert!(is_noreturn_target(&loc_sym));
        assert!(is_noreturn_target(&real_panic));

        // +0x00: stp x29, x30, [sp, #-16]!
        // +0x04: cbz x0, +0x14 (-> +0x18, real panic cold block)
        // +0x08: bl WriteTransaction::abort
        // +0x0c: bl ...5panic8location8Location...
        // +0x10: ldp x29, x30, [sp], #16
        // +0x14: ret
        // +0x18: bl rust_begin_unwind
        let words = [
            0xa9bf_7bfdu32,
            0xb400_00a0,
            0x9400_0000,
            0x9400_0000,
            0xa8c1_7bfd,
            0xd65f_03c0,
            0x9400_0000,
        ];
        let bytes = words_to_bytes(&words);
        let relocs = vec![
            ParsedReloc {
                offset: 0x08,
                kind: RelocKind::Call26,
                target: Some(abort_sym.clone()),
                addend: 0,
            },
            ParsedReloc {
                offset: 0x0c,
                kind: RelocKind::Call26,
                target: Some(loc_sym.clone()),
                addend: 0,
            },
            ParsedReloc {
                offset: 0x18,
                kind: RelocKind::Call26,
                target: Some(real_panic.clone()),
                addend: 0,
            },
        ];
        let sigs = vec![
            CallSig {
                sym_id: 0,
                target: abort_sym.clone(),
                arg_count: 1,
                ret_count: 1,
                varg_count: 0,
                vret_count: 0,
                uses_sret: false,
                sret_override: None,
            },
            CallSig {
                sym_id: 1,
                target: loc_sym.clone(),
                arg_count: 1,
                ret_count: 1,
                varg_count: 0,
                vret_count: 0,
                uses_sret: false,
                sret_override: None,
            },
        ];

        // Without override_returning, the block starting at +0x08 is classified cold/unreachable
        // by the `"abort"` substring heuristic.
        let cfg_default = build_fn_mach_cfg_ex(
            &bytes,
            &relocs,
            &sigs,
            &IndirectSigs::default(),
            64,
            &BTreeSet::new(),
            &RodataStore::default(),
            None,
            0,
            &BTreeSet::new(),
        )
        .unwrap();
        let blk08_default = cfg_default
            .blocks
            .iter()
            .find(|b| b.start_off == 0x08)
            .unwrap();
        assert!(blk08_default.is_unreachable);

        // With override_returning containing both explicit --call-sig targets, both calls remain
        // ordinary returning Call26 instructions while un-overridden rust_begin_unwind stays cold.
        let overrides = BTreeSet::from([abort_sym.clone(), loc_sym.clone()]);
        let cfg_over = build_fn_mach_cfg_with_overrides(
            &bytes,
            &relocs,
            &sigs,
            &IndirectSigs::default(),
            64,
            &BTreeSet::new(),
            &overrides,
            &RodataStore::default(),
            None,
            0,
            &BTreeSet::new(),
        )
        .unwrap();
        let blk08_over = cfg_over
            .blocks
            .iter()
            .find(|b| b.start_off == 0x08)
            .unwrap();
        assert!(!blk08_over.is_unreachable);
        assert!(matches!(
            &blk08_over.insts[0].reloc,
            RelocExpect::Call26 { target, .. } if target == &abort_sym
        ));
        assert!(matches!(
            &blk08_over.insts[1].reloc,
            RelocExpect::Call26 { target, .. } if target == &loc_sym
        ));
        assert!(matches!(
            blk08_over.term.as_ref().map(|m| &m.inst),
            Some(Instr::Ret { .. })
        ));
        let blk18_over = cfg_over
            .blocks
            .iter()
            .find(|b| b.start_off == 0x18)
            .unwrap();
        assert!(blk18_over.is_unreachable);

        // Explicit extra_noreturn (e.g. user --noreturn) still takes precedence over override_returning.
        let extra = BTreeSet::from([abort_sym.clone()]);
        let cfg_extra = build_fn_mach_cfg_with_overrides(
            &bytes,
            &relocs,
            &sigs,
            &IndirectSigs::default(),
            64,
            &extra,
            &overrides,
            &RodataStore::default(),
            None,
            0,
            &BTreeSet::new(),
        )
        .unwrap();
        let blk08_extra = cfg_extra
            .blocks
            .iter()
            .find(|b| b.start_off == 0x08)
            .unwrap();
        assert!(blk08_extra.is_unreachable);

        // Tail-call Jump26 to an overridden `"abort"` target stays reachable as a tail call.
        let tail_words = [
            0xb400_0040u32, // +0x00: cbz x0, +8 -> +0x08
            0xd65f_03c0,    // +0x04: ret
            0x1400_0000,    // +0x08: b WriteTransaction::abort
        ];
        let tail_bytes = words_to_bytes(&tail_words);
        let tail_relocs = vec![ParsedReloc {
            offset: 0x08,
            kind: RelocKind::Jump26,
            target: Some(abort_sym.clone()),
            addend: 0,
        }];
        let tail_cfg = build_fn_mach_cfg_with_overrides(
            &tail_bytes,
            &tail_relocs,
            &sigs[..1],
            &IndirectSigs::default(),
            64,
            &BTreeSet::new(),
            &overrides,
            &RodataStore::default(),
            None,
            0,
            &BTreeSet::new(),
        )
        .unwrap();
        let tail_blk = tail_cfg
            .blocks
            .iter()
            .find(|b| b.start_off == 0x08)
            .unwrap();
        assert!(!tail_blk.is_unreachable);
        assert!(matches!(
            tail_blk.term.as_ref().map(|m| &m.reloc),
            Some(RelocExpect::Jump26 { target, .. }) if target == &abort_sym
        ));
    }

    #[test]
    fn cyclic_cold_drop_loop_shrink_wrap_pruned_and_infinite_loop_preserved() {
        // 1. Expanded `is_noreturn_symbol` coverage.
        for sym in [
            "abort_with_zero_code",
            "std::rt::begin_panic",
            "core::result::unwrap",
            "core::panicking::panic_bounds_check",
            "__stack_chk_fail",
            "llvm.trap",
        ] {
            assert!(
                is_noreturn_symbol(sym),
                "expected `{sym}` to be recognized as noreturn"
            );
        }

        // 2. Shrink-wrapped cold path with a cyclic drop loop ending in `abort_with_zero_code`:
        //   +0x00: cbz x0, +0x08        (fast path falls through to ret; cold path enters +0x08)
        //   +0x04: ret
        //   +0x08: sub sp, sp, #32      (shrink-wrapped cold prologue)
        //   +0x0c: subs x1, x1, #1      (cyclic drop-loop header)
        //   +0x10: b.ne -0x04 (-> +0x0c)
        //   +0x14: bl abort_with_zero_code
        let cold_loop_words = [
            0xb400_0040u32, // +0x00: cbz x0, +8 -> +0x08
            0xd65f_03c0,    // +0x04: ret
            0xd100_83ff,    // +0x08: sub sp, sp, #32
            0xf100_0421,    // +0x0c: subs x1, x1, #1
            0x54ff_ffe1,    // +0x10: b.ne -4 -> +0x0c
            0x9400_0000,    // +0x14: bl abort_with_zero_code
        ];
        let cold_loop_bytes = words_to_bytes(&cold_loop_words);
        let abort_sym = TargetRef::Sym {
            name: "abort_with_zero_code".into(),
            weak: false,
        };
        let relocs = vec![ParsedReloc {
            offset: 0x14,
            kind: RelocKind::Call26,
            target: Some(abort_sym.clone()),
            addend: 0,
        }];
        let cfg = build_fn_mach_cfg_with_overrides(
            &cold_loop_bytes,
            &relocs,
            &[],
            &IndirectSigs::default(),
            64,
            &BTreeSet::new(),
            &BTreeSet::new(),
            &RodataStore::default(),
            None,
            0,
            &BTreeSet::new(),
        )
        .unwrap();
        let cold_blk = cfg.blocks.iter().find(|b| b.start_off == 0x08).unwrap();
        assert!(
            cold_blk.is_unreachable,
            "shrink-wrapped cyclic drop-loop entry at +0x08 should be marked cold/unreachable"
        );
        // Inner drop-loop header (+0x0c) and panic call (+0x14) must be pruned behind +0x08.
        assert!(cfg.blocks.iter().all(|b| b.start_off != 0x0c && b.start_off != 0x14));

        // Frame inference succeeds cleanly (no conflicting spOff from the cold `sub sp, sp, #32`).
        let layout =
            crate::fn_lift::frame::infer_frame_layout(&cfg, 0, &[]).expect("frame layout should succeed");
        assert_eq!(layout.frame_size, 0);

        // Respecting `override_returning`: if `abort_with_zero_code` is overridden as returning
        // and followed by `ret`, it must NOT be treated as cold.
        let mut over_words = cold_loop_words.to_vec();
        over_words.push(0x9100_83ff); // +0x18: add sp, sp, #32
        over_words.push(0xd65f_03c0); // +0x1c: ret
        let over_bytes = words_to_bytes(&over_words);
        let overrides = BTreeSet::from([abort_sym.clone()]);
        let sigs = vec![CallSig {
            sym_id: 0,
            target: abort_sym,
            arg_count: 0,
            ret_count: 0,
            varg_count: 0,
            vret_count: 0,
            uses_sret: false,
            sret_override: None,
        }];
        let cfg_over = build_fn_mach_cfg_with_overrides(
            &over_bytes,
            &relocs,
            &sigs,
            &IndirectSigs::default(),
            64,
            &BTreeSet::new(),
            &overrides,
            &RodataStore::default(),
            None,
            0,
            &BTreeSet::new(),
        )
        .unwrap();
        let over_blk = cfg_over.blocks.iter().find(|b| b.start_off == 0x08).unwrap();
        assert!(
            !over_blk.is_unreachable,
            "override_returning must preserve block when target is overridden"
        );

        // 3. Intentional infinite loop (no path to any cold terminator) must be preserved.
        let inf_words = [
            0xb400_0040u32, // +0x00: cbz x0, +8 -> +0x08
            0xd65f_03c0,    // +0x04: ret
            0xd503_201f,    // +0x08: nop
            0x17ff_ffff,    // +0x0c: b -4 -> +0x08
        ];
        let inf_bytes = words_to_bytes(&inf_words);
        let inf_cfg = build_fn_mach_cfg_with_overrides(
            &inf_bytes,
            &[],
            &[],
            &IndirectSigs::default(),
            64,
            &BTreeSet::new(),
            &BTreeSet::new(),
            &RodataStore::default(),
            None,
            0,
            &BTreeSet::new(),
        )
        .unwrap();
        let inf_blk = inf_cfg.blocks.iter().find(|b| b.start_off == 0x08).unwrap();
        assert!(
            !inf_blk.is_unreachable,
            "intentional infinite loop with no cold terminator must be preserved"
        );

        // 4. Genuine `conflicting spOff` error includes `--unreachable-block <bid>` hint.
        let conflict_words = [
            0xb400_0060u32, // +0x00: cbz x0, +12 -> +0x0c (sp_off = 0)
            0xd100_43ff,    // +0x04: sub sp, sp, #16    (sp_off = -16)
            0x1400_0001,    // +0x08: b +4 -> +0x0c
            0xd65f_03c0,    // +0x0c: ret                (conflicting sp_off: 0 vs -16)
        ];
        let conflict_bytes = words_to_bytes(&conflict_words);
        let conflict_cfg = build_fn_mach_cfg_with_overrides(
            &conflict_bytes,
            &[],
            &[],
            &IndirectSigs::default(),
            64,
            &BTreeSet::new(),
            &BTreeSet::new(),
            &RodataStore::default(),
            None,
            0,
            &BTreeSet::new(),
        )
        .unwrap();
        let err = crate::fn_lift::frame::infer_frame_layout(&conflict_cfg, 0, &[])
            .unwrap_err()
            .to_string();
        assert!(
            err.contains("conflicting spOff at block") && err.contains("--unreachable-block "),
            "expected --unreachable-block hint in conflicting spOff error, got: {err}"
        );
    }
}
