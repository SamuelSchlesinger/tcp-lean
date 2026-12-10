// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Automatic AArch64 jump-table recovery for Clang/LLVM `switch` dispatch idioms:
//! - **Pattern A1**: compact `.rodata` byte/halfword offset table (`ldrb`/`ldrh`/`ldrsb`/`ldrsh`)
//!   + `adr` + `add xB, xB, xO, lsl #2` (or `sxtw`/`uxtw` extended add) + `br xB`
//!   + dominating bounds check (with LICM-hoisted table base support).
//! - **Pattern A2**: wide `.rodata` word/dword offset table (`ldrsw`/`ldr`) + `adr` + `add` + `br`.
//! - **Pattern B**: inline computed-goto (`adr` + `add xB, xB, xIdx, lsl #k` + `br xB`)
//!   + dominating bounds check `0..=N`.

use super::mach_cfg::{branch_target, is_trap_word};
use crate::atoms::{ParsedReloc, RelocKind, RodataStore, TargetRef};
use crate::decode::{
    AddrMode, AddSubOp, BitfieldOp, CondCode, ExtendType, Instr, LogicalOp, MemWidth, MoveWideOp,
    Reg, RegWidth, ShiftType, decode_leaf_word,
};
use std::collections::{BTreeMap, BTreeSet};

const MAX_JT_ENTRIES: u64 = 1024;

#[derive(Debug, Default, Clone)]
pub(super) struct RecoveredJumpTables {
    /// `adr` byte offset -> resolved `anchor_off` within the atom.
    pub(super) adr_anchors: BTreeMap<usize, usize>,
    /// `br` byte offset -> deduplicated `(k, tgt_off)` table entries.
    pub(super) jump_tables: BTreeMap<usize, Vec<(u64, usize)>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum TargetSrc {
    FromTable {
        target: TargetRef,
        addend: i64,
        mw: MemWidth,
        signed: bool,
        rw: RegWidth,
        max_idx: Option<u64>,
        elem_stride_shift: u8,
    },
    InlineIdx {
        max_idx: u64,
        extra_shift: u8,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum JtVal {
    Unknown,
    Const(u64),
    RodataPage(TargetRef, i64),
    RodataAddr(TargetRef, i64),
    RodataIndexed {
        target: TargetRef,
        addend: i64,
        max_idx: Option<u64>,
        stride_shift: u8,
    },
    CodeAnchor {
        adr_off: usize,
        anchor_off: usize,
    },
    ShiftedIdx {
        max_idx: Option<u64>,
        extra_shift: u8,
    },
    TableLoad {
        target: TargetRef,
        addend: i64,
        mw: MemWidth,
        signed: bool,
        rw: RegWidth,
        max_idx: Option<u64>,
        elem_stride_shift: u8,
    },
    CodeTarget {
        adr_off: usize,
        anchor_off: usize,
        add_shift: u8,
        add_ext: Option<ExtendType>,
        src: TargetSrc,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct LastCmp {
    w: RegWidth,
    reg: u8,
    imm: u64,
}

/// Simple copy/mask alias invariant: `X[reg] == X[root] & mask`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct RegAlias {
    root: u8,
    mask: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct JtState {
    vals: [JtVal; 31],
    /// Upper bound on the full 64-bit unsigned value of `X[i]`.
    u_bounds: [Option<u64>; 31],
    /// Upper bound on the low 32-bit unsigned value of `W[i]` (`X[i] & 0xffff_ffff`), tracked
    /// separately so `W32` comparisons never narrow bits `32..63` of `X[i]`.
    w32_bounds: [Option<u32>; 31],
    /// Copy/mask alias relation `X[i] == X[root] & mask` for bound propagation across
    /// `mov`/`and`/`uxtb`/`uxth` chains.
    aliases: [Option<RegAlias>; 31],
    last_cmp: Option<LastCmp>,
}

impl JtState {
    fn entry() -> Self {
        Self {
            vals: std::array::from_fn(|_| JtVal::Unknown),
            u_bounds: [None; 31],
            w32_bounds: [None; 31],
            aliases: [None; 31],
            last_cmp: None,
        }
    }

    fn join_with(&mut self, other: &Self) -> bool {
        let mut changed = false;
        for i in 0..31 {
            if self.vals[i] != other.vals[i] && self.vals[i] != JtVal::Unknown {
                self.vals[i] = JtVal::Unknown;
                changed = true;
            }
            let nb = match (self.u_bounds[i], other.u_bounds[i]) {
                (Some(a), Some(b)) => Some(a.max(b)),
                _ => None,
            };
            if self.u_bounds[i] != nb {
                self.u_bounds[i] = nb;
                changed = true;
            }
            let nb32 = match (self.w32_bounds[i], other.w32_bounds[i]) {
                (Some(a), Some(b)) => Some(a.max(b)),
                _ => None,
            };
            if self.w32_bounds[i] != nb32 {
                self.w32_bounds[i] = nb32;
                changed = true;
            }
            if self.aliases[i] != other.aliases[i] && self.aliases[i].is_some() {
                self.aliases[i] = None;
                changed = true;
            }
        }
        if self.last_cmp != other.last_cmp && self.last_cmp.is_some() {
            self.last_cmp = None;
            changed = true;
        }
        changed
    }

    /// Resolve the canonical `(root, mask)` for `X[src] & mask`.
    fn resolve_alias(&self, src: Reg, mask: u64) -> Option<RegAlias> {
        let Reg::Gpr(s) = src else { return None };
        if s >= 31 {
            return None;
        }
        match self.aliases[s as usize] {
            Some(a) => Some(RegAlias {
                root: a.root,
                mask: a.mask & mask,
            }),
            None => Some(RegAlias { root: s, mask }),
        }
    }

    /// Compute the tightest sound 64-bit unsigned upper bound for `X[alias.root] & alias.mask`
    /// using `alias.root` and any sibling register whose alias mask covers `alias.mask`.
    fn alias_bound(&self, alias: RegAlias) -> Option<u64> {
        let mut best: Option<u64> = if alias.mask < u64::MAX {
            Some(alias.mask)
        } else {
            None
        };
        let mut consider = |b: Option<u64>| {
            if let Some(v) = b {
                let clamped = v.min(alias.mask);
                best = Some(best.map_or(clamped, |cur| cur.min(clamped)));
            }
        };
        if alias.mask <= u32::MAX as u64 {
            consider(self.get_bound_w32(Reg::Gpr(alias.root)).map(u64::from));
        } else {
            consider(self.get_bound(Reg::Gpr(alias.root)));
        }
        for k in 0..31u8 {
            if let Some(ak) = self.aliases[k as usize] {
                if ak.root == alias.root && (alias.mask & ak.mask) == alias.mask {
                    if alias.mask <= u32::MAX as u64 {
                        consider(self.get_bound_w32(Reg::Gpr(k)).map(u64::from));
                    } else {
                        consider(self.get_bound(Reg::Gpr(k)));
                    }
                }
            }
        }
        best
    }

    /// Before overwriting `reg`, re-root any dependent aliases whose `root == reg` to a
    /// surviving register with a covering mask, or clear them if none exists.
    fn invalidate_aliases_of(&mut self, reg: u8) {
        let mut new_root: Option<(u8, u64)> = None;
        for k in 0..31u8 {
            if k == reg {
                continue;
            }
            if let Some(ak) = self.aliases[k as usize] {
                if ak.root == reg {
                    let better = match new_root {
                        None => true,
                        Some((_, best_mask)) => ak.mask.count_ones() > best_mask.count_ones(),
                    };
                    if better {
                        new_root = Some((k, ak.mask));
                    }
                }
            }
        }
        if let Some((k, mk)) = new_root {
            self.aliases[k as usize] = None;
            for j in 0..31u8 {
                if j == reg || j == k {
                    continue;
                }
                if let Some(aj) = self.aliases[j as usize] {
                    if aj.root == reg {
                        if (aj.mask & mk) == aj.mask {
                            self.aliases[j as usize] = Some(RegAlias {
                                root: k,
                                mask: aj.mask,
                            });
                        } else {
                            self.aliases[j as usize] = None;
                        }
                    }
                }
            }
        }
    }

    fn set_reg_bounds_alias(
        &mut self,
        r: Reg,
        val: JtVal,
        u_bound: Option<u64>,
        w32_bound: Option<u32>,
        alias: Option<RegAlias>,
    ) {
        if let Reg::Gpr(idx) = r {
            if idx < 31 {
                self.invalidate_aliases_of(idx);
                self.vals[idx as usize] = val;
                self.u_bounds[idx as usize] = u_bound;
                let derived32 = u_bound.and_then(|b| u32::try_from(b).ok());
                self.w32_bounds[idx as usize] = match (w32_bound, derived32) {
                    (Some(a), Some(b)) => Some(a.min(b)),
                    (Some(a), None) => Some(a),
                    (None, Some(b)) => Some(b),
                    (None, None) => None,
                };
                self.aliases[idx as usize] = alias.filter(|a| a.root != idx);
                if self.last_cmp.is_some_and(|c| c.reg == idx) {
                    self.last_cmp = None;
                }
            }
        }
    }

    fn set_reg(&mut self, r: Reg, val: JtVal, u_bound: Option<u64>) {
        self.set_reg_bounds_alias(r, val, u_bound, None, None);
    }

    fn get_val(&self, r: Reg) -> &JtVal {
        match r {
            Reg::Gpr(idx) if idx < 31 => &self.vals[idx as usize],
            _ => &JtVal::Unknown,
        }
    }

    fn get_bound(&self, r: Reg) -> Option<u64> {
        match r {
            Reg::Gpr(idx) if idx < 31 => self.u_bounds[idx as usize],
            Reg::Xzr => Some(0),
            _ => None,
        }
    }

    fn get_bound_w32(&self, r: Reg) -> Option<u32> {
        match r {
            Reg::Gpr(idx) if idx < 31 => {
                let b32 = self.w32_bounds[idx as usize];
                let from64 = self.u_bounds[idx as usize].and_then(|b| u32::try_from(b).ok());
                match (b32, from64) {
                    (Some(a), Some(b)) => Some(a.min(b)),
                    (Some(a), None) => Some(a),
                    (None, Some(b)) => Some(b),
                    (None, None) => None,
                }
            }
            Reg::Xzr => Some(0),
            _ => None,
        }
    }

    /// Return a sound unsigned upper bound on the extended 64-bit value of `r` under `ext`.
    fn get_bound_for_ext(&self, r: Reg, ext: ExtendType) -> Option<u64> {
        match ext {
            ExtendType::UXTW => self.get_bound_w32(r).map(u64::from),
            ExtendType::SXTW => self
                .get_bound_w32(r)
                .filter(|&b| b <= i32::MAX as u32)
                .map(u64::from),
            ExtendType::UXTX | ExtendType::SXTX => self.get_bound(r),
            _ => None,
        }
    }

    fn tighten_single_u64(&mut self, reg: u8, max_val: u64) {
        if reg < 31 {
            self.u_bounds[reg as usize] = Some(match self.u_bounds[reg as usize] {
                Some(cur) => cur.min(max_val),
                None => max_val,
            });
            if let Ok(max32) = u32::try_from(max_val) {
                self.w32_bounds[reg as usize] = Some(match self.w32_bounds[reg as usize] {
                    Some(cur) => cur.min(max32),
                    None => max32,
                });
            }
        }
    }

    fn tighten_single_w32(&mut self, reg: u8, max_val: u32) {
        if reg < 31 {
            self.w32_bounds[reg as usize] = Some(match self.w32_bounds[reg as usize] {
                Some(cur) => cur.min(max_val),
                None => max_val,
            });
            // Only narrow the full 64-bit bound if upper 32 bits are already proven zero.
            if let Some(cur64) = self.u_bounds[reg as usize] {
                if cur64 <= u32::MAX as u64 {
                    self.u_bounds[reg as usize] = Some(cur64.min(u64::from(max_val)));
                }
            }
        }
    }

    fn tighten_bound_u64(&mut self, reg: u8, max_val: u64) {
        if reg >= 31 {
            return;
        }
        self.tighten_single_u64(reg, max_val);
        for j in 0..31u8 {
            if j == reg {
                continue;
            }
            if let Some(aj) = self.aliases[j as usize] {
                if aj.root == reg {
                    self.tighten_single_u64(j, max_val.min(aj.mask));
                }
            }
        }
        if let Some(ar) = self.aliases[reg as usize] {
            if ar.mask == u64::MAX {
                self.tighten_single_u64(ar.root, max_val);
            } else if ar.mask == 0xffff_ffff {
                if let Ok(max32) = u32::try_from(max_val) {
                    self.tighten_single_w32(ar.root, max32);
                }
            }
            for j in 0..31u8 {
                if j == reg || j == ar.root {
                    continue;
                }
                if let Some(aj) = self.aliases[j as usize] {
                    if aj.root == ar.root && (aj.mask & ar.mask) == aj.mask {
                        self.tighten_single_u64(j, max_val.min(aj.mask));
                    }
                }
            }
        }
    }

    fn tighten_bound_w32(&mut self, reg: u8, max_val: u32) {
        if reg >= 31 {
            return;
        }
        self.tighten_single_w32(reg, max_val);
        let max64 = u64::from(max_val);
        for j in 0..31u8 {
            if j == reg {
                continue;
            }
            if let Some(aj) = self.aliases[j as usize] {
                if aj.root == reg {
                    if aj.mask <= u32::MAX as u64 {
                        self.tighten_single_u64(j, max64.min(aj.mask));
                    } else {
                        self.tighten_single_w32(j, max_val);
                    }
                }
            }
        }
        if let Some(ar) = self.aliases[reg as usize] {
            let eff_mask = ar.mask & 0xffff_ffff;
            if eff_mask == 0xffff_ffff {
                self.tighten_single_w32(ar.root, max_val);
            }
            for j in 0..31u8 {
                if j == reg || j == ar.root {
                    continue;
                }
                if let Some(aj) = self.aliases[j as usize] {
                    if aj.root == ar.root {
                        if (aj.mask & eff_mask) == aj.mask {
                            self.tighten_single_u64(j, max64.min(aj.mask));
                        } else if ((aj.mask & 0xffff_ffff) & eff_mask) == (aj.mask & 0xffff_ffff) {
                            self.tighten_single_w32(j, max_val);
                        }
                    }
                }
            }
        }
    }

    fn clobber_call(&mut self) {
        for i in 0..=18u8 {
            self.set_reg(Reg::Gpr(i), JtVal::Unknown, None);
        }
        self.set_reg(Reg::Gpr(30), JtVal::Unknown, None);
        self.last_cmp = None;
    }
}

/// On AArch64, every 32-bit `W` write zeroes bits `32..63` of the destination `X` register.
fn w32_default_ub(w: RegWidth) -> Option<u64> {
    if w == RegWidth::W32 {
        Some(u32::MAX as u64)
    } else {
        None
    }
}

fn load_ub(mw: MemWidth, signed: bool, rw: RegWidth) -> Option<u64> {
    match (mw, signed, rw) {
        (MemWidth::B8, false, _) => Some(255),
        (MemWidth::H16, false, _) => Some(65535),
        (_, _, RegWidth::W32) => Some(u32::MAX as u64),
        _ => None,
    }
}

fn atomic_mem_ub(sz: MemWidth) -> Option<u64> {
    match sz {
        MemWidth::B8 => Some(255),
        MemWidth::H16 => Some(65535),
        MemWidth::W32 => Some(u32::MAX as u64),
        MemWidth::X64 => None,
    }
}

fn mem_width_bytes(mw: MemWidth) -> usize {
    match mw {
        MemWidth::B8 => 1,
        MemWidth::H16 => 2,
        MemWidth::W32 => 4,
        MemWidth::X64 => 8,
    }
}

fn read_table_entry_k(
    table: &[u8],
    byte_off: usize,
    mw: MemWidth,
    signed: bool,
    rw: RegWidth,
    add_ext: Option<ExtendType>,
) -> Option<u64> {
    let elem_sz = mem_width_bytes(mw);
    let end = byte_off.checked_add(elem_sz)?;
    if end > table.len() {
        return None;
    }
    let slice = &table[byte_off..end];
    let (v32, v64): (u32, u64) = match (mw, signed) {
        (MemWidth::B8, false) => {
            let b = slice[0];
            (b as u32, b as u64)
        }
        (MemWidth::B8, true) => {
            let b = slice[0] as i8;
            (b as i32 as u32, b as i64 as u64)
        }
        (MemWidth::H16, false) => {
            let h = u16::from_le_bytes([slice[0], slice[1]]);
            (h as u32, h as u64)
        }
        (MemWidth::H16, true) => {
            let h = i16::from_le_bytes([slice[0], slice[1]]);
            (h as i32 as u32, h as i64 as u64)
        }
        (MemWidth::W32, false) => {
            let w = u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]);
            (w, w as u64)
        }
        (MemWidth::W32, true) => {
            let w = i32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]);
            (w as u32, w as i64 as u64)
        }
        (MemWidth::X64, _) => {
            let x = u64::from_le_bytes([
                slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
            ]);
            (x as u32, x)
        }
    };
    let k = match add_ext {
        None => match rw {
            RegWidth::W64 => v64,
            RegWidth::W32 => v32 as u64,
        },
        Some(ExtendType::UXTW) => v32 as u64,
        Some(ExtendType::SXTW) => (v32 as i32) as i64 as u64,
        Some(ExtendType::UXTX | ExtendType::SXTX) => match rw {
            RegWidth::W64 => v64,
            RegWidth::W32 => v32 as u64,
        },
        Some(_) => return None,
    };
    Some(k)
}

fn materialize_jump_table(
    bytes_len: usize,
    rodata: &RodataStore,
    rodata_reloc_offsets: &BTreeMap<String, BTreeSet<usize>>,
    anchor_off: usize,
    add_shift: u8,
    add_ext: Option<ExtendType>,
    src: &TargetSrc,
) -> Option<Vec<(u64, usize)>> {
    if add_shift >= 64 || anchor_off >= bytes_len || anchor_off % 4 != 0 {
        return None;
    }
    let mut seen_k = BTreeSet::new();
    let mut cases = Vec::new();
    match src {
        TargetSrc::FromTable {
            target,
            addend,
            mw,
            signed,
            rw,
            max_idx,
            elem_stride_shift,
        } => {
            if *elem_stride_shift >= 8 {
                return None;
            }
            let full_table = rodata.lookup(target, *addend)?;
            let stride = 1usize << (*elem_stride_shift as usize);
            let elem_sz = mem_width_bytes(*mw);
            // When multiple tables share one `.rodata` atom at distinct relocation offsets,
            // cap the table slice at the next higher relocation offset targeting the same
            // `.rodata` atom so entries belonging to a subsequent table are never read.
            let table = rodata
                .resolve_offset(target, *addend)
                .and_then(|(ident, cur_off)| {
                    rodata_reloc_offsets
                        .get(ident)
                        .and_then(|offs| offs.range((cur_off + 1)..).next().copied())
                        .map(|next_off| next_off - cur_off)
                })
                .filter(|&cap| cap >= elem_sz && cap < full_table.len())
                .map_or(full_table, |cap| &full_table[..cap]);
            if table.len() < elem_sz {
                return None;
            }
            let table_count = (table.len() - elem_sz) / stride + 1;
            let count = match *max_idx {
                Some(m) if m < MAX_JT_ENTRIES && (m as usize) + 1 <= table_count => {
                    (m as usize) + 1
                }
                _ if table_count <= MAX_JT_ENTRIES as usize => table_count,
                _ => return None,
            };
            for i in 0..count {
                let byte_off = i * stride;
                let k = read_table_entry_k(table, byte_off, *mw, *signed, *rw, add_ext)?;
                let shifted = k.wrapping_shl(add_shift as u32);
                let tgt_u64 = (anchor_off as u64).wrapping_add(shifted);
                if tgt_u64 >= bytes_len as u64 || tgt_u64 % 4 != 0 {
                    return None;
                }
                if seen_k.insert(k) {
                    cases.push((k, tgt_u64 as usize));
                }
            }
        }
        TargetSrc::InlineIdx {
            max_idx,
            extra_shift,
        } => {
            if *max_idx >= MAX_JT_ENTRIES || *extra_shift >= 64 {
                return None;
            }
            let count = (*max_idx as usize) + 1;
            for i in 0..count {
                let raw = (i as u64).wrapping_shl(*extra_shift as u32);
                let k = match add_ext {
                    None | Some(ExtendType::UXTX | ExtendType::SXTX) => raw,
                    Some(ExtendType::UXTW) => (raw as u32) as u64,
                    Some(ExtendType::SXTW) => (raw as i32) as i64 as u64,
                    Some(_) => return None,
                };
                let shifted = k.wrapping_shl(add_shift as u32);
                let tgt_u64 = (anchor_off as u64).wrapping_add(shifted);
                if tgt_u64 >= bytes_len as u64 || tgt_u64 % 4 != 0 {
                    return None;
                }
                if seen_k.insert(k) {
                    cases.push((k, tgt_u64 as usize));
                }
            }
        }
    }
    if cases.is_empty() { None } else { Some(cases) }
}

fn step_jt_inst(
    st: &mut JtState,
    off: usize,
    inst: Instr,
    reloc: Option<&ParsedReloc>,
    bytes_len: usize,
) {
    if let Some(r) = reloc {
        match r.kind {
            RelocKind::Call26 => {
                st.clobber_call();
                return;
            }
            RelocKind::Jump26 => return,
            RelocKind::AdrpHi21 => {
                if let (
                    Some(target),
                    Instr::Adr {
                        is_page: true,
                        rd,
                        imm: 0,
                    },
                ) = (&r.target, inst)
                {
                    st.set_reg(rd, JtVal::RodataPage(target.clone(), r.addend), None);
                }
                return;
            }
            RelocKind::AddLo12 => {
                if let (
                    Some(target),
                    Instr::AddSubImm {
                        w: RegWidth::W64,
                        op: AddSubOp::ADD,
                        rd,
                        rn,
                        imm12: 0,
                        shift12: false,
                    },
                ) = (&r.target, inst)
                {
                    let matches_page = matches!(
                        st.get_val(rn),
                        JtVal::RodataPage(t, a) if t == target && *a == r.addend
                    );
                    if matches_page {
                        st.set_reg(rd, JtVal::RodataAddr(target.clone(), r.addend), None);
                    } else {
                        st.set_reg(rd, JtVal::Unknown, None);
                    }
                }
                return;
            }
            RelocKind::Ldst8Lo12
            | RelocKind::Ldst16Lo12
            | RelocKind::Ldst32Lo12
            | RelocKind::Ldst64Lo12
            | RelocKind::Ldst128Lo12 => {
                if let Instr::Ldr {
                    rw, mw, signed, rt, ..
                } = inst
                {
                    st.set_reg(rt, JtVal::Unknown, load_ub(mw, signed, rw));
                }
                return;
            }
            RelocKind::AdrGotPage => {
                if let Instr::Adr { rd, .. } = inst {
                    st.set_reg(rd, JtVal::Unknown, None);
                }
                return;
            }
            RelocKind::Ld64GotLo12Nc => {
                if let Instr::Ldr { rt, .. } = inst {
                    st.set_reg(rt, JtVal::Unknown, None);
                }
                return;
            }
            RelocKind::Other(_) => return,
        }
    }

    match inst {
        Instr::Nop | Instr::Prfm { .. } | Instr::PrfmLit { .. } | Instr::B(_) | Instr::BCond(_, _)
        | Instr::Cbz { .. } | Instr::Tbz { .. } | Instr::Ret(_) | Instr::Br(_) => {}
        Instr::Blr(_) | Instr::Bl(_) => st.clobber_call(),
        Instr::Adr {
            is_page: false,
            rd,
            imm,
        } => {
            let tgt = (off as u64).wrapping_add(imm as u64);
            if tgt < bytes_len as u64 && tgt % 4 == 0 {
                st.set_reg(
                    rd,
                    JtVal::CodeAnchor {
                        adr_off: off,
                        anchor_off: tgt as usize,
                    },
                    None,
                );
            } else {
                st.set_reg(rd, JtVal::Unknown, None);
            }
        }
        Instr::Adr {
            is_page: true, rd, ..
        } => {
            st.set_reg(rd, JtVal::Unknown, None);
        }
        Instr::MoveWide {
            w,
            op,
            rd,
            imm16,
            hw,
        } => {
            let shifted = (imm16 as u64) << hw;
            let val = match (w, op) {
                (RegWidth::W64, MoveWideOp::MOVZ) => Some(shifted),
                (RegWidth::W32, MoveWideOp::MOVZ) => Some((shifted as u32) as u64),
                (RegWidth::W64, MoveWideOp::MOVN) => Some(!shifted),
                (RegWidth::W32, MoveWideOp::MOVN) => Some(((!shifted) as u32) as u64),
                (RegWidth::W64, MoveWideOp::MOVK) => match st.get_val(rd) {
                    JtVal::Const(old) => Some((old & !(0xffffu64 << hw)) | shifted),
                    _ => None,
                },
                (RegWidth::W32, MoveWideOp::MOVK) => match st.get_val(rd) {
                    JtVal::Const(old) => {
                        let mask = !(0xffffu64 << hw);
                        Some((((old & mask) | shifted) as u32) as u64)
                    }
                    _ => None,
                },
            };
            match val {
                Some(c) => st.set_reg(rd, JtVal::Const(c), Some(c)),
                None => st.set_reg(rd, JtVal::Unknown, w32_default_ub(w)),
            }
        }
        Instr::AddSubImm {
            w,
            op,
            rd,
            rn,
            imm12,
            shift12,
        } => {
            let imm_val = (imm12 as u64) << (if shift12 { 12 } else { 0 });
            let is_copy = imm_val == 0 && matches!(op, AddSubOp::ADD | AddSubOp::SUB);
            let copy_mask = if w == RegWidth::W32 {
                0xffff_ffffu64
            } else {
                u64::MAX
            };
            let copy_alias = if is_copy {
                st.resolve_alias(rn, copy_mask)
            } else {
                None
            };
            let new_val = if w == RegWidth::W64 && !op.sets_flags() {
                match (op, st.get_val(rn)) {
                    (AddSubOp::ADD, JtVal::RodataAddr(t, a)) => {
                        a.checked_add(imm_val as i64)
                            .map(|na| JtVal::RodataAddr(t.clone(), na))
                            .unwrap_or(JtVal::Unknown)
                    }
                    (AddSubOp::SUB, JtVal::RodataAddr(t, a)) => {
                        a.checked_sub(imm_val as i64)
                            .map(|na| JtVal::RodataAddr(t.clone(), na))
                            .unwrap_or(JtVal::Unknown)
                    }
                    _ if is_copy => st.get_val(rn).clone(),
                    _ => JtVal::Unknown,
                }
            } else {
                JtVal::Unknown
            };
            let new_ub = if is_copy {
                copy_alias
                    .and_then(|a| st.alias_bound(a))
                    .or_else(|| w32_default_ub(w))
            } else {
                w32_default_ub(w)
            };
            let new_w32b = if is_copy && w == RegWidth::W64 {
                st.get_bound_w32(rn)
            } else {
                None
            };
            let cmp_reg = if op == AddSubOp::SUBS {
                if let Reg::Gpr(idx) = rn {
                    if idx < 31 { Some(idx) } else { None }
                } else {
                    None
                }
            } else {
                None
            };
            st.set_reg_bounds_alias(rd, new_val, new_ub, new_w32b, copy_alias);
            if op.sets_flags() {
                st.last_cmp = cmp_reg.and_then(|reg| {
                    if matches!(rd, Reg::Gpr(d) if d == reg) {
                        None
                    } else {
                        let eff_imm = if w == RegWidth::W32 {
                            imm_val & 0xffff_ffff
                        } else {
                            imm_val
                        };
                        Some(LastCmp {
                            w,
                            reg,
                            imm: eff_imm,
                        })
                    }
                });
            }
        }
        Instr::AddSubShift {
            w,
            op,
            rd,
            rn,
            rm,
            sh,
            amt,
        } => {
            let mut new_val = JtVal::Unknown;
            if w == RegWidth::W64 && op == AddSubOp::ADD && sh == ShiftType::LSL {
                let rn_val = st.get_val(rn).clone();
                let rm_val = st.get_val(rm).clone();
                let rn_b = st.get_bound(rn);
                let rm_b = st.get_bound(rm);
                if let JtVal::CodeAnchor {
                    adr_off,
                    anchor_off,
                } = rn_val
                {
                    let src = match rm_val {
                        JtVal::TableLoad {
                            target,
                            addend,
                            mw,
                            signed,
                            rw,
                            max_idx,
                            elem_stride_shift,
                        } => Some(TargetSrc::FromTable {
                            target,
                            addend,
                            mw,
                            signed,
                            rw,
                            max_idx,
                            elem_stride_shift,
                        }),
                        JtVal::ShiftedIdx {
                            max_idx: Some(max_idx),
                            extra_shift,
                        } => Some(TargetSrc::InlineIdx {
                            max_idx,
                            extra_shift,
                        }),
                        JtVal::ShiftedIdx { max_idx: None, .. } => None,
                        _ => rm_b.map(|max_idx| TargetSrc::InlineIdx {
                            max_idx,
                            extra_shift: 0,
                        }),
                    };
                    if let Some(src) = src {
                        new_val = JtVal::CodeTarget {
                            adr_off,
                            anchor_off,
                            add_shift: amt,
                            add_ext: None,
                            src,
                        };
                    }
                } else if amt == 0 {
                    if let JtVal::CodeAnchor {
                        adr_off,
                        anchor_off,
                    } = rm_val
                    {
                        let src = match rn_val {
                            JtVal::TableLoad {
                                target,
                                addend,
                                mw,
                                signed,
                                rw,
                                max_idx,
                                elem_stride_shift,
                            } => Some(TargetSrc::FromTable {
                                target,
                                addend,
                                mw,
                                signed,
                                rw,
                                max_idx,
                                elem_stride_shift,
                            }),
                            JtVal::ShiftedIdx {
                                max_idx: Some(max_idx),
                                extra_shift,
                            } => Some(TargetSrc::InlineIdx {
                                max_idx,
                                extra_shift,
                            }),
                            JtVal::ShiftedIdx { max_idx: None, .. } => None,
                            _ => rn_b.map(|max_idx| TargetSrc::InlineIdx {
                                max_idx,
                                extra_shift: 0,
                            }),
                        };
                        if let Some(src) = src {
                            new_val = JtVal::CodeTarget {
                                adr_off,
                                anchor_off,
                                add_shift: 0,
                                add_ext: None,
                                src,
                            };
                        }
                    }
                }
                // Separate indexed address arithmetic into `.rodata`: `add xPtr, xBase, xIdx, lsl #s`
                if matches!(new_val, JtVal::Unknown) {
                    if let JtVal::RodataAddr(target, addend) = st.get_val(rn).clone() {
                        match st.get_val(rm).clone() {
                            JtVal::ShiftedIdx {
                                max_idx,
                                extra_shift,
                            } => {
                                new_val = JtVal::RodataIndexed {
                                    target,
                                    addend,
                                    max_idx,
                                    stride_shift: extra_shift.saturating_add(amt),
                                };
                            }
                            _ => {
                                new_val = JtVal::RodataIndexed {
                                    target,
                                    addend,
                                    max_idx: st.get_bound(rm),
                                    stride_shift: amt,
                                };
                            }
                        }
                    }
                }
            }
            let cmp_info = if op == AddSubOp::SUBS && sh == ShiftType::LSL && amt == 0 {
                match (rn, st.get_val(rm)) {
                    (Reg::Gpr(idx), JtVal::Const(c)) if idx < 31 => Some((idx, *c)),
                    _ => None,
                }
            } else {
                None
            };
            st.set_reg(rd, new_val, w32_default_ub(w));
            if op.sets_flags() {
                st.last_cmp = cmp_info.and_then(|(reg, imm)| {
                    if matches!(rd, Reg::Gpr(d) if d == reg) {
                        None
                    } else {
                        let eff_imm = if w == RegWidth::W32 {
                            imm & 0xffff_ffff
                        } else {
                            imm
                        };
                        Some(LastCmp {
                            w,
                            reg,
                            imm: eff_imm,
                        })
                    }
                });
            }
        }
        Instr::AddSubExt {
            w,
            op,
            rd,
            rn,
            rm,
            ext,
            shift,
            ..
        } => {
            let mut new_val = JtVal::Unknown;
            if w == RegWidth::W64
                && op == AddSubOp::ADD
                && shift <= 4
                && matches!(
                    ext,
                    ExtendType::UXTW | ExtendType::SXTW | ExtendType::UXTX | ExtendType::SXTX
                )
            {
                if let JtVal::CodeAnchor {
                    adr_off,
                    anchor_off,
                } = st.get_val(rn).clone()
                {
                    let src = match st.get_val(rm).clone() {
                        JtVal::TableLoad {
                            target,
                            addend,
                            mw,
                            signed,
                            rw,
                            max_idx,
                            elem_stride_shift,
                        } => Some(TargetSrc::FromTable {
                            target,
                            addend,
                            mw,
                            signed,
                            rw,
                            max_idx,
                            elem_stride_shift,
                        }),
                        JtVal::ShiftedIdx {
                            max_idx: Some(max_idx),
                            extra_shift,
                        } => Some(TargetSrc::InlineIdx {
                            max_idx,
                            extra_shift,
                        }),
                        JtVal::ShiftedIdx { max_idx: None, .. } => None,
                        _ => st.get_bound_for_ext(rm, ext).map(|max_idx| TargetSrc::InlineIdx {
                            max_idx,
                            extra_shift: 0,
                        }),
                    };
                    if let Some(src) = src {
                        new_val = JtVal::CodeTarget {
                            adr_off,
                            anchor_off,
                            add_shift: shift,
                            add_ext: Some(ext),
                            src,
                        };
                    }
                } else if let JtVal::RodataAddr(target, addend) = st.get_val(rn).clone() {
                    new_val = JtVal::RodataIndexed {
                        target,
                        addend,
                        max_idx: st.get_bound_for_ext(rm, ext),
                        stride_shift: shift,
                    };
                }
            }
            st.set_reg(rd, new_val, w32_default_ub(w));
            if op.sets_flags() {
                st.last_cmp = None;
            }
        }
        Instr::LogicalShift {
            w,
            op,
            rd,
            rn,
            rm,
            sh,
            amt,
        } => {
            if op == LogicalOp::ORR && rn == Reg::Xzr && sh == ShiftType::LSL && amt == 0 {
                if w == RegWidth::W64 {
                    let v = st.get_val(rm).clone();
                    let alias = st.resolve_alias(rm, u64::MAX);
                    let b64 = match (st.get_bound(rm), alias.and_then(|a| st.alias_bound(a))) {
                        (Some(a), Some(b)) => Some(a.min(b)),
                        (a, b) => a.or(b),
                    };
                    let b32 = st.get_bound_w32(rm);
                    st.set_reg_bounds_alias(rd, v, b64, b32, alias);
                } else {
                    // `mov wD, wM` zero-extends the low 32 bits of `rm` into 64-bit `rd`.
                    let alias = st.resolve_alias(rm, 0xffff_ffff);
                    let b32 = st.get_bound_w32(rm).unwrap_or(u32::MAX);
                    let b64 = alias
                        .and_then(|a| st.alias_bound(a))
                        .map_or(u64::from(b32), |ab| ab.min(u64::from(b32)));
                    st.set_reg_bounds_alias(rd, JtVal::Unknown, Some(b64), None, alias);
                }
            } else {
                st.set_reg(rd, JtVal::Unknown, w32_default_ub(w));
                if matches!(op, LogicalOp::ANDS | LogicalOp::BICS) {
                    st.last_cmp = None;
                }
            }
        }
        Instr::LogicalImm {
            w,
            op,
            rd,
            rn,
            mask,
        } => {
            let eff_mask = if w == RegWidth::W32 {
                mask & 0xffff_ffff
            } else {
                mask
            };
            let (ub, alias) = if matches!(op, LogicalOp::AND | LogicalOp::ANDS) {
                let alias = st.resolve_alias(rn, eff_mask);
                let src_b = if w == RegWidth::W32 || eff_mask <= u32::MAX as u64 {
                    st.get_bound_w32(rn).map(u64::from)
                } else {
                    st.get_bound(rn)
                };
                let alias_b = alias.and_then(|a| st.alias_bound(a));
                let mut best = eff_mask;
                if let Some(b) = src_b {
                    best = best.min(b);
                }
                if let Some(b) = alias_b {
                    best = best.min(b);
                }
                (Some(best), alias)
            } else {
                (w32_default_ub(w), None)
            };
            st.set_reg_bounds_alias(rd, JtVal::Unknown, ub, None, alias);
            if matches!(op, LogicalOp::ANDS | LogicalOp::BICS) {
                st.last_cmp = None;
            }
        }
        Instr::Bitfield {
            w,
            op,
            rd,
            rn,
            immr,
            imms,
        } => {
            let mut new_val = JtVal::Unknown;
            let mut new_ub = w32_default_ub(w);
            let mut new_alias = None;
            if op == BitfieldOp::UBFM {
                let bits = if w == RegWidth::W64 { 64u8 } else { 32u8 };
                if imms >= immr {
                    let width = (imms - immr) + 1;
                    if width < 64 {
                        let max_v = (1u64 << width) - 1;
                        if immr == 0 {
                            let alias = st.resolve_alias(rn, max_v);
                            let src_b = if w == RegWidth::W32 || width <= 32 {
                                st.get_bound_w32(rn).map(u64::from)
                            } else {
                                st.get_bound(rn)
                            };
                            let mut best = max_v;
                            if let Some(b) = src_b {
                                best = best.min(b);
                            }
                            if let Some(b) = alias.and_then(|a| st.alias_bound(a)) {
                                best = best.min(b);
                            }
                            new_ub = Some(best);
                            new_alias = alias;
                        } else {
                            new_ub = Some(max_v);
                        }
                    } else if immr == 0 {
                        // Full-width `ubfm xD, xN, #0, #63` is a 64-bit copy.
                        let alias = st.resolve_alias(rn, u64::MAX);
                        new_ub = st.get_bound(rn);
                        new_alias = alias;
                    }
                } else if imms + 1 == immr && immr < bits {
                    let lsl_amt = bits - immr;
                    let src_b = if w == RegWidth::W32 {
                        st.get_bound_w32(rn)
                            .map(u64::from)
                            .filter(|&b| (b << lsl_amt) <= u32::MAX as u64)
                    } else {
                        st.get_bound(rn)
                    };
                    new_val = JtVal::ShiftedIdx {
                        max_idx: src_b,
                        extra_shift: lsl_amt,
                    };
                }
            }
            st.set_reg_bounds_alias(rd, new_val, new_ub, None, new_alias);
        }
        Instr::Ldr {
            rw,
            mw,
            signed,
            rt,
            addr,
        } => {
            let mut new_val = JtVal::Unknown;
            let new_ub = load_ub(mw, signed, rw);
            match addr {
                AddrMode::RegOffset(rn, rm, ext, shift_amt)
                    if matches!(
                        ext,
                        ExtendType::UXTW | ExtendType::SXTW | ExtendType::UXTX | ExtendType::SXTX
                    ) =>
                {
                    if let JtVal::RodataAddr(target, addend) = st.get_val(rn).clone() {
                        let (max_idx, elem_stride_shift) = match st.get_val(rm).clone() {
                            JtVal::ShiftedIdx {
                                max_idx,
                                extra_shift,
                            } => (max_idx, extra_shift.saturating_add(shift_amt)),
                            _ => (st.get_bound_for_ext(rm, ext), shift_amt),
                        };
                        new_val = JtVal::TableLoad {
                            target,
                            addend,
                            mw,
                            signed,
                            rw,
                            max_idx,
                            elem_stride_shift,
                        };
                    }
                }
                AddrMode::Offset(rn, 0) | AddrMode::UnscaledOffset(rn, 0) => {
                    if let JtVal::RodataIndexed {
                        target,
                        addend,
                        max_idx,
                        stride_shift,
                    } = st.get_val(rn).clone()
                    {
                        new_val = JtVal::TableLoad {
                            target,
                            addend,
                            mw,
                            signed,
                            rw,
                            max_idx,
                            elem_stride_shift: stride_shift,
                        };
                    }
                }
                AddrMode::PreIndex(rn, _) | AddrMode::PostIndex(rn, _) => {
                    st.set_reg(rn, JtVal::Unknown, None);
                }
                _ => {}
            }
            st.set_reg(rt, new_val, new_ub);
        }
        Instr::Str { addr, .. } => match addr {
            AddrMode::PreIndex(rn, _) | AddrMode::PostIndex(rn, _) => {
                st.set_reg(rn, JtVal::Unknown, None);
            }
            _ => {}
        },
        Instr::Stp { addr, .. } => match addr {
            AddrMode::PreIndex(rn, _) | AddrMode::PostIndex(rn, _) => {
                st.set_reg(rn, JtVal::Unknown, None);
            }
            _ => {}
        },
        Instr::Ldp {
            w,
            signed,
            rt1,
            rt2,
            addr,
        } => {
            if let AddrMode::PreIndex(rn, _) | AddrMode::PostIndex(rn, _) = addr {
                st.set_reg(rn, JtVal::Unknown, None);
            }
            let ub = if w == RegWidth::W32 && !signed {
                Some(u32::MAX as u64)
            } else {
                None
            };
            st.set_reg(rt1, JtVal::Unknown, ub);
            st.set_reg(rt2, JtVal::Unknown, ub);
        }
        Instr::AddSubCarry { w, op, rd, .. } => {
            st.set_reg(rd, JtVal::Unknown, w32_default_ub(w));
            if op.sets_flags() {
                st.last_cmp = None;
            }
        }
        Instr::CondSelect { w, rd, .. }
        | Instr::DataProc1 { w, rd, .. }
        | Instr::DataProc2 { w, rd, .. }
        | Instr::DataProc3 { w, rd, .. }
        | Instr::Extr { w, rd, .. } => {
            st.set_reg(rd, JtVal::Unknown, w32_default_ub(w));
        }
        Instr::CondCompareReg { .. } | Instr::CondCompareImm { .. } => {
            st.last_cmp = None;
        }
        Instr::FmovGprVec { sf, opcode, rd, .. } => {
            if opcode == 0b110 {
                let ub = if !sf { Some(u32::MAX as u64) } else { None };
                st.set_reg(Reg::from_zr(rd as u32), JtVal::Unknown, ub);
            }
        }
        Instr::LdrSimd { addr, .. }
        | Instr::StrSimd { addr, .. }
        | Instr::LdpSimd { addr, .. }
        | Instr::StpSimd { addr, .. } => {
            if let AddrMode::PreIndex(rn, _) | AddrMode::PostIndex(rn, _) = addr {
                st.set_reg(rn, JtVal::Unknown, None);
            }
        }
        Instr::St1SinglePost { rn, .. } => {
            st.set_reg(rn, JtVal::Unknown, None);
        }
        Instr::SimdLdSt1Single { post_idx, rn, .. }
        | Instr::SimdLdStSingle { post_idx, rn, .. }
        | Instr::SimdLdSt1Multi { post_idx, rn, .. }
        | Instr::SimdLdStMulti { post_idx, rn, .. }
        | Instr::SimdLd1r { post_idx, rn, .. }
        | Instr::SimdLd4r { post_idx, rn, .. } => {
            if post_idx {
                st.set_reg(rn, JtVal::Unknown, None);
            }
        }
        Instr::SimdInsDup {
            q,
            op,
            imm5,
            imm4,
            rd,
            ..
        } => {
            if let Some(super::simd::SimdInsDupKind::MoveToGpr { is64 }) =
                super::simd::classify_simd_ins_dup(q, op, imm5, imm4)
            {
                let ub = if !is64 { Some(u32::MAX as u64) } else { None };
                st.set_reg(Reg::from_zr(rd as u32), JtVal::Unknown, ub);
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
        | Instr::SimdThreeDiff { .. }
        | Instr::Hint { .. }
        | Instr::Barrier { .. }
        | Instr::LdarStlr { is_load: false, .. } => {}
        Instr::LdarStlr {
            sz,
            is_load: true,
            rt,
            ..
        }
        | Instr::Ldapr { sz, rt, .. }
        | Instr::Ldxr { sz, rt, .. }
        | Instr::AtomicRmw { sz, rt, .. } => {
            st.set_reg(rt, JtVal::Unknown, atomic_mem_ub(sz));
        }
        Instr::Stxr { rs, .. } => {
            st.set_reg(rs, JtVal::Unknown, Some(1));
        }
        Instr::Cas { sz, rs, .. } => {
            st.set_reg(rs, JtVal::Unknown, atomic_mem_ub(sz));
        }
    }
}

/// Recover intra-atom jump tables (`RelocExpect::AdrAnchor` + `RelocExpect::JumpTable`)
/// across all reachable `BR` sites using a forward dataflow + edge-refinement fixpoint.
pub(super) fn recover_jump_tables(
    bytes: &[u8],
    reloc_map: &BTreeMap<usize, &ParsedReloc>,
    rodata: &RodataStore,
) -> RecoveredJumpTables {
    let n = bytes.len();
    if n == 0 || n % 4 != 0 {
        return RecoveredJumpTables::default();
    }
    let word_at =
        |o: usize| u32::from_le_bytes([bytes[o], bytes[o + 1], bytes[o + 2], bytes[o + 3]]);
    let is_br = |w: u32| (w & 0xffff_fc1f) == 0xd61f_0000;
    let has_any_br = (0..n)
        .step_by(4)
        .any(|off| !reloc_map.contains_key(&off) && is_br(word_at(off)));
    if !has_any_br {
        return RecoveredJumpTables::default();
    }

    // Best-effort per-word decode (non-decodable words in cold blocks simply become `None`).
    let mut insts: Vec<Option<Instr>> = Vec::with_capacity(n / 4);
    for off in (0..n).step_by(4) {
        let w = word_at(off);
        if is_trap_word(w) {
            insts.push(None);
        } else {
            insts.push(decode_leaf_word(w, off).ok());
        }
    }

    let mut rodata_reloc_offsets: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
    for r in reloc_map.values() {
        if matches!(
            r.kind,
            RelocKind::AdrpHi21
                | RelocKind::AddLo12
                | RelocKind::Ldst8Lo12
                | RelocKind::Ldst16Lo12
                | RelocKind::Ldst32Lo12
                | RelocKind::Ldst64Lo12
                | RelocKind::Ldst128Lo12
        ) {
            if let Some(target) = &r.target {
                if let Some((ident, eff_off)) = rodata.resolve_offset(target, r.addend) {
                    rodata_reloc_offsets
                        .entry(ident.to_string())
                        .or_default()
                        .insert(eff_off);
                }
            }
        }
    }

    let mut recovered = RecoveredJumpTables::default();

    // Fixpoint loop so jump tables nested inside arms of an outer jump table are also discovered.
    for _pass in 0..8 {
        // 1. Partition into preliminary basic blocks (including already-discovered JT targets).
        let mut leaders = BTreeSet::from([0usize]);
        for cases in recovered.jump_tables.values() {
            for &(_, tgt) in cases {
                if tgt < n && tgt % 4 == 0 {
                    leaders.insert(tgt);
                }
            }
        }
        for off in (0..n).step_by(4) {
            let mut split_after = false;
            if let Some(r) = reloc_map.get(&off) {
                if r.kind == RelocKind::Jump26 {
                    split_after = true;
                }
            } else if let Some(inst) = insts[off / 4] {
                match inst {
                    Instr::Ret(_) | Instr::Br(_) => split_after = true,
                    Instr::B(imm) => {
                        let tgt = branch_target(off, imm);
                        if tgt < n && tgt % 4 == 0 {
                            leaders.insert(tgt);
                        }
                        split_after = true;
                    }
                    Instr::BCond(_, imm) | Instr::Cbz { imm, .. } | Instr::Tbz { imm, .. } => {
                        let tgt = branch_target(off, imm);
                        if tgt < n && tgt % 4 == 0 {
                            leaders.insert(tgt);
                        }
                        split_after = true;
                    }
                    _ => {}
                }
            } else {
                split_after = true;
            }
            if split_after && off + 4 < n {
                leaders.insert(off + 4);
            }
        }

        let block_starts: Vec<usize> = leaders.into_iter().collect();
        let nb = block_starts.len();
        let off_to_bid: BTreeMap<usize, usize> = block_starts
            .iter()
            .enumerate()
            .map(|(i, &s)| (s, i))
            .collect();

        // 2. Forward dataflow with conditional-branch range refinement.
        let mut in_states: Vec<Option<JtState>> = vec![None; nb];
        in_states[0] = Some(JtState::entry());

        let mut iter_guard = 0usize;
        let max_iters = (nb * 8).max(32);
        loop {
            iter_guard += 1;
            if iter_guard > max_iters {
                break;
            }
            let mut changed = false;
            for bid in 0..nb {
                let Some(mut st) = in_states[bid].clone() else {
                    continue;
                };
                let b_start = block_starts[bid];
                let b_end = block_starts.get(bid + 1).copied().unwrap_or(n);
                let mut last_off = b_start;
                for off in (b_start..b_end).step_by(4) {
                    last_off = off;
                    let reloc = reloc_map.get(&off).copied();
                    if let Some(inst) = insts[off / 4] {
                        step_jt_inst(&mut st, off, inst, reloc, n);
                    }
                }

                // Propagate along outgoing edges with branch-condition bound tightening.
                let mut edges: Vec<(usize, JtState)> = Vec::new();
                if let Some(r) = reloc_map.get(&last_off) {
                    if r.kind != RelocKind::Jump26 && bid + 1 < nb {
                        edges.push((bid + 1, st));
                    }
                } else if let Some(cases) = recovered.jump_tables.get(&last_off) {
                    let mut pushed = BTreeSet::new();
                    for &(_, tgt) in cases {
                        if let Some(&tbid) = off_to_bid.get(&tgt) {
                            if pushed.insert(tbid) {
                                edges.push((tbid, st.clone()));
                            }
                        }
                    }
                } else if let Some(last_inst) = insts[last_off / 4] {
                    match last_inst {
                        Instr::Ret(_) | Instr::Br(_) => {}
                        Instr::B(imm) => {
                            let tgt = branch_target(last_off, imm);
                            if let Some(&tbid) = off_to_bid.get(&tgt) {
                                edges.push((tbid, st));
                            }
                        }
                        Instr::BCond(cc, imm) => {
                            let tgt = branch_target(last_off, imm);
                            let mut t_st = st.clone();
                            let mut f_st = st;
                            if let Some(cmp) = t_st.last_cmp {
                                match cmp.w {
                                    RegWidth::W64 => match cc {
                                        CondCode::HI => {
                                            // Taken: x_reg > imm; Fallthrough: x_reg <= imm
                                            f_st.tighten_bound_u64(cmp.reg, cmp.imm);
                                        }
                                        CondCode::CS => {
                                            // Taken: x_reg >= imm; Fallthrough: x_reg < imm
                                            if cmp.imm > 0 {
                                                f_st.tighten_bound_u64(cmp.reg, cmp.imm - 1);
                                            }
                                        }
                                        CondCode::LS => {
                                            // Taken: x_reg <= imm
                                            t_st.tighten_bound_u64(cmp.reg, cmp.imm);
                                        }
                                        CondCode::CC => {
                                            // Taken: x_reg < imm
                                            if cmp.imm > 0 {
                                                t_st.tighten_bound_u64(cmp.reg, cmp.imm - 1);
                                            }
                                        }
                                        CondCode::GT => {
                                            // Sound only when both operands are non-negative 64-bit signed.
                                            if cmp.imm <= i64::MAX as u64
                                                && f_st.u_bounds[cmp.reg as usize]
                                                    .is_some_and(|b| b <= i64::MAX as u64)
                                            {
                                                f_st.tighten_bound_u64(cmp.reg, cmp.imm);
                                            }
                                        }
                                        CondCode::GE => {
                                            // Taken: signed(x_reg) >= imm; Fallthrough: signed(x_reg) < imm
                                            if cmp.imm > 0
                                                && cmp.imm <= i64::MAX as u64
                                                && f_st.u_bounds[cmp.reg as usize]
                                                    .is_some_and(|b| b <= i64::MAX as u64)
                                            {
                                                f_st.tighten_bound_u64(cmp.reg, cmp.imm - 1);
                                            }
                                        }
                                        CondCode::LE => {
                                            if cmp.imm <= i64::MAX as u64
                                                && t_st.u_bounds[cmp.reg as usize]
                                                    .is_some_and(|b| b <= i64::MAX as u64)
                                            {
                                                t_st.tighten_bound_u64(cmp.reg, cmp.imm);
                                            }
                                        }
                                        CondCode::LT => {
                                            if cmp.imm > 0
                                                && cmp.imm <= i64::MAX as u64
                                                && t_st.u_bounds[cmp.reg as usize]
                                                    .is_some_and(|b| b <= i64::MAX as u64)
                                            {
                                                t_st.tighten_bound_u64(cmp.reg, cmp.imm - 1);
                                            }
                                        }
                                        _ => {}
                                    },
                                    RegWidth::W32 => {
                                        let imm32 = cmp.imm as u32;
                                        match cc {
                                            CondCode::HI => {
                                                // Taken: w_reg > imm32; Fallthrough: w_reg <= imm32
                                                f_st.tighten_bound_w32(cmp.reg, imm32);
                                            }
                                            CondCode::CS => {
                                                // Taken: w_reg >= imm32; Fallthrough: w_reg < imm32
                                                if imm32 > 0 {
                                                    f_st.tighten_bound_w32(cmp.reg, imm32 - 1);
                                                }
                                            }
                                            CondCode::LS => {
                                                // Taken: w_reg <= imm32
                                                t_st.tighten_bound_w32(cmp.reg, imm32);
                                            }
                                            CondCode::CC => {
                                                // Taken: w_reg < imm32
                                                if imm32 > 0 {
                                                    t_st.tighten_bound_w32(cmp.reg, imm32 - 1);
                                                }
                                            }
                                            CondCode::GT => {
                                                // Sound only when both 32-bit operands are non-negative signed i32.
                                                if imm32 <= i32::MAX as u32
                                                    && f_st
                                                        .get_bound_w32(Reg::Gpr(cmp.reg))
                                                        .is_some_and(|b| b <= i32::MAX as u32)
                                                {
                                                    f_st.tighten_bound_w32(cmp.reg, imm32);
                                                }
                                            }
                                            CondCode::GE => {
                                                // Taken: signed(w_reg) >= imm32; Fallthrough: signed(w_reg) < imm32
                                                if imm32 > 0
                                                    && imm32 <= i32::MAX as u32
                                                    && f_st
                                                        .get_bound_w32(Reg::Gpr(cmp.reg))
                                                        .is_some_and(|b| b <= i32::MAX as u32)
                                                {
                                                    f_st.tighten_bound_w32(cmp.reg, imm32 - 1);
                                                }
                                            }
                                            CondCode::LE => {
                                                if imm32 <= i32::MAX as u32
                                                    && t_st
                                                        .get_bound_w32(Reg::Gpr(cmp.reg))
                                                        .is_some_and(|b| b <= i32::MAX as u32)
                                                {
                                                    t_st.tighten_bound_w32(cmp.reg, imm32);
                                                }
                                            }
                                            CondCode::LT => {
                                                if imm32 > 0
                                                    && imm32 <= i32::MAX as u32
                                                    && t_st
                                                        .get_bound_w32(Reg::Gpr(cmp.reg))
                                                        .is_some_and(|b| b <= i32::MAX as u32)
                                                {
                                                    t_st.tighten_bound_w32(cmp.reg, imm32 - 1);
                                                }
                                            }
                                            _ => {}
                                        }
                                    }
                                }
                            }
                            if let Some(&tbid) = off_to_bid.get(&tgt) {
                                edges.push((tbid, t_st));
                            }
                            if bid + 1 < nb {
                                edges.push((bid + 1, f_st));
                            }
                        }
                        Instr::Cbz { imm, .. } | Instr::Tbz { imm, .. } => {
                            let tgt = branch_target(last_off, imm);
                            if let Some(&tbid) = off_to_bid.get(&tgt) {
                                edges.push((tbid, st.clone()));
                            }
                            if bid + 1 < nb {
                                edges.push((bid + 1, st));
                            }
                        }
                        _ => {
                            if bid + 1 < nb {
                                edges.push((bid + 1, st));
                            }
                        }
                    }
                }

                for (sbid, edge_st) in edges {
                    match &mut in_states[sbid] {
                        None => {
                            in_states[sbid] = Some(edge_st);
                            changed = true;
                        }
                        Some(prev) => {
                            if prev.join_with(&edge_st) {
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

        // 3. Inspect every reachable `BR rn` terminator for a `CodeTarget`!
        let mut found_new = false;
        for bid in 0..nb {
            let Some(mut st) = in_states[bid].clone() else {
                continue;
            };
            let b_start = block_starts[bid];
            let b_end = block_starts.get(bid + 1).copied().unwrap_or(n);
            for off in (b_start..b_end).step_by(4) {
                let reloc = reloc_map.get(&off).copied();
                let Some(inst) = insts[off / 4] else {
                    break;
                };
                if reloc.is_none() {
                    if let Instr::Br(rn) = inst {
                        if !recovered.jump_tables.contains_key(&off) {
                            if let JtVal::CodeTarget {
                                adr_off,
                                anchor_off,
                                add_shift,
                                add_ext,
                                src,
                            } = st.get_val(rn).clone()
                            {
                                if !reloc_map.contains_key(&adr_off) {
                                    if let Some(cases) = materialize_jump_table(
                                        n,
                                        rodata,
                                        &rodata_reloc_offsets,
                                        anchor_off,
                                        add_shift,
                                        add_ext,
                                        &src,
                                    ) {
                                        recovered.adr_anchors.insert(adr_off, anchor_off);
                                        recovered.jump_tables.insert(off, cases);
                                        found_new = true;
                                    }
                                }
                            }
                        }
                    }
                }
                step_jt_inst(&mut st, off, inst, reloc, n);
            }
        }

        if !found_new {
            break;
        }
    }

    recovered
}

#[cfg(test)]
mod tests {
    use super::*;

    fn words_to_bytes(words: &[u32]) -> Vec<u8> {
        words.iter().flat_map(|w| w.to_le_bytes()).collect()
    }

    #[test]
    fn w32_gt_does_not_unsoundly_narrow_negative_values() {
        // `mov w0, w0; cmp w0, #3; b.gt +24; adr x1, +12; add x1, x1, w0, uxtw #2; br x1;
        //  ret; ret; ret; ret; ret`
        // `mov w0, w0` bounds x0 to 0xffff_ffff (> i32::MAX), so negative i32 values (e.g.
        // 0x8000_0000) fall through `b.gt`; jump-table recovery must NOT narrow w0 to <= 3.
        let words: &[u32] = &[
            0x2a00_03e0, // 0x00: mov w0, w0 (orr w0, wzr, w0)
            0x7100_0c1f, // 0x04: cmp w0, #3
            0x5400_00cc, // 0x08: b.gt +24 -> 0x20
            0x1000_0061, // 0x0c: adr x1, +12 -> 0x18
            0x8b20_4821, // 0x10: add x1, x1, w0, uxtw #2
            0xd61f_0020, // 0x14: br x1
            0xd65f_03c0, // 0x18: ret (arm 0)
            0xd65f_03c0, // 0x1c: ret (arm 1)
            0xd65f_03c0, // 0x20: ret (default / arm 2)
            0xd65f_03c0, // 0x24: ret (arm 3)
        ];
        let bytes = words_to_bytes(words);
        let rec = recover_jump_tables(&bytes, &BTreeMap::new(), &RodataStore::default());
        assert!(
            rec.jump_tables.is_empty(),
            "signed W32 b.gt after 32-bit mov must not narrow negative i32 values: {:?}",
            rec.jump_tables
        );
    }

    #[test]
    fn w32_hi_does_not_narrow_unextended_x64_but_allows_uxtw() {
        // Unextended 64-bit `add x1, x1, x0, lsl #2` after `cmp w0, #3; b.hi`: bits 32..63 of
        // x0 remain arbitrary, so no jump table may be recovered.
        let bad_words: &[u32] = &[
            0x7100_0c1f, // 0x00: cmp w0, #3
            0x5400_00c8, // 0x04: b.hi +24 -> 0x1c
            0x1000_0061, // 0x08: adr x1, +12 -> 0x14
            0x8b00_0821, // 0x0c: add x1, x1, x0, lsl #2 (64-bit x0!)
            0xd61f_0020, // 0x10: br x1
            0xd65f_03c0, // 0x14: ret
            0xd65f_03c0, // 0x18: ret
            0xd65f_03c0, // 0x1c: ret
            0xd65f_03c0, // 0x20: ret
        ];
        let bad_rec = recover_jump_tables(
            &words_to_bytes(bad_words),
            &BTreeMap::new(),
            &RodataStore::default(),
        );
        assert!(
            bad_rec.jump_tables.is_empty(),
            "W32 cmp/b.hi must not narrow unextended 64-bit x0: {:?}",
            bad_rec.jump_tables
        );

        // With `add x1, x1, w0, uxtw #2`, only bits 0..31 of x0 are used, so recovery succeeds.
        let good_words: &[u32] = &[
            0x7100_0c1f, // 0x00: cmp w0, #3
            0x5400_00c8, // 0x04: b.hi +24 -> 0x1c
            0x1000_0061, // 0x08: adr x1, +12 -> 0x14
            0x8b20_4821, // 0x0c: add x1, x1, w0, uxtw #2
            0xd61f_0020, // 0x10: br x1
            0xd65f_03c0, // 0x14: ret
            0xd65f_03c0, // 0x18: ret
            0xd65f_03c0, // 0x1c: ret
            0xd65f_03c0, // 0x20: ret
        ];
        let good_rec = recover_jump_tables(
            &words_to_bytes(good_words),
            &BTreeMap::new(),
            &RodataStore::default(),
        );
        assert_eq!(
            good_rec.jump_tables.get(&0x10).map(|v| v.len()),
            Some(4),
            "W32 cmp/b.hi with UXTW consumer should recover 4-arm jump table"
        );
    }

    fn make_rodata_relocs(adrp_off: usize, add_off: usize, tbl_name: &str) -> Vec<ParsedReloc> {
        let target = TargetRef::Atom {
            id_expr: format!("{}AtomId", tbl_name),
            sec_off: 0,
        };
        vec![
            ParsedReloc {
                offset: adrp_off,
                kind: RelocKind::AdrpHi21,
                target: Some(target.clone()),
                addend: 0,
            },
            ParsedReloc {
                offset: add_off,
                kind: RelocKind::AddLo12,
                target: Some(target),
                addend: 0,
            },
        ]
    }

    #[test]
    fn jt1_w32_zero_ext_ldrb_and_sub_propagate_to_u64_table_index() {
        // 1. `ldrb w8, [x0]; cmp w8, #3; b.hi +28; adrp x9; add x9; adr x12, +16;
        //     ldrb w13, [x9, x8]; add x12, x12, x13, lsl #2; br x12; ret x4`
        // Trailing invalid entries (0xff) in the `.rodata` slice verify `cmp w8, #3; b.hi`
        // narrowed `u_bounds[8]` to `3` rather than reading past the checked bound.
        let words: &[u32] = &[
            0x3940_0008, // 0x00: ldrb w8, [x0]
            0x7100_0d1f, // 0x04: cmp w8, #3
            0x5400_00e8, // 0x08: b.hi +28 -> 0x24
            0x9000_0009, // 0x0c: adrp x9, #0 (reloc)
            0x9100_0129, // 0x10: add x9, x9, #0 (reloc)
            0x1000_008c, // 0x14: adr x12, +16 -> 0x24
            0x3868_692d, // 0x18: ldrb w13, [x9, x8]
            0x8b0d_098c, // 0x1c: add x12, x12, x13, lsl #2
            0xd61f_0180, // 0x20: br x12
            0xd65f_03c0, // 0x24: ret (arm 0)
            0xd65f_03c0, // 0x28: ret (arm 1)
            0xd65f_03c0, // 0x2c: ret (arm 2)
            0xd65f_03c0, // 0x30: ret (arm 3)
        ];
        let relocs = make_rodata_relocs(0x0c, 0x10, "jt1_byte_tbl");
        let reloc_map: BTreeMap<usize, &ParsedReloc> = relocs.iter().map(|r| (r.offset, r)).collect();
        let mut rodata = RodataStore::default();
        rodata.insert_rodata("jt1_byte_tbl", vec![0, 1, 2, 3, 0xff, 0xff]);
        let rec = recover_jump_tables(&words_to_bytes(words), &reloc_map, &rodata);
        assert_eq!(
            rec.jump_tables.get(&0x20),
            Some(&vec![(0, 0x24), (1, 0x28), (2, 0x2c), (3, 0x30)]),
            "W32 ldrb + cmp + b.hi must narrow 64-bit u_bounds for [x9, x8] table load"
        );

        // 2. `sub w8, w0, #10; cmp w8, #3; b.hi +28; ...; ldrh w13, [x9, x8, lsl #1]; ...`
        // `sub w8` zeroes upper 32 bits of `x8`, so `cmp w8, #3; b.hi` must narrow `u_bounds[8]`.
        let sub_words: &[u32] = &[
            0x5100_2808, // 0x00: sub w8, w0, #10
            0x7100_0d1f, // 0x04: cmp w8, #3
            0x5400_00e8, // 0x08: b.hi +28 -> 0x24
            0x9000_0009, // 0x0c: adrp x9, #0 (reloc)
            0x9100_0129, // 0x10: add x9, x9, #0 (reloc)
            0x1000_008c, // 0x14: adr x12, +16 -> 0x24
            0x7868_792d, // 0x18: ldrh w13, [x9, x8, lsl #1]
            0x8b0d_098c, // 0x1c: add x12, x12, x13, lsl #2
            0xd61f_0180, // 0x20: br x12
            0xd65f_03c0, // 0x24: ret
            0xd65f_03c0, // 0x28: ret
            0xd65f_03c0, // 0x2c: ret
            0xd65f_03c0, // 0x30: ret
        ];
        let sub_relocs = make_rodata_relocs(0x0c, 0x10, "jt1_half_tbl");
        let sub_reloc_map: BTreeMap<usize, &ParsedReloc> =
            sub_relocs.iter().map(|r| (r.offset, r)).collect();
        let mut sub_rodata = RodataStore::default();
        sub_rodata.insert_rodata(
            "jt1_half_tbl",
            vec![0, 0, 1, 0, 2, 0, 3, 0, 0xff, 0xff, 0xff, 0xff],
        );
        let sub_rec = recover_jump_tables(&words_to_bytes(sub_words), &sub_reloc_map, &sub_rodata);
        assert_eq!(
            sub_rec.jump_tables.get(&0x20),
            Some(&vec![(0, 0x24), (1, 0x28), (2, 0x2c), (3, 0x30)]),
            "W32 sub + cmp + b.hi must narrow 64-bit u_bounds for [x9, x8, lsl #1] table load"
        );
    }

    #[test]
    fn jt2_copy_mask_alias_propagates_bound_to_ldrh_index() {
        // `and w9, w0, #0xff; mov w10, w9; cmp w10, #3; b.hi +32; and x11, x0, #0xff;
        //  adrp x14; add x14; adr x12, +16; ldrh w13, [x14, x11, lsl #1];
        //  add x12, x12, x13, lsl #2; br x12; ret x4`
        // Trailing invalid entries (0xffff) ensure recovery ONLY succeeds when `x11`
        // inherits the tightened bound `<= 3` from `cmp w10, #3; b.hi` via alias `(x0 & 0xff)`.
        let words: &[u32] = &[
            0x1200_1c09, // 0x00: and w9, w0, #0xff
            0x2a09_03ea, // 0x04: mov w10, w9
            0x7100_0d5f, // 0x08: cmp w10, #3
            0x5400_0108, // 0x0c: b.hi +32 -> 0x2c
            0x9240_1c0b, // 0x10: and x11, x0, #0xff
            0x9000_000e, // 0x14: adrp x14, #0 (reloc)
            0x9100_01ce, // 0x18: add x14, x14, #0 (reloc)
            0x1000_008c, // 0x1c: adr x12, +16 -> 0x2c
            0x786b_79cd, // 0x20: ldrh w13, [x14, x11, lsl #1]
            0x8b0d_098c, // 0x24: add x12, x12, x13, lsl #2
            0xd61f_0180, // 0x28: br x12
            0xd65f_03c0, // 0x2c: ret (arm 0)
            0xd65f_03c0, // 0x30: ret (arm 1)
            0xd65f_03c0, // 0x34: ret (arm 2)
            0xd65f_03c0, // 0x38: ret (arm 3)
        ];
        let relocs = make_rodata_relocs(0x14, 0x18, "jt2_alias_tbl");
        let reloc_map: BTreeMap<usize, &ParsedReloc> = relocs.iter().map(|r| (r.offset, r)).collect();
        let mut rodata = RodataStore::default();
        rodata.insert_rodata(
            "jt2_alias_tbl",
            vec![0, 0, 1, 0, 2, 0, 3, 0, 0xff, 0xff, 0xff, 0xff],
        );
        let rec = recover_jump_tables(&words_to_bytes(words), &reloc_map, &rodata);
        assert_eq!(
            rec.jump_tables.get(&0x28),
            Some(&vec![(0, 0x2c), (1, 0x30), (2, 0x34), (3, 0x38)]),
            "and w + mov w + cmp w + b.hi must propagate bound to aliased and x index"
        );
    }

    #[test]
    fn jt2_table_len_caps_ldrb_enum_discriminant_without_cmp() {
        // Exact-sized `.rodata` table indexed by `ldrb w8, [x0]` without a dominating `cmp`
        // (typical for Rust enum discriminant dispatch): table length caps entry count to 4.
        let words: &[u32] = &[
            0x3940_0008, // 0x00: ldrb w8, [x0]
            0x9000_0009, // 0x04: adrp x9, #0 (reloc)
            0x9100_0129, // 0x08: add x9, x9, #0 (reloc)
            0x1000_008c, // 0x0c: adr x12, +16 -> 0x1c
            0x3868_692d, // 0x10: ldrb w13, [x9, x8]
            0x8b0d_098c, // 0x14: add x12, x12, x13, lsl #2
            0xd61f_0180, // 0x18: br x12
            0xd65f_03c0, // 0x1c: ret (arm 0)
            0xd65f_03c0, // 0x20: ret (arm 1)
            0xd65f_03c0, // 0x24: ret (arm 2)
            0xd65f_03c0, // 0x28: ret (arm 3)
        ];
        let relocs = make_rodata_relocs(0x04, 0x08, "jt2_enum_tbl");
        let reloc_map: BTreeMap<usize, &ParsedReloc> = relocs.iter().map(|r| (r.offset, r)).collect();
        let mut rodata = RodataStore::default();
        rodata.insert_rodata("jt2_enum_tbl", vec![0, 1, 2, 3]);
        let rec = recover_jump_tables(&words_to_bytes(words), &reloc_map, &rodata);
        assert_eq!(
            rec.jump_tables.get(&0x18),
            Some(&vec![(0, 0x1c), (1, 0x20), (2, 0x24), (3, 0x28)]),
            "exact-sized .rodata enum jump table should recover using table.len() bound"
        );
    }
}
