// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Forward symbolic abstract domain (`AbsVal`, `AbsState`), lattice join, and per-instruction
//! abstract transfer function for use/def and SP/callee-save provenance tracking.

use super::frame::is_frame_base_reg;
use super::simd::{
    FmovGprVecKind, SimdInsDupKind, classify_fmov_gpr_vec, classify_simd_ins_dup,
    eval_simd_movi_imm, is_callee_saved_vreg_idx, simd_imm_shift_is_rmw, simd_ld_st1_single_info,
    simd_ld_st_single_info, simd_three_diff_is_rmw, simd_three_same_is_rmw, simd_two_reg_misc_is_rmw,
    valid_simd_across_lanes, valid_simd_dup_scalar, valid_simd_ext, valid_simd_imm_shift,
    valid_simd_mod_imm_rmw, valid_simd_permute, valid_simd_three_same, valid_simd_two_reg_misc,
};
use super::{FnMachInst, FrameLayout, Loc, RelocExpect, SymVal};
use crate::cfg::IrTy;
use crate::decode::{
    AddrMode, AddSubOp, BitfieldOp, Instr, LogicalOp, MemWidth, MoveWideOp, Reg, RegWidth,
    ShiftType, SimdMemSize, valid_simd_three_diff,
};
use anyhow::{Result, bail};
use std::collections::BTreeSet;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum AbsVal {
    Undef,
    Sym(SymVal),
    Ssa,
    MaybeDef,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct AbsState {
    pub(super) sp_off: i64,
    pub(super) gpr: [AbsVal; 31],
    pub(super) vreg: [AbsVal; 32],
    pub(super) d_saved: u8,
    pub(super) slots: Vec<AbsVal>,
    pub(super) slot_tys: Vec<Option<IrTy>>,
    pub(super) flags_def: bool,
}

impl AbsState {
    fn is_d_saved(&self, vt: u8) -> bool {
        is_callee_saved_vreg_idx(vt) && ((self.d_saved >> (vt - 8)) & 1) != 0
    }

    fn clear_d_saved(&mut self, vt: u8) {
        if is_callee_saved_vreg_idx(vt) {
            self.d_saved &= !(1u8 << (vt - 8));
        }
    }

    fn set_d_saved(&mut self, vt: u8) {
        if is_callee_saved_vreg_idx(vt) {
            self.d_saved |= 1u8 << (vt - 8);
        }
    }
    fn read_reg_sym(&self, r: Reg) -> Option<SymVal> {
        match r {
            Reg::Sp => Some(SymVal::EntrySp(self.sp_off)),
            Reg::Xzr => None,
            Reg::Gpr(idx) if idx < 31 => match &self.gpr[idx as usize] {
                AbsVal::Sym(sv) => Some(sv.clone()),
                _ => None,
            },
            _ => None,
        }
    }

    fn read_reg_abs(&self, r: Reg) -> AbsVal {
        match r {
            Reg::Sp => AbsVal::Sym(SymVal::EntrySp(self.sp_off)),
            Reg::Xzr => AbsVal::Ssa,
            Reg::Gpr(idx) if idx < 31 => self.gpr[idx as usize].clone(),
            _ => AbsVal::Undef,
        }
    }

    fn read_reg_abs_for_slot64(&self, r: Reg) -> AbsVal {
        match self.read_reg_abs(r) {
            AbsVal::Undef if matches!(r, Reg::Gpr(idx) if idx < 31) => AbsVal::Ssa,
            other => other,
        }
    }

    fn write_gpr(&mut self, rd: Reg, v: AbsVal) {
        if let Reg::Gpr(idx) = rd {
            if idx < 31 {
                self.gpr[idx as usize] = v;
            }
        }
    }

    fn resolve_direct_slot(&self, lay: &FrameLayout, rn: Reg, imm: u64, width: usize) -> Option<usize> {
        if !is_frame_base_reg(rn) {
            return None;
        }
        if let Some(SymVal::EntrySp(base_off)) = self.read_reg_sym(rn) {
            let eff_off = base_off + (imm as i64);
            let rel = lay.frame_size as i64 + eff_off;
            if self.sp_off <= eff_off && rel >= 0 {
                return lay.find_slot_exact(rel as usize, width);
            }
        }
        None
    }

    pub(super) fn resolve_direct_slot_pair(&self, lay: &FrameLayout, rn: Reg, imm: u64) -> Option<(usize, usize)> {
        if !is_frame_base_reg(rn) {
            return None;
        }
        if let Some(SymVal::EntrySp(base_off)) = self.read_reg_sym(rn) {
            let eff_off = base_off + (imm as i64);
            let rel = lay.frame_size as i64 + eff_off;
            if self.sp_off <= eff_off && rel >= 0 {
                let r = rel as usize;
                if let (Some(s1), Some(s2)) = (lay.find_slot_exact(r, 8), lay.find_slot_exact(r + 8, 8)) {
                    return Some((s1, s2));
                }
            }
        }
        None
    }

    pub(super) fn resolve_direct_stack_arg(
        &self,
        lay: &FrameLayout,
        rn: Reg,
        imm: u64,
        width: usize,
    ) -> Option<(usize, usize)> {
        if !is_frame_base_reg(rn) {
            return None;
        }
        if let Some(SymVal::EntrySp(base_off)) = self.read_reg_sym(rn) {
            let eff_off = base_off.wrapping_add(imm as i64);
            if eff_off >= 0 {
                let off = eff_off as usize;
                let slot_idx = off / 8;
                let byte_off = off % 8;
                if slot_idx < lay.num_stack_args() && byte_off + width <= 8 {
                    return Some((slot_idx, byte_off));
                }
            }
        }
        None
    }

    pub(super) fn resolve_direct_stack_arg_pair(
        &self,
        lay: &FrameLayout,
        rn: Reg,
        imm: u64,
    ) -> Option<(usize, usize)> {
        if !is_frame_base_reg(rn) {
            return None;
        }
        if let Some(SymVal::EntrySp(base_off)) = self.read_reg_sym(rn) {
            let eff_off = base_off.wrapping_add(imm as i64);
            if eff_off >= 0 && eff_off % 8 == 0 {
                let slot_idx = (eff_off as usize) / 8;
                if slot_idx + 1 < lay.num_stack_args() {
                    return Some((slot_idx, slot_idx + 1));
                }
            }
        }
        None
    }

    pub(super) fn join_with(&mut self, other: &AbsState, lay: &FrameLayout) -> Result<bool> {
        if self.sp_off != other.sp_off {
            bail!("conflicting sp_off across merge: {} vs {}", self.sp_off, other.sp_off);
        }
        let mut changed = false;
        let can_mat = |v: &AbsVal| -> bool {
            match v {
                AbsVal::Ssa => true,
                AbsVal::Sym(SymVal::EntrySp(off)) => {
                    let rel = lay.frame_size as i64 + *off;
                    rel >= 0 && lay.find_alloca_ptr(rel as usize).is_some()
                }
                _ => false,
            }
        };
        let join_val = |a: &AbsVal, b: &AbsVal| -> AbsVal {
            if a == b {
                a.clone()
            } else if can_mat(a) && can_mat(b) {
                AbsVal::Ssa
            } else {
                AbsVal::MaybeDef
            }
        };
        for i in 0..31 {
            let nv = join_val(&self.gpr[i], &other.gpr[i]);
            if nv != self.gpr[i] {
                self.gpr[i] = nv;
                changed = true;
            }
        }
        for i in 0..32 {
            let nv = join_val(&self.vreg[i], &other.vreg[i]);
            if nv != self.vreg[i] {
                self.vreg[i] = nv;
                changed = true;
            }
        }
        for i in 0..self.slots.len() {
            let mut nv = join_val(&self.slots[i], &other.slots[i]);
            let nty = if nv == AbsVal::Ssa {
                match (self.slot_tys[i], other.slot_tys[i]) {
                    (Some(t1), Some(t2)) if t1 == t2 => Some(t1),
                    (Some(t), None) | (None, Some(t)) => Some(t),
                    (Some(_), Some(_)) => {
                        nv = AbsVal::MaybeDef;
                        None
                    }
                    (None, None) => None,
                }
            } else {
                None
            };
            if nv != self.slots[i] || nty != self.slot_tys[i] {
                self.slots[i] = nv;
                self.slot_tys[i] = nty;
                changed = true;
            }
        }
        let nd = self.d_saved & other.d_saved;
        if nd != self.d_saved {
            self.d_saved = nd;
            changed = true;
        }
        let nfl = self.flags_def && other.flags_def;
        if nfl != self.flags_def {
            self.flags_def = nfl;
            changed = true;
        }
        Ok(changed)
    }

    /// Execute one `FnMachInst` abstractly and return `(uses_in_slot_order, defs, use_flags, def_flags)`.
    pub(super) fn step_inst(
        &mut self,
        lay: &FrameLayout,
        mi: &FnMachInst,
    ) -> Result<(Vec<Loc>, BTreeSet<Loc>, bool, bool)> {
        let mut uses = Vec::new();
        let mut defs = BTreeSet::new();
        let mut use_fl = false;
        let mut def_fl = false;
        let add_gpr_use = |vec: &mut Vec<Loc>, r: Reg| {
            if let Reg::Gpr(idx) = r {
                if idx < 31 {
                    vec.push(Loc::Gpr(idx));
                }
            }
        };
        let add_gpr_use_if_def = |vec: &mut Vec<Loc>, gpr: &[AbsVal; 31], r: Reg| {
            if let Reg::Gpr(idx) = r {
                if idx < 31 && gpr[idx as usize] != AbsVal::Undef {
                    vec.push(Loc::Gpr(idx));
                }
            }
        };
        let add_gpr_def = |set: &mut BTreeSet<Loc>, r: Reg| {
            if let Reg::Gpr(idx) = r {
                if idx < 31 {
                    set.insert(Loc::Gpr(idx));
                }
            }
        };

        match &mi.reloc {
            RelocExpect::Call26 {
                arg_count,
                ret_count,
                varg_count,
                vret_count,
                ..
            }
            | RelocExpect::Call26Sret {
                arg_count,
                ret_count,
                varg_count,
                vret_count,
                ..
            }
            | RelocExpect::SelfCall {
                arg_count,
                ret_count,
                varg_count,
                vret_count,
                ..
            } => {
                if matches!(
                    mi.reloc,
                    RelocExpect::Call26Sret { .. } | RelocExpect::SelfCall { is_sret: true, .. }
                ) {
                    uses.push(Loc::Gpr(8));
                }
                for i in 0..*arg_count {
                    add_gpr_use_if_def(&mut uses, &self.gpr, Reg::Gpr(i as u8));
                }
                for i in 0..*varg_count {
                    if i < 8 && self.vreg[i] != AbsVal::Undef {
                        uses.push(Loc::Vreg(i as u8));
                    }
                }
                for i in 0..=18 {
                    defs.insert(Loc::Gpr(i));
                    self.gpr[i as usize] = AbsVal::Undef;
                }
                defs.insert(Loc::Gpr(30));
                self.gpr[30] = AbsVal::Undef;
                for i in 0..32u8 {
                    if !(8..16).contains(&i) {
                        defs.insert(Loc::Vreg(i));
                        self.vreg[i as usize] = AbsVal::Undef;
                    }
                }
                def_fl = true;
                self.flags_def = false;
                if *ret_count >= 1 {
                    self.gpr[0] = AbsVal::Ssa;
                }
                if *ret_count >= 2 {
                    self.gpr[1] = AbsVal::Ssa;
                }
                for i in 0..(*vret_count).min(8) {
                    self.vreg[i] = AbsVal::Ssa;
                }
                return Ok((uses, defs, use_fl, def_fl));
            }
            RelocExpect::Jump26 {
                arg_count,
                varg_count,
                ..
            }
            | RelocExpect::Jump26Sret {
                arg_count,
                varg_count,
                ..
            }
            | RelocExpect::SelfTailCall {
                arg_count,
                varg_count,
                ..
            } => {
                if matches!(
                    mi.reloc,
                    RelocExpect::Jump26Sret { .. } | RelocExpect::SelfTailCall { is_sret: true, .. }
                ) {
                    uses.push(Loc::Gpr(8));
                }
                for i in 0..*arg_count {
                    add_gpr_use_if_def(&mut uses, &self.gpr, Reg::Gpr(i as u8));
                }
                for i in 0..*varg_count {
                    if i < 8 && self.vreg[i] != AbsVal::Undef {
                        uses.push(Loc::Vreg(i as u8));
                    }
                }
                return Ok((uses, defs, use_fl, def_fl));
            }
            RelocExpect::AdrpAdd { rd, .. } | RelocExpect::GotPair { rd, .. } => {
                if *rd < 31 {
                    defs.insert(Loc::Gpr(*rd));
                    self.write_gpr(Reg::Gpr(*rd), AbsVal::Ssa);
                }
                return Ok((uses, defs, use_fl, def_fl));
            }
            RelocExpect::AdrpPage {
                sym_id,
                target,
                addend,
                rd,
            } => {
                add_gpr_def(&mut defs, *rd);
                self.write_gpr(
                    *rd,
                    AbsVal::Sym(SymVal::SymPage {
                        sym_id: *sym_id,
                        target: target.clone(),
                        addend: *addend,
                    }),
                );
                return Ok((uses, defs, use_fl, def_fl));
            }
            RelocExpect::AdrGotPage { sym_id, target, rd } => {
                add_gpr_def(&mut defs, *rd);
                self.write_gpr(
                    *rd,
                    AbsVal::Sym(SymVal::GotPage {
                        sym_id: *sym_id,
                        target: target.clone(),
                    }),
                );
                return Ok((uses, defs, use_fl, def_fl));
            }
            RelocExpect::AddLo12 { rd, rn, .. }
            | RelocExpect::Ld64GotLo12 { rt: rd, rn, .. } => {
                add_gpr_use(&mut uses, *rn);
                add_gpr_def(&mut defs, *rd);
                self.write_gpr(*rd, AbsVal::Ssa);
                return Ok((uses, defs, use_fl, def_fl));
            }
            RelocExpect::LdstLo12 { .. } => {
                match mi.inst {
                    Instr::Ldr {
                        rt,
                        addr: AddrMode::Offset(rn, 0),
                        ..
                    } => {
                        add_gpr_use(&mut uses, rn);
                        add_gpr_def(&mut defs, rt);
                        self.write_gpr(rt, AbsVal::Ssa);
                    }
                    Instr::Str {
                        rt,
                        addr: AddrMode::Offset(rn, 0),
                        ..
                    } => {
                        add_gpr_use(&mut uses, rn);
                        add_gpr_use(&mut uses, rt);
                    }
                    Instr::LdrSimd {
                        sz: SimdMemSize::Q128 | SimdMemSize::D64,
                        vt,
                        addr: AddrMode::Offset(rn, 0),
                    } => {
                        add_gpr_use(&mut uses, rn);
                        defs.insert(Loc::Vreg(vt));
                        self.clear_d_saved(vt);
                        self.vreg[vt as usize] = AbsVal::Ssa;
                    }
                    Instr::StrSimd {
                        sz: SimdMemSize::Q128 | SimdMemSize::D64,
                        vt,
                        addr: AddrMode::Offset(rn, 0),
                    } => {
                        add_gpr_use(&mut uses, rn);
                        uses.push(Loc::Vreg(vt));
                    }
                    other => bail!("ldstLo12 reloc on unsupported instruction {:?}", other),
                }
                return Ok((uses, defs, use_fl, def_fl));
            }
            RelocExpect::Blr {
                arg_count,
                ret_count,
                is_sret,
                varg_count,
                vret_count,
                ..
            } => {
                if let Instr::Blr(rn) = mi.inst {
                    add_gpr_use(&mut uses, rn);
                }
                if *is_sret {
                    uses.push(Loc::Gpr(8));
                }
                for i in 0..*arg_count {
                    add_gpr_use_if_def(&mut uses, &self.gpr, Reg::Gpr(i as u8));
                }
                for i in 0..*varg_count {
                    if i < 8 && self.vreg[i] != AbsVal::Undef {
                        uses.push(Loc::Vreg(i as u8));
                    }
                }
                for i in 0..=18 {
                    defs.insert(Loc::Gpr(i));
                    self.gpr[i as usize] = AbsVal::Undef;
                }
                defs.insert(Loc::Gpr(30));
                self.gpr[30] = AbsVal::Undef;
                for i in 0..32u8 {
                    if !(8..16).contains(&i) {
                        defs.insert(Loc::Vreg(i));
                        self.vreg[i as usize] = AbsVal::Undef;
                    }
                }
                def_fl = true;
                self.flags_def = false;
                if *ret_count >= 1 {
                    self.gpr[0] = AbsVal::Ssa;
                }
                if *ret_count >= 2 {
                    self.gpr[1] = AbsVal::Ssa;
                }
                for i in 0..(*vret_count).min(8) {
                    self.vreg[i] = AbsVal::Ssa;
                }
                return Ok((uses, defs, use_fl, def_fl));
            }
            RelocExpect::TailBr {
                arg_count,
                varg_count,
            } => {
                if let Instr::Br(rn) = mi.inst {
                    add_gpr_use(&mut uses, rn);
                }
                for i in 0..*arg_count {
                    add_gpr_use_if_def(&mut uses, &self.gpr, Reg::Gpr(i as u8));
                }
                for i in 0..*varg_count {
                    if i < 8 && self.vreg[i] != AbsVal::Undef {
                        uses.push(Loc::Vreg(i as u8));
                    }
                }
                return Ok((uses, defs, use_fl, def_fl));
            }
            RelocExpect::AdrAnchor { anchor_off } => {
                let Instr::Adr {
                    is_page: false, rd, ..
                } = mi.inst
                else {
                    bail!("adrAnchor reloc on unsupported instruction {:?}", mi.inst);
                };
                add_gpr_def(&mut defs, rd);
                self.write_gpr(
                    rd,
                    AbsVal::Sym(SymVal::CodeAnchor {
                        anchor_off: *anchor_off,
                    }),
                );
                return Ok((uses, defs, use_fl, def_fl));
            }
            RelocExpect::JumpTable { .. } => {
                if let Instr::Br(rn) = mi.inst {
                    add_gpr_use(&mut uses, rn);
                }
                return Ok((uses, defs, use_fl, def_fl));
            }
            RelocExpect::StackProbeLoop {
                lim_reg,
                step_pages,
                ..
            } => {
                if *lim_reg >= 31 || *step_pages == 0 {
                    bail!(
                        "invalid stackProbeLoop parameters lim_reg={} step_pages={}",
                        lim_reg,
                        step_pages
                    );
                }
                add_gpr_use(&mut uses, Reg::Gpr(*lim_reg));
                let Some(SymVal::EntrySp(lim_off)) = self.read_reg_sym(Reg::Gpr(*lim_reg)) else {
                    bail!(
                        "stackProbeLoop limit register x{} is not symbolic entrySp",
                        lim_reg
                    );
                };
                let step_bytes = (*step_pages as i64) * 4096;
                let diff = self.sp_off - lim_off;
                let frame_neg = -(lay.frame_size as i64);
                if diff <= 0
                    || diff % step_bytes != 0
                    || lim_off < frame_neg
                    || lim_off > 0
                    || lim_off % 16 != 0
                {
                    bail!(
                        "stackProbeLoop bounds failed: sp_off={}, lim_off={}, step_bytes={}, frame_size={}",
                        self.sp_off,
                        lim_off,
                        step_bytes,
                        lay.frame_size
                    );
                }
                let k = (diff / step_bytes) as usize;
                if k > 256 {
                    bail!("stackProbeLoop iteration count {} exceeds 256", k);
                }
                for _ in 0..k {
                    let probe_off = self.sp_off - step_bytes;
                    if probe_off < frame_neg || probe_off > 0 || probe_off % 16 != 0 {
                        bail!(
                            "stackProbeLoop probeOff {} out of frame [{}..0] or misaligned",
                            probe_off,
                            frame_neg
                        );
                    }
                    self.sp_off = probe_off;
                    if let Some(slot_id) = self.resolve_direct_slot(lay, Reg::Sp, 0, 8) {
                        defs.insert(Loc::Slot(slot_id));
                        self.slots[slot_id] = AbsVal::Undef;
                        self.slot_tys[slot_id] = None;
                    }
                }
                def_fl = true;
                self.flags_def = false;
                return Ok((uses, defs, use_fl, def_fl));
            }
            RelocExpect::None => {}
        }

        match mi.inst {
            Instr::Nop
            | Instr::Prfm { .. }
            | Instr::PrfmLit { .. }
            | Instr::Hint { .. }
            | Instr::Barrier { .. } => {}
            Instr::LdarStlr {
                is_load, rn, rt, ..
            } => {
                add_gpr_use(&mut uses, rn);
                if is_load {
                    add_gpr_def(&mut defs, rt);
                    self.write_gpr(rt, AbsVal::Ssa);
                } else {
                    add_gpr_use(&mut uses, rt);
                }
            }
            Instr::Ldapr { rn, rt, .. } | Instr::Ldxr { rn, rt, .. } => {
                add_gpr_use(&mut uses, rn);
                add_gpr_def(&mut defs, rt);
                self.write_gpr(rt, AbsVal::Ssa);
            }
            Instr::Stxr { rs, rn, rt, .. } => {
                add_gpr_use(&mut uses, rn);
                add_gpr_use(&mut uses, rt);
                add_gpr_def(&mut defs, rs);
                self.write_gpr(rs, AbsVal::Ssa);
            }
            Instr::AtomicRmw { rs, rn, rt, .. } => {
                add_gpr_use(&mut uses, rn);
                add_gpr_use(&mut uses, rs);
                add_gpr_def(&mut defs, rt);
                self.write_gpr(rt, AbsVal::Ssa);
            }
            Instr::Cas { rs, rn, rt, .. } => {
                add_gpr_use(&mut uses, rn);
                add_gpr_use(&mut uses, rs);
                add_gpr_use(&mut uses, rt);
                add_gpr_def(&mut defs, rs);
                self.write_gpr(rs, AbsVal::Ssa);
            }
            Instr::Adr { rd, .. } => {
                add_gpr_def(&mut defs, rd);
                self.write_gpr(rd, AbsVal::Ssa);
            }
            Instr::MoveWide { op, rd, .. } => {
                if matches!(op, MoveWideOp::MOVK) {
                    add_gpr_use(&mut uses, rd);
                }
                add_gpr_def(&mut defs, rd);
                self.write_gpr(rd, AbsVal::Ssa);
            }
            Instr::AddSubImm {
                w,
                op,
                rd,
                rn,
                imm12,
                shift12,
            } => {
                add_gpr_use(&mut uses, rn);
                add_gpr_def(&mut defs, rd);
                let imm_val = (imm12 as i64) * (if shift12 { 4096 } else { 1 });
                let mut handled_sym = false;
                if let Some(SymVal::EntrySp(base_off)) = self.read_reg_sym(rn) {
                    match (w, op, rd) {
                        (RegWidth::W64, AddSubOp::SUB, Reg::Sp) => {
                            self.sp_off = base_off - imm_val;
                            handled_sym = true;
                        }
                        (RegWidth::W64, AddSubOp::ADD, Reg::Sp) => {
                            self.sp_off = base_off + imm_val;
                            handled_sym = true;
                        }
                        (RegWidth::W64, AddSubOp::ADD, Reg::Gpr(_)) => {
                            let new_off = base_off + imm_val;
                            if -(lay.frame_size as i64) <= new_off && new_off <= 0 {
                                self.write_gpr(rd, AbsVal::Sym(SymVal::EntrySp(new_off)));
                                handled_sym = true;
                            }
                        }
                        (RegWidth::W64, AddSubOp::SUB, Reg::Gpr(_)) => {
                            let new_off = base_off - imm_val;
                            if -(lay.frame_size as i64) <= new_off && new_off <= 0 {
                                self.write_gpr(rd, AbsVal::Sym(SymVal::EntrySp(new_off)));
                                handled_sym = true;
                            }
                        }
                        _ => {}
                    }
                }
                if !handled_sym {
                    if op.sets_flags() {
                        def_fl = true;
                        self.flags_def = true;
                    }
                    self.write_gpr(rd, AbsVal::Ssa);
                }
            }
            Instr::AddSubShift { op, rd, rn, rm, .. } | Instr::AddSubExt { op, rd, rn, rm, .. } => {
                add_gpr_use(&mut uses, rn);
                add_gpr_use(&mut uses, rm);
                add_gpr_def(&mut defs, rd);
                if op.sets_flags() {
                    def_fl = true;
                    self.flags_def = true;
                }
                self.write_gpr(rd, AbsVal::Ssa);
            }
            Instr::AddSubCarry { op, rd, rn, rm, .. } => {
                add_gpr_use(&mut uses, rn);
                add_gpr_use(&mut uses, rm);
                use_fl = true;
                add_gpr_def(&mut defs, rd);
                if op.sets_flags() {
                    def_fl = true;
                    self.flags_def = true;
                }
                self.write_gpr(rd, AbsVal::Ssa);
            }
            Instr::LogicalImm { op, rd, rn, .. } => {
                add_gpr_use(&mut uses, rn);
                add_gpr_def(&mut defs, rd);
                if matches!(op, LogicalOp::ANDS | LogicalOp::BICS) {
                    def_fl = true;
                    self.flags_def = true;
                }
                self.write_gpr(rd, AbsVal::Ssa);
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
                add_gpr_use(&mut uses, rn);
                add_gpr_use(&mut uses, rm);
                add_gpr_def(&mut defs, rd);
                if w == RegWidth::W64
                    && op == LogicalOp::ORR
                    && rn == Reg::Xzr
                    && sh == ShiftType::LSL
                    && amt == 0
                {
                    if let Some(sv) = self.read_reg_sym(rm) {
                        self.write_gpr(rd, AbsVal::Sym(sv));
                        return Ok((uses, defs, use_fl, def_fl));
                    }
                }
                if matches!(op, LogicalOp::ANDS | LogicalOp::BICS) {
                    def_fl = true;
                    self.flags_def = true;
                }
                self.write_gpr(rd, AbsVal::Ssa);
            }
            Instr::CondSelect { rd, rn, rm, .. } => {
                add_gpr_use(&mut uses, rn);
                add_gpr_use(&mut uses, rm);
                use_fl = true;
                add_gpr_def(&mut defs, rd);
                self.write_gpr(rd, AbsVal::Ssa);
            }
            Instr::CondCompareReg { rn, rm, .. } => {
                add_gpr_use(&mut uses, rn);
                add_gpr_use(&mut uses, rm);
                use_fl = true;
                def_fl = true;
                self.flags_def = true;
            }
            Instr::CondCompareImm { rn, .. } => {
                add_gpr_use(&mut uses, rn);
                use_fl = true;
                def_fl = true;
                self.flags_def = true;
            }
            Instr::Ldr {
                rw,
                mw,
                signed,
                rt,
                addr,
            } => {
                if let (
                    RegWidth::W64,
                    MemWidth::X64,
                    false,
                    AddrMode::PostIndex(Reg::Sp, imm),
                ) = (rw, mw, signed, addr)
                {
                    let Some(slot_id) = self.resolve_direct_slot(lay, Reg::Sp, 0, 8) else {
                        bail!("ldr PostIndex SP did not resolve to private slot");
                    };
                    uses.push(Loc::Slot(slot_id));
                    add_gpr_def(&mut defs, rt);
                    let sv = self.slots[slot_id].clone();
                    self.sp_off += imm as i64;
                    self.write_gpr(rt, sv);
                    return Ok((uses, defs, use_fl, def_fl));
                }
                if let (
                    RegWidth::W64,
                    MemWidth::X64,
                    false,
                    AddrMode::Offset(rn, imm) | AddrMode::UnscaledOffset(rn, imm),
                ) = (rw, mw, signed, addr)
                {
                    if let Some(slot_id) = self.resolve_direct_slot(lay, rn, imm, 8) {
                        add_gpr_use(&mut uses, rn);
                        uses.push(Loc::Slot(slot_id));
                        add_gpr_def(&mut defs, rt);
                        let sv = self.slots[slot_id].clone();
                        self.write_gpr(rt, sv);
                        return Ok((uses, defs, use_fl, def_fl));
                    }
                }
                if let (
                    RegWidth::W32,
                    MemWidth::W32,
                    false,
                    AddrMode::Offset(rn, imm) | AddrMode::UnscaledOffset(rn, imm),
                ) = (rw, mw, signed, addr)
                {
                    if let Some(slot_id) = self.resolve_direct_slot(lay, rn, imm, 8) {
                        add_gpr_use(&mut uses, rn);
                        uses.push(Loc::Slot(slot_id));
                        add_gpr_def(&mut defs, rt);
                        self.write_gpr(rt, AbsVal::Ssa);
                        return Ok((uses, defs, use_fl, def_fl));
                    }
                }
                if let AddrMode::Offset(rn, imm) | AddrMode::UnscaledOffset(rn, imm) = addr {
                    if let Some((slot_idx, _)) =
                        self.resolve_direct_stack_arg(lay, rn, imm, mw.bytes())
                    {
                        add_gpr_use(&mut uses, rn);
                        uses.push(Loc::StackArg(slot_idx));
                        add_gpr_def(&mut defs, rt);
                        self.write_gpr(rt, AbsVal::Ssa);
                        return Ok((uses, defs, use_fl, def_fl));
                    }
                }
                match addr {
                    AddrMode::Offset(rn, _) | AddrMode::UnscaledOffset(rn, _) => {
                        add_gpr_use(&mut uses, rn);
                    }
                    AddrMode::PreIndex(rn, _) | AddrMode::PostIndex(rn, _) => {
                        add_gpr_use(&mut uses, rn);
                        add_gpr_def(&mut defs, rn);
                        self.write_gpr(rn, AbsVal::Ssa);
                    }
                    AddrMode::RegOffset(rn, rm, _, _) => {
                        add_gpr_use(&mut uses, rn);
                        add_gpr_use(&mut uses, rm);
                    }
                }
                add_gpr_def(&mut defs, rt);
                self.write_gpr(rt, AbsVal::Ssa);
            }
            Instr::Str { mw, rt, addr } => {
                if let (MemWidth::X64, AddrMode::PreIndex(Reg::Sp, imm)) = (mw, addr) {
                    let v_slot = self.read_reg_abs_for_slot64(rt);
                    self.sp_off += imm as i64;
                    if let Some(slot_id) = self.resolve_direct_slot(lay, Reg::Sp, 0, 8) {
                        add_gpr_use_if_def(&mut uses, &self.gpr, rt);
                        defs.insert(Loc::Slot(slot_id));
                        self.slots[slot_id] = v_slot;
                        self.slot_tys[slot_id] = Some(IrTy::I64);
                    } else {
                        add_gpr_use(&mut uses, rt);
                    }
                    return Ok((uses, defs, use_fl, def_fl));
                }
                if let (MemWidth::X64, AddrMode::PostIndex(Reg::Sp, imm)) = (mw, addr) {
                    let v_slot = self.read_reg_abs_for_slot64(rt);
                    let slot_opt = self.resolve_direct_slot(lay, Reg::Sp, 0, 8);
                    self.sp_off += imm as i64;
                    if let Some(slot_id) = slot_opt {
                        add_gpr_use_if_def(&mut uses, &self.gpr, rt);
                        defs.insert(Loc::Slot(slot_id));
                        self.slots[slot_id] = v_slot;
                        self.slot_tys[slot_id] = Some(IrTy::I64);
                    } else {
                        add_gpr_use(&mut uses, rt);
                    }
                    return Ok((uses, defs, use_fl, def_fl));
                }
                if let (
                    MemWidth::X64,
                    AddrMode::Offset(rn, imm) | AddrMode::UnscaledOffset(rn, imm),
                ) = (mw, addr)
                {
                    if let Some(slot_id) = self.resolve_direct_slot(lay, rn, imm, 8) {
                        add_gpr_use(&mut uses, rn);
                        add_gpr_use_if_def(&mut uses, &self.gpr, rt);
                        defs.insert(Loc::Slot(slot_id));
                        self.slots[slot_id] = self.read_reg_abs_for_slot64(rt);
                        self.slot_tys[slot_id] = Some(IrTy::I64);
                        return Ok((uses, defs, use_fl, def_fl));
                    }
                }
                if let (
                    MemWidth::W32,
                    AddrMode::Offset(rn, imm) | AddrMode::UnscaledOffset(rn, imm),
                ) = (mw, addr)
                {
                    if let Some(slot_id) = self.resolve_direct_slot(lay, rn, imm, 8) {
                        add_gpr_use(&mut uses, rn);
                        add_gpr_use(&mut uses, rt);
                        defs.insert(Loc::Slot(slot_id));
                        self.slots[slot_id] = AbsVal::Ssa;
                        self.slot_tys[slot_id] = Some(IrTy::I32);
                        return Ok((uses, defs, use_fl, def_fl));
                    }
                }
                let rt_def = !matches!(
                    rt,
                    Reg::Gpr(idx) if idx < 31 && self.gpr[idx as usize] == AbsVal::Undef
                );
                match addr {
                    AddrMode::Offset(rn, _) | AddrMode::UnscaledOffset(rn, _) => {
                        add_gpr_use(&mut uses, rn);
                    }
                    AddrMode::PreIndex(rn, _) | AddrMode::PostIndex(rn, _) => {
                        add_gpr_use(&mut uses, rn);
                        add_gpr_def(&mut defs, rn);
                        self.write_gpr(rn, AbsVal::Ssa);
                    }
                    AddrMode::RegOffset(rn, rm, _, _) => {
                        add_gpr_use(&mut uses, rn);
                        add_gpr_use(&mut uses, rm);
                    }
                }
                if rt_def {
                    add_gpr_use(&mut uses, rt);
                }
            }
            Instr::Stp {
                w: RegWidth::W64,
                rt1,
                rt2,
                addr: AddrMode::Offset(rn, imm),
            } => {
                if let Some((s1, s2)) = self.resolve_direct_slot_pair(lay, rn, imm) {
                    add_gpr_use(&mut uses, rn);
                    add_gpr_use_if_def(&mut uses, &self.gpr, rt1);
                    add_gpr_use_if_def(&mut uses, &self.gpr, rt2);
                    defs.insert(Loc::Slot(s1));
                    defs.insert(Loc::Slot(s2));
                    self.slots[s1] = self.read_reg_abs_for_slot64(rt1);
                    self.slots[s2] = self.read_reg_abs_for_slot64(rt2);
                    self.slot_tys[s1] = Some(IrTy::I64);
                    self.slot_tys[s2] = Some(IrTy::I64);
                } else {
                    add_gpr_use(&mut uses, rn);
                    add_gpr_use_if_def(&mut uses, &self.gpr, rt1);
                    add_gpr_use_if_def(&mut uses, &self.gpr, rt2);
                }
            }
            Instr::Stp {
                w: RegWidth::W64,
                rt1,
                rt2,
                addr: AddrMode::PreIndex(Reg::Sp, imm),
            } => {
                let v1 = self.read_reg_abs_for_slot64(rt1);
                let v2 = self.read_reg_abs_for_slot64(rt2);
                self.sp_off += imm as i64;
                let Some((s1, s2)) = self.resolve_direct_slot_pair(lay, Reg::Sp, 0) else {
                    bail!("stp PreIndex SP did not resolve to private slot pair");
                };
                add_gpr_use_if_def(&mut uses, &self.gpr, rt1);
                add_gpr_use_if_def(&mut uses, &self.gpr, rt2);
                defs.insert(Loc::Slot(s1));
                defs.insert(Loc::Slot(s2));
                self.slots[s1] = v1;
                self.slots[s2] = v2;
                self.slot_tys[s1] = Some(IrTy::I64);
                self.slot_tys[s2] = Some(IrTy::I64);
            }
            Instr::Stp {
                w: RegWidth::W64 | RegWidth::W32,
                rt1,
                rt2,
                addr,
            } => match addr {
                AddrMode::Offset(rn, _) | AddrMode::UnscaledOffset(rn, _) => {
                    add_gpr_use(&mut uses, rn);
                    add_gpr_use_if_def(&mut uses, &self.gpr, rt1);
                    add_gpr_use_if_def(&mut uses, &self.gpr, rt2);
                }
                AddrMode::PreIndex(rn, _) | AddrMode::PostIndex(rn, _) if rn != Reg::Sp => {
                    add_gpr_use(&mut uses, rn);
                    add_gpr_use_if_def(&mut uses, &self.gpr, rt1);
                    add_gpr_use_if_def(&mut uses, &self.gpr, rt2);
                    add_gpr_def(&mut defs, rn);
                    self.write_gpr(rn, AbsVal::Ssa);
                }
                other => bail!("unsupported Stp addr mode {:?} in --mode fn analysis", other),
            },
            Instr::Ldp {
                w: RegWidth::W64,
                signed: false,
                rt1,
                rt2,
                addr: AddrMode::Offset(rn, imm),
            } => {
                if let Some((s1, s2)) = self.resolve_direct_slot_pair(lay, rn, imm) {
                    add_gpr_use(&mut uses, rn);
                    uses.push(Loc::Slot(s1));
                    uses.push(Loc::Slot(s2));
                    add_gpr_def(&mut defs, rt1);
                    add_gpr_def(&mut defs, rt2);
                    let v1 = self.slots[s1].clone();
                    let v2 = self.slots[s2].clone();
                    self.write_gpr(rt1, v1);
                    self.write_gpr(rt2, v2);
                } else if let Some((s1, s2)) = self.resolve_direct_stack_arg_pair(lay, rn, imm) {
                    add_gpr_use(&mut uses, rn);
                    uses.push(Loc::StackArg(s1));
                    uses.push(Loc::StackArg(s2));
                    add_gpr_def(&mut defs, rt1);
                    add_gpr_def(&mut defs, rt2);
                    self.write_gpr(rt1, AbsVal::Ssa);
                    self.write_gpr(rt2, AbsVal::Ssa);
                } else {
                    add_gpr_use(&mut uses, rn);
                    add_gpr_def(&mut defs, rt1);
                    add_gpr_def(&mut defs, rt2);
                    self.write_gpr(rt1, AbsVal::Ssa);
                    self.write_gpr(rt2, AbsVal::Ssa);
                }
            }
            Instr::Ldp {
                w: RegWidth::W64,
                signed: false,
                rt1,
                rt2,
                addr: AddrMode::PostIndex(Reg::Sp, imm),
            } => {
                let Some((s1, s2)) = self.resolve_direct_slot_pair(lay, Reg::Sp, 0) else {
                    bail!("ldp PostIndex SP did not resolve to private slot pair");
                };
                uses.push(Loc::Slot(s1));
                uses.push(Loc::Slot(s2));
                add_gpr_def(&mut defs, rt1);
                add_gpr_def(&mut defs, rt2);
                let v1 = self.slots[s1].clone();
                let v2 = self.slots[s2].clone();
                self.sp_off += imm as i64;
                self.write_gpr(rt1, v1);
                self.write_gpr(rt2, v2);
            }
            Instr::Ldp {
                w: RegWidth::W64 | RegWidth::W32,
                signed,
                rt1,
                rt2,
                addr,
            } if !signed || matches!(mi.inst, Instr::Ldp { w: RegWidth::W64, signed: true, .. }) => {
                if let AddrMode::Offset(rn, imm) = addr {
                    if let Some((slot_idx, 0)) = self.resolve_direct_stack_arg(lay, rn, imm, 8) {
                        add_gpr_use(&mut uses, rn);
                        uses.push(Loc::StackArg(slot_idx));
                        add_gpr_def(&mut defs, rt1);
                        add_gpr_def(&mut defs, rt2);
                        self.write_gpr(rt1, AbsVal::Ssa);
                        self.write_gpr(rt2, AbsVal::Ssa);
                        return Ok((uses, defs, use_fl, def_fl));
                    }
                }
                match addr {
                    AddrMode::Offset(rn, _) | AddrMode::UnscaledOffset(rn, _) => {
                        add_gpr_use(&mut uses, rn);
                    }
                    AddrMode::PreIndex(rn, _) | AddrMode::PostIndex(rn, _) if rn != Reg::Sp => {
                        add_gpr_use(&mut uses, rn);
                        add_gpr_def(&mut defs, rn);
                        self.write_gpr(rn, AbsVal::Ssa);
                    }
                    other => bail!("unsupported Ldp addr mode {:?} in --mode fn analysis", other),
                }
                add_gpr_def(&mut defs, rt1);
                add_gpr_def(&mut defs, rt2);
                self.write_gpr(rt1, AbsVal::Ssa);
                self.write_gpr(rt2, AbsVal::Ssa);
            }
            Instr::DataProc1 { rd, rn, .. } => {
                add_gpr_use(&mut uses, rn);
                add_gpr_def(&mut defs, rd);
                self.write_gpr(rd, AbsVal::Ssa);
            }
            Instr::Bitfield { op, rd, rn, .. } => {
                if matches!(op, BitfieldOp::BFM) {
                    add_gpr_use(&mut uses, rd);
                }
                add_gpr_use(&mut uses, rn);
                add_gpr_def(&mut defs, rd);
                self.write_gpr(rd, AbsVal::Ssa);
            }
            Instr::DataProc2 { rd, rn, rm, .. } | Instr::Extr { rd, rn, rm, .. } => {
                add_gpr_use(&mut uses, rn);
                add_gpr_use(&mut uses, rm);
                add_gpr_def(&mut defs, rd);
                self.write_gpr(rd, AbsVal::Ssa);
            }
            Instr::DataProc3 { rd, rn, rm, ra, .. } => {
                add_gpr_use(&mut uses, rn);
                add_gpr_use(&mut uses, rm);
                add_gpr_use(&mut uses, ra);
                add_gpr_def(&mut defs, rd);
                self.write_gpr(rd, AbsVal::Ssa);
            }
            Instr::LdrSimd { sz, vt, addr } => {
                if let (SimdMemSize::D64, AddrMode::PostIndex(Reg::Sp, imm)) = (sz, addr) {
                    let Some(slot_id) = self.resolve_direct_slot(lay, Reg::Sp, 0, 8) else {
                        bail!("ldrSimd PostIndex SP did not resolve to private slot");
                    };
                    uses.push(Loc::Slot(slot_id));
                    defs.insert(Loc::Vreg(vt));
                    let sv = self.slots[slot_id].clone();
                    self.sp_off += imm as i64;
                    self.vreg[vt as usize] = AbsVal::Undef;
                    if is_callee_saved_vreg_idx(vt)
                        && sv == AbsVal::Sym(SymVal::SavedD(vt - 8))
                    {
                        self.set_d_saved(vt);
                    } else {
                        self.clear_d_saved(vt);
                    }
                    return Ok((uses, defs, use_fl, def_fl));
                }
                if let (
                    SimdMemSize::D64,
                    AddrMode::Offset(rn, imm) | AddrMode::UnscaledOffset(rn, imm),
                ) = (sz, addr)
                {
                    if let Some(slot_id) = self.resolve_direct_slot(lay, rn, imm, 8) {
                        add_gpr_use(&mut uses, rn);
                        uses.push(Loc::Slot(slot_id));
                        defs.insert(Loc::Vreg(vt));
                        let sv = self.slots[slot_id].clone();
                        self.vreg[vt as usize] = AbsVal::Undef;
                        if is_callee_saved_vreg_idx(vt)
                            && sv == AbsVal::Sym(SymVal::SavedD(vt - 8))
                        {
                            self.set_d_saved(vt);
                        } else {
                            self.clear_d_saved(vt);
                        }
                        return Ok((uses, defs, use_fl, def_fl));
                    }
                    if let Some((slot_idx, 0)) = self.resolve_direct_stack_arg(lay, rn, imm, 8) {
                        add_gpr_use(&mut uses, rn);
                        uses.push(Loc::StackArg(slot_idx));
                        defs.insert(Loc::Vreg(vt));
                        self.clear_d_saved(vt);
                        self.vreg[vt as usize] = AbsVal::Ssa;
                        return Ok((uses, defs, use_fl, def_fl));
                    }
                }
                if let (
                    SimdMemSize::Q128,
                    AddrMode::Offset(rn, imm) | AddrMode::UnscaledOffset(rn, imm),
                ) = (sz, addr)
                {
                    if let Some((s1, s2)) = self.resolve_direct_stack_arg_pair(lay, rn, imm) {
                        add_gpr_use(&mut uses, rn);
                        uses.push(Loc::StackArg(s1));
                        uses.push(Loc::StackArg(s2));
                        defs.insert(Loc::Vreg(vt));
                        self.clear_d_saved(vt);
                        self.vreg[vt as usize] = AbsVal::Ssa;
                        return Ok((uses, defs, use_fl, def_fl));
                    }
                }
                match addr {
                    AddrMode::Offset(rn, _) | AddrMode::UnscaledOffset(rn, _) => {
                        add_gpr_use(&mut uses, rn);
                    }
                    AddrMode::PreIndex(rn, _) | AddrMode::PostIndex(rn, _) => {
                        add_gpr_use(&mut uses, rn);
                        add_gpr_def(&mut defs, rn);
                        self.write_gpr(rn, AbsVal::Ssa);
                    }
                    AddrMode::RegOffset(rn, rm, _, _) => {
                        add_gpr_use(&mut uses, rn);
                        add_gpr_use(&mut uses, rm);
                    }
                }
                defs.insert(Loc::Vreg(vt));
                self.clear_d_saved(vt);
                self.vreg[vt as usize] = AbsVal::Ssa;
            }
            Instr::StrSimd { sz, vt, addr } => {
                if let (SimdMemSize::D64, AddrMode::PreIndex(Reg::Sp, imm)) = (sz, addr) {
                    let saved = self.is_d_saved(vt);
                    self.sp_off += imm as i64;
                    let Some(slot_id) = self.resolve_direct_slot(lay, Reg::Sp, 0, 8) else {
                        bail!("strSimd PreIndex SP did not resolve to private slot");
                    };
                    defs.insert(Loc::Slot(slot_id));
                    self.slots[slot_id] = if saved {
                        AbsVal::Sym(SymVal::SavedD(vt - 8))
                    } else {
                        AbsVal::Undef
                    };
                    self.slot_tys[slot_id] = Some(IrTy::I64);
                    return Ok((uses, defs, use_fl, def_fl));
                }
                if let (
                    SimdMemSize::D64,
                    AddrMode::Offset(rn, imm) | AddrMode::UnscaledOffset(rn, imm),
                ) = (sz, addr)
                {
                    if let Some(slot_id) = self.resolve_direct_slot(lay, rn, imm, 8) {
                        add_gpr_use(&mut uses, rn);
                        defs.insert(Loc::Slot(slot_id));
                        self.slots[slot_id] = if self.is_d_saved(vt) {
                            AbsVal::Sym(SymVal::SavedD(vt - 8))
                        } else {
                            AbsVal::Undef
                        };
                        self.slot_tys[slot_id] = Some(IrTy::I64);
                        return Ok((uses, defs, use_fl, def_fl));
                    }
                }
                match addr {
                    AddrMode::Offset(rn, _) | AddrMode::UnscaledOffset(rn, _) => {
                        add_gpr_use(&mut uses, rn);
                    }
                    AddrMode::PreIndex(rn, _) | AddrMode::PostIndex(rn, _) => {
                        add_gpr_use(&mut uses, rn);
                        add_gpr_def(&mut defs, rn);
                        self.write_gpr(rn, AbsVal::Ssa);
                    }
                    AddrMode::RegOffset(rn, rm, _, _) => {
                        add_gpr_use(&mut uses, rn);
                        add_gpr_use(&mut uses, rm);
                    }
                }
                uses.push(Loc::Vreg(vt));
            }
            Instr::LdpSimd { sz, vt1, vt2, addr } => {
                if let (SimdMemSize::D64, AddrMode::PostIndex(Reg::Sp, imm)) = (sz, addr) {
                    let Some((s1, s2)) = self.resolve_direct_slot_pair(lay, Reg::Sp, 0) else {
                        bail!("ldpSimd PostIndex SP did not resolve to private slot pair");
                    };
                    uses.push(Loc::Slot(s1));
                    uses.push(Loc::Slot(s2));
                    defs.insert(Loc::Vreg(vt1));
                    defs.insert(Loc::Vreg(vt2));
                    let sv1 = self.slots[s1].clone();
                    let sv2 = self.slots[s2].clone();
                    self.sp_off += imm as i64;
                    self.vreg[vt1 as usize] = AbsVal::Undef;
                    self.vreg[vt2 as usize] = AbsVal::Undef;
                    if is_callee_saved_vreg_idx(vt1)
                        && sv1 == AbsVal::Sym(SymVal::SavedD(vt1 - 8))
                    {
                        self.set_d_saved(vt1);
                    } else {
                        self.clear_d_saved(vt1);
                    }
                    if is_callee_saved_vreg_idx(vt2)
                        && sv2 == AbsVal::Sym(SymVal::SavedD(vt2 - 8))
                    {
                        self.set_d_saved(vt2);
                    } else {
                        self.clear_d_saved(vt2);
                    }
                    return Ok((uses, defs, use_fl, def_fl));
                }
                if let (SimdMemSize::D64, AddrMode::Offset(rn, imm)) = (sz, addr) {
                    if let Some((s1, s2)) = self.resolve_direct_slot_pair(lay, rn, imm) {
                        add_gpr_use(&mut uses, rn);
                        uses.push(Loc::Slot(s1));
                        uses.push(Loc::Slot(s2));
                        defs.insert(Loc::Vreg(vt1));
                        defs.insert(Loc::Vreg(vt2));
                        let sv1 = self.slots[s1].clone();
                        let sv2 = self.slots[s2].clone();
                        self.vreg[vt1 as usize] = AbsVal::Undef;
                        self.vreg[vt2 as usize] = AbsVal::Undef;
                        if is_callee_saved_vreg_idx(vt1)
                            && sv1 == AbsVal::Sym(SymVal::SavedD(vt1 - 8))
                        {
                            self.set_d_saved(vt1);
                        } else {
                            self.clear_d_saved(vt1);
                        }
                        if is_callee_saved_vreg_idx(vt2)
                            && sv2 == AbsVal::Sym(SymVal::SavedD(vt2 - 8))
                        {
                            self.set_d_saved(vt2);
                        } else {
                            self.clear_d_saved(vt2);
                        }
                        return Ok((uses, defs, use_fl, def_fl));
                    }
                }
                match addr {
                    AddrMode::Offset(rn, _) | AddrMode::UnscaledOffset(rn, _) => {
                        add_gpr_use(&mut uses, rn);
                    }
                    AddrMode::PreIndex(rn, _) | AddrMode::PostIndex(rn, _) => {
                        add_gpr_use(&mut uses, rn);
                        add_gpr_def(&mut defs, rn);
                        self.write_gpr(rn, AbsVal::Ssa);
                    }
                    AddrMode::RegOffset(rn, rm, _, _) => {
                        add_gpr_use(&mut uses, rn);
                        add_gpr_use(&mut uses, rm);
                    }
                }
                defs.insert(Loc::Vreg(vt1));
                defs.insert(Loc::Vreg(vt2));
                self.clear_d_saved(vt1);
                self.clear_d_saved(vt2);
                self.vreg[vt1 as usize] = AbsVal::Ssa;
                self.vreg[vt2 as usize] = AbsVal::Ssa;
            }
            Instr::StpSimd { sz, vt1, vt2, addr } => {
                if let (SimdMemSize::D64, AddrMode::PreIndex(Reg::Sp, imm)) = (sz, addr) {
                    let saved1 = self.is_d_saved(vt1);
                    let saved2 = self.is_d_saved(vt2);
                    self.sp_off += imm as i64;
                    let Some((s1, s2)) = self.resolve_direct_slot_pair(lay, Reg::Sp, 0) else {
                        bail!("stpSimd PreIndex SP did not resolve to private slot pair");
                    };
                    defs.insert(Loc::Slot(s1));
                    defs.insert(Loc::Slot(s2));
                    self.slots[s1] = if saved1 {
                        AbsVal::Sym(SymVal::SavedD(vt1 - 8))
                    } else {
                        AbsVal::Undef
                    };
                    self.slots[s2] = if saved2 {
                        AbsVal::Sym(SymVal::SavedD(vt2 - 8))
                    } else {
                        AbsVal::Undef
                    };
                    self.slot_tys[s1] = Some(IrTy::I64);
                    self.slot_tys[s2] = Some(IrTy::I64);
                    return Ok((uses, defs, use_fl, def_fl));
                }
                if let (SimdMemSize::D64, AddrMode::Offset(rn, imm)) = (sz, addr) {
                    if let Some((s1, s2)) = self.resolve_direct_slot_pair(lay, rn, imm) {
                        add_gpr_use(&mut uses, rn);
                        defs.insert(Loc::Slot(s1));
                        defs.insert(Loc::Slot(s2));
                        self.slots[s1] = if self.is_d_saved(vt1) {
                            AbsVal::Sym(SymVal::SavedD(vt1 - 8))
                        } else {
                            AbsVal::Undef
                        };
                        self.slots[s2] = if self.is_d_saved(vt2) {
                            AbsVal::Sym(SymVal::SavedD(vt2 - 8))
                        } else {
                            AbsVal::Undef
                        };
                        self.slot_tys[s1] = Some(IrTy::I64);
                        self.slot_tys[s2] = Some(IrTy::I64);
                        return Ok((uses, defs, use_fl, def_fl));
                    }
                }
                match addr {
                    AddrMode::Offset(rn, _) | AddrMode::UnscaledOffset(rn, _) => {
                        add_gpr_use(&mut uses, rn);
                    }
                    AddrMode::PreIndex(rn, _) | AddrMode::PostIndex(rn, _) => {
                        add_gpr_use(&mut uses, rn);
                        add_gpr_def(&mut defs, rn);
                        self.write_gpr(rn, AbsVal::Ssa);
                    }
                    AddrMode::RegOffset(rn, rm, _, _) => {
                        add_gpr_use(&mut uses, rn);
                        add_gpr_use(&mut uses, rm);
                    }
                }
                uses.push(Loc::Vreg(vt1));
                uses.push(Loc::Vreg(vt2));
            }
            Instr::FmovGprVec {
                sf,
                ftype,
                rmode,
                opcode,
                rn,
                rd,
            } => match classify_fmov_gpr_vec(sf, ftype, rmode, opcode) {
                Some(
                    FmovGprVecKind::ToGpr64FromD
                    | FmovGprVecKind::ToGpr32FromS
                    | FmovGprVecKind::ToGpr64FromHiD,
                ) => {
                    uses.push(Loc::Vreg(rn));
                    let r_rd = Reg::from_zr(rd as u32);
                    add_gpr_def(&mut defs, r_rd);
                    self.write_gpr(r_rd, AbsVal::Ssa);
                }
                Some(FmovGprVecKind::ToDFromGpr64 | FmovGprVecKind::ToSFromGpr32) => {
                    add_gpr_use(&mut uses, Reg::from_zr(rn as u32));
                    defs.insert(Loc::Vreg(rd));
                    self.clear_d_saved(rd);
                    self.vreg[rd as usize] = AbsVal::Ssa;
                }
                Some(FmovGprVecKind::ToHiDFromGpr64) => {
                    uses.push(Loc::Vreg(rd));
                    add_gpr_use(&mut uses, Reg::from_zr(rn as u32));
                    defs.insert(Loc::Vreg(rd));
                    self.clear_d_saved(rd);
                    self.vreg[rd as usize] = AbsVal::Ssa;
                }
                None => {
                    bail!(
                        "unsupported fmovGprVec (sf={} ftype={} rmode={} opc={})",
                        sf,
                        ftype,
                        rmode,
                        opcode
                    );
                }
            },
            Instr::SimdImmShift {
                q,
                op,
                immh,
                immb,
                opcode,
                rn,
                rd,
            } => {
                if immh == 0 {
                    if eval_simd_movi_imm(q, op, immh, immb, opcode, rn).is_some() {
                        // pure constant
                    } else if valid_simd_mod_imm_rmw(opcode) {
                        uses.push(Loc::Vreg(rd));
                    } else {
                        bail!("unsupported simdImmShift modified immediate");
                    }
                } else {
                    if !valid_simd_imm_shift(q, op, immh, opcode) {
                        bail!("unsupported simdImmShift");
                    }
                    uses.push(Loc::Vreg(rn));
                    if simd_imm_shift_is_rmw(q, op, opcode) {
                        uses.push(Loc::Vreg(rd));
                    }
                }
                defs.insert(Loc::Vreg(rd));
                self.clear_d_saved(rd);
                self.vreg[rd as usize] = AbsVal::Ssa;
            }
            Instr::SimdInsDup {
                q,
                op,
                imm5,
                imm4,
                rn,
                rd,
            } => match classify_simd_ins_dup(q, op, imm5, imm4) {
                Some(SimdInsDupKind::DupGpr) => {
                    add_gpr_use(&mut uses, Reg::from_zr(rn as u32));
                    defs.insert(Loc::Vreg(rd));
                    self.clear_d_saved(rd);
                    self.vreg[rd as usize] = AbsVal::Ssa;
                }
                Some(SimdInsDupKind::DupElem) => {
                    uses.push(Loc::Vreg(rn));
                    defs.insert(Loc::Vreg(rd));
                    self.clear_d_saved(rd);
                    self.vreg[rd as usize] = AbsVal::Ssa;
                }
                Some(SimdInsDupKind::InsGpr) => {
                    add_gpr_use(&mut uses, Reg::from_zr(rn as u32));
                    uses.push(Loc::Vreg(rd));
                    defs.insert(Loc::Vreg(rd));
                    self.clear_d_saved(rd);
                    self.vreg[rd as usize] = AbsVal::Ssa;
                }
                Some(SimdInsDupKind::InsElem) => {
                    uses.push(Loc::Vreg(rn));
                    uses.push(Loc::Vreg(rd));
                    defs.insert(Loc::Vreg(rd));
                    self.clear_d_saved(rd);
                    self.vreg[rd as usize] = AbsVal::Ssa;
                }
                Some(SimdInsDupKind::MoveToGpr { .. }) => {
                    uses.push(Loc::Vreg(rn));
                    let r_rd = Reg::from_zr(rd as u32);
                    add_gpr_def(&mut defs, r_rd);
                    self.write_gpr(r_rd, AbsVal::Ssa);
                }
                None => bail!("unsupported simdInsDup"),
            },
            Instr::SimdThreeSame {
                q,
                u,
                size,
                rm,
                opcode,
                rn,
                rd,
            } => {
                if !valid_simd_three_same(q, u, size, opcode) {
                    bail!("unsupported simdThreeSame");
                }
                uses.push(Loc::Vreg(rn));
                uses.push(Loc::Vreg(rm));
                if simd_three_same_is_rmw(u, size, opcode) {
                    uses.push(Loc::Vreg(rd));
                }
                defs.insert(Loc::Vreg(rd));
                self.clear_d_saved(rd);
                self.vreg[rd as usize] = AbsVal::Ssa;
            }
            Instr::SimdTwoRegMisc {
                q,
                u,
                size,
                opcode,
                rn,
                rd,
            } => {
                if !valid_simd_two_reg_misc(q, u, size, opcode) {
                    bail!("unsupported simdTwoRegMisc");
                }
                uses.push(Loc::Vreg(rn));
                if simd_two_reg_misc_is_rmw(q, size, opcode) {
                    uses.push(Loc::Vreg(rd));
                }
                defs.insert(Loc::Vreg(rd));
                self.clear_d_saved(rd);
                self.vreg[rd as usize] = AbsVal::Ssa;
            }
            Instr::SimdAcrossLanes {
                q,
                u,
                size,
                opcode,
                rn,
                rd,
            } => {
                if !valid_simd_across_lanes(q, u, size, opcode) {
                    bail!("unsupported simdAcrossLanes");
                }
                uses.push(Loc::Vreg(rn));
                defs.insert(Loc::Vreg(rd));
                self.clear_d_saved(rd);
                self.vreg[rd as usize] = AbsVal::Ssa;
            }
            Instr::SimdPermute {
                q,
                size,
                rm,
                opcode,
                rn,
                rd,
            } => {
                if !valid_simd_permute(q, size, opcode) {
                    bail!("unsupported simdPermute");
                }
                uses.push(Loc::Vreg(rn));
                uses.push(Loc::Vreg(rm));
                defs.insert(Loc::Vreg(rd));
                self.clear_d_saved(rd);
                self.vreg[rd as usize] = AbsVal::Ssa;
            }
            Instr::SimdExt {
                q,
                rm,
                imm4,
                rn,
                rd,
            } => {
                if !valid_simd_ext(q, imm4) {
                    bail!("unsupported simdExt");
                }
                uses.push(Loc::Vreg(rn));
                uses.push(Loc::Vreg(rm));
                defs.insert(Loc::Vreg(rd));
                self.clear_d_saved(rd);
                self.vreg[rd as usize] = AbsVal::Ssa;
            }
            Instr::SimdTbl {
                rm,
                len,
                is_tbx,
                rn,
                rd,
                ..
            } => {
                for k in 0..=(len as u8) {
                    uses.push(Loc::Vreg((rn + k) & 31));
                }
                uses.push(Loc::Vreg(rm));
                if is_tbx {
                    uses.push(Loc::Vreg(rd));
                }
                defs.insert(Loc::Vreg(rd));
                self.clear_d_saved(rd);
                self.vreg[rd as usize] = AbsVal::Ssa;
            }
            Instr::SimdThreeDiff {
                q,
                size,
                rm,
                opcode,
                rn,
                rd,
                ..
            } => {
                if !valid_simd_three_diff(size, opcode) {
                    bail!("unsupported simdThreeDiff");
                }
                uses.push(Loc::Vreg(rn));
                uses.push(Loc::Vreg(rm));
                if simd_three_diff_is_rmw(q, opcode) {
                    uses.push(Loc::Vreg(rd));
                }
                defs.insert(Loc::Vreg(rd));
                self.clear_d_saved(rd);
                self.vreg[rd as usize] = AbsVal::Ssa;
            }
            Instr::SimdDupScalar { imm5, rn, rd } => {
                if !valid_simd_dup_scalar(imm5) {
                    bail!("unsupported simdDupScalar");
                }
                uses.push(Loc::Vreg(rn));
                defs.insert(Loc::Vreg(rd));
                self.clear_d_saved(rd);
                self.vreg[rd as usize] = AbsVal::Ssa;
            }
            Instr::SimdAddpScalar { rn, rd } | Instr::SimdShlScalar { rn, rd, .. } => {
                uses.push(Loc::Vreg(rn));
                defs.insert(Loc::Vreg(rd));
                self.clear_d_saved(rd);
                self.vreg[rd as usize] = AbsVal::Ssa;
            }
            Instr::SimdPmull { rm, rn, rd, .. } => {
                uses.push(Loc::Vreg(rn));
                uses.push(Loc::Vreg(rm));
                defs.insert(Loc::Vreg(rd));
                self.clear_d_saved(rd);
                self.vreg[rd as usize] = AbsVal::Ssa;
            }
            Instr::St1SinglePost {
                q,
                rm,
                opcode,
                s_bit,
                size,
                rn,
                vt,
            } => {
                if simd_ld_st1_single_info(q, opcode, s_bit, size).is_none() {
                    bail!("unsupported st1SinglePost");
                }
                if rn == Reg::Sp {
                    bail!("st1SinglePost cannot write back SP");
                }
                add_gpr_use(&mut uses, rn);
                if rm != 31 {
                    add_gpr_use(&mut uses, Reg::from_zr(rm as u32));
                }
                uses.push(Loc::Vreg(vt));
                add_gpr_def(&mut defs, rn);
                self.write_gpr(rn, AbsVal::Ssa);
            }
            Instr::SimdLdSt1Single {
                is_load,
                q,
                post_idx,
                rm,
                opcode,
                s_bit,
                size,
                rn,
                vt,
            } => {
                if simd_ld_st1_single_info(q, opcode, s_bit, size).is_none() {
                    bail!("unsupported simdLdSt1Single");
                }
                if post_idx && rn == Reg::Sp {
                    bail!("simdLdSt1Single post-index cannot write back SP");
                }
                add_gpr_use(&mut uses, rn);
                if post_idx && rm != 31 {
                    add_gpr_use(&mut uses, Reg::from_zr(rm as u32));
                }
                uses.push(Loc::Vreg(vt));
                if post_idx {
                    add_gpr_def(&mut defs, rn);
                    self.write_gpr(rn, AbsVal::Ssa);
                }
                if is_load {
                    defs.insert(Loc::Vreg(vt));
                    self.clear_d_saved(vt);
                    self.vreg[vt as usize] = AbsVal::Ssa;
                }
            }
            Instr::SimdLdStSingle {
                is_load,
                q,
                post_idx,
                selem,
                rm,
                scale,
                s_bit,
                size,
                rn,
                vt,
            } => {
                if !(selem == 2 || selem == 4)
                    || simd_ld_st_single_info(q, scale, s_bit, size).is_none()
                {
                    bail!("unsupported simdLdStSingle");
                }
                if post_idx && rn == Reg::Sp {
                    bail!("simdLdStSingle post-index cannot write back SP");
                }
                add_gpr_use(&mut uses, rn);
                if post_idx && rm != 31 {
                    add_gpr_use(&mut uses, Reg::from_zr(rm as u32));
                }
                for k in 0..selem {
                    uses.push(Loc::Vreg((vt + k as u8) & 31));
                }
                if post_idx {
                    add_gpr_def(&mut defs, rn);
                    self.write_gpr(rn, AbsVal::Ssa);
                }
                if is_load {
                    for k in 0..selem {
                        let vr = (vt + k as u8) & 31;
                        defs.insert(Loc::Vreg(vr));
                        self.clear_d_saved(vr);
                        self.vreg[vr as usize] = AbsVal::Ssa;
                    }
                }
            }
            Instr::SimdLdSt1Multi {
                is_load,
                nregs,
                rn,
                post_idx,
                rm,
                vt,
                ..
            } => {
                if !(1..=4).contains(&nregs) {
                    bail!("unsupported simdLdSt1Multi nregs={}", nregs);
                }
                if post_idx && rn == Reg::Sp {
                    bail!("simdLdSt1Multi post-index cannot write back SP");
                }
                add_gpr_use(&mut uses, rn);
                if post_idx && rm != 31 {
                    add_gpr_use(&mut uses, Reg::from_zr(rm as u32));
                }
                if !is_load {
                    for k in 0..nregs {
                        uses.push(Loc::Vreg((vt + k as u8) & 31));
                    }
                }
                if post_idx {
                    add_gpr_def(&mut defs, rn);
                    self.write_gpr(rn, AbsVal::Ssa);
                }
                if is_load {
                    for k in 0..nregs {
                        let vr = (vt + k as u8) & 31;
                        defs.insert(Loc::Vreg(vr));
                        self.clear_d_saved(vr);
                        self.vreg[vr as usize] = AbsVal::Ssa;
                    }
                }
            }
            Instr::SimdLdStMulti {
                is_load,
                q,
                size,
                selem,
                rn,
                post_idx,
                rm,
                vt,
            } => {
                if (size == 3 && !q) || !(2..=4).contains(&selem) {
                    bail!("unsupported simdLdStMulti");
                }
                if post_idx && rn == Reg::Sp {
                    bail!("simdLdStMulti post-index cannot write back SP");
                }
                add_gpr_use(&mut uses, rn);
                if post_idx && rm != 31 {
                    add_gpr_use(&mut uses, Reg::from_zr(rm as u32));
                }
                if !is_load {
                    for k in 0..selem {
                        uses.push(Loc::Vreg((vt + k as u8) & 31));
                    }
                }
                if post_idx {
                    add_gpr_def(&mut defs, rn);
                    self.write_gpr(rn, AbsVal::Ssa);
                }
                if is_load {
                    for k in 0..selem {
                        let vr = (vt + k as u8) & 31;
                        defs.insert(Loc::Vreg(vr));
                        self.clear_d_saved(vr);
                        self.vreg[vr as usize] = AbsVal::Ssa;
                    }
                }
            }
            Instr::SimdLd1r {
                rn,
                post_idx,
                rm,
                vt,
                ..
            } => {
                if post_idx && rn == Reg::Sp {
                    bail!("simdLd1r post-index cannot write back SP");
                }
                add_gpr_use(&mut uses, rn);
                if post_idx && rm != 31 {
                    add_gpr_use(&mut uses, Reg::from_zr(rm as u32));
                }
                if post_idx {
                    add_gpr_def(&mut defs, rn);
                    self.write_gpr(rn, AbsVal::Ssa);
                }
                defs.insert(Loc::Vreg(vt));
                self.clear_d_saved(vt);
                self.vreg[vt as usize] = AbsVal::Ssa;
            }
            Instr::SimdLd4r {
                rn,
                post_idx,
                rm,
                vt,
                ..
            } => {
                if post_idx && rn == Reg::Sp {
                    bail!("simdLd4r post-index cannot write back SP");
                }
                add_gpr_use(&mut uses, rn);
                if post_idx && rm != 31 {
                    add_gpr_use(&mut uses, Reg::from_zr(rm as u32));
                }
                if post_idx {
                    add_gpr_def(&mut defs, rn);
                    self.write_gpr(rn, AbsVal::Ssa);
                }
                for k in 0..4u8 {
                    let vr = (vt + k) & 31;
                    defs.insert(Loc::Vreg(vr));
                    self.clear_d_saved(vr);
                    self.vreg[vr as usize] = AbsVal::Ssa;
                }
            }
            Instr::Ret(_) | Instr::B(_) => {}
            Instr::BCond(_, _) => {
                use_fl = true;
            }
            Instr::Cbz { rt, .. } | Instr::Tbz { rt, .. } => {
                add_gpr_use(&mut uses, rt);
            }
            other => bail!("unsupported instruction {:?} in --mode fn analysis", other),
        }

        Ok((uses, defs, use_fl, def_fl))
    }
}
