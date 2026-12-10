// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Symbolic lifting state (`FnLiftState`) and SSA/register/private-slot primitives mirroring
//! `ProofLib/VDec/Lift/FnLift.lean`.

use super::frame::is_frame_base_reg;
use super::simd::is_callee_saved_vreg_idx;
use super::{FrameLayout, Loc, SymVal};
use crate::cfg::IrTy;
use crate::decode::{Reg, RegWidth};
use crate::lift::{Op, PureOp};
use anyhow::{Result, bail};

pub(super) fn to_db(next_id: usize, id: usize) -> usize {
    next_id - 1 - id
}

pub(super) fn ty_of_width(w: RegWidth) -> IrTy {
    match w {
        RegWidth::W32 => IrTy::I32,
        RegWidth::W64 => IrTy::I64,
    }
}

pub(super) struct FnLiftState {
    pub(super) sp_off: i64,
    pub(super) gpr: [Option<SymVal>; 31],
    pub(super) vreg: [Option<usize>; 32],
    pub(super) d_saved: u8,
    pub(super) slots: Vec<Option<SymVal>>,
    pub(super) stack_args: Vec<Option<usize>>,
    pub(super) flags: Option<usize>,
    pub(super) next_id: usize,
    pub(super) ops: Vec<Op>,
}

impl FnLiftState {
    pub(super) fn push_op(&mut self, op: Op) -> usize {
        let id = self.next_id;
        self.next_id += 1;
        self.ops.push(op);
        id
    }

    pub(super) fn push_pair_op(&mut self, op: Op) -> (usize, usize) {
        let id1 = self.next_id;
        self.next_id += 2;
        self.ops.push(op);
        (id1, id1 + 1)
    }

    pub(super) fn push_multi_op(&mut self, op: Op, count: usize) -> usize {
        let base = self.next_id;
        self.next_id += count;
        self.ops.push(op);
        base
    }

    pub(super) fn push_effect(&mut self, op: Op) {
        self.ops.push(op);
    }

    pub(super) fn push_call(
        &mut self,
        sym: usize,
        arg_dbs: Vec<usize>,
        ret_count: usize,
        vret_count: usize,
    ) -> usize {
        let base = self.next_id;
        self.next_id += ret_count + vret_count;
        self.ops.push(Op::Call {
            sym,
            args: arg_dbs,
            ret_count,
            vret_count,
        });
        base
    }

    pub(super) fn push_call_indirect(
        &mut self,
        target_db: usize,
        arg_dbs: Vec<usize>,
        ret_count: usize,
        is_sret: bool,
        varg_count: usize,
        vret_count: usize,
    ) -> usize {
        let base = self.next_id;
        self.next_id += ret_count + vret_count;
        self.ops.push(Op::CallIndirect {
            target: target_db,
            args: arg_dbs,
            ret_count,
            is_sret,
            varg_count,
            vret_count,
        });
        base
    }

    pub(super) fn read_vreg_or_undef(&mut self, vr: u8) -> Result<usize> {
        if vr >= 32 {
            bail!("read_vreg_or_undef rejected invalid v{}", vr);
        }
        if let Some(id) = self.vreg[vr as usize] {
            Ok(id)
        } else {
            let lo = self.push_op(Op::Undef64);
            let hi = self.push_op(Op::Undef64);
            let v0 = self.emit1(PureOp::FmovDFrom64, lo);
            Ok(self.emit2(PureOp::FmovHiDFrom64, v0, hi))
        }
    }

    pub(super) fn get_loc(&self, loc: Loc) -> Option<SymVal> {
        match loc {
            Loc::Gpr(idx) if idx < 31 => self.gpr[idx as usize].clone(),
            Loc::Vreg(idx) if idx < 32 => {
                self.vreg[idx as usize].map(|id| SymVal::Ssa(id, IrTy::V128))
            }
            Loc::Slot(id) => self.slots.get(id).and_then(|s| s.clone()),
            Loc::StackArg(idx) => self
                .stack_args
                .get(idx)
                .and_then(|s| *s)
                .map(|id| SymVal::Ssa(id, IrTy::I64)),
            _ => None,
        }
    }

    pub(super) fn set_loc(&mut self, loc: Loc, v: Option<SymVal>) -> Result<()> {
        match loc {
            Loc::Gpr(idx) if idx < 31 => {
                self.gpr[idx as usize] = v;
                Ok(())
            }
            Loc::Vreg(idx) if idx < 32 => match v {
                None => {
                    self.vreg[idx as usize] = None;
                    Ok(())
                }
                Some(SymVal::Ssa(id, IrTy::V128)) => {
                    self.vreg[idx as usize] = Some(id);
                    Ok(())
                }
                other => bail!("invalid SymVal {:?} for Loc::Vreg({})", other, idx),
            },
            Loc::Slot(id) if id < self.slots.len() => {
                self.slots[id] = v;
                Ok(())
            }
            Loc::StackArg(idx) if idx < self.stack_args.len() => match v {
                None => {
                    self.stack_args[idx] = None;
                    Ok(())
                }
                Some(SymVal::Ssa(id, IrTy::I64)) => {
                    self.stack_args[idx] = Some(id);
                    Ok(())
                }
                other => bail!("invalid SymVal {:?} for Loc::StackArg({})", other, idx),
            },
            _ => bail!("invalid Loc {:?}", loc),
        }
    }

    pub(super) fn is_d_saved(&self, vt: u8) -> bool {
        is_callee_saved_vreg_idx(vt) && ((self.d_saved >> (vt - 8)) & 1) != 0
    }

    pub(super) fn clear_d_saved(&mut self, vt: u8) {
        if is_callee_saved_vreg_idx(vt) {
            self.d_saved &= !(1u8 << (vt - 8));
        }
    }

    pub(super) fn set_d_saved(&mut self, vt: u8) {
        if is_callee_saved_vreg_idx(vt) {
            self.d_saved |= 1u8 << (vt - 8);
        }
    }

    pub(super) fn write_vreg(&mut self, vd: u8, id: usize) -> Result<()> {
        if vd >= 32 {
            bail!("write_vreg rejected invalid v{}", vd);
        }
        self.clear_d_saved(vd);
        self.vreg[vd as usize] = Some(id);
        Ok(())
    }

    pub(super) fn read_vreg(&self, vn: u8) -> Result<usize> {
        if vn >= 32 {
            bail!("invalid vreg v{}", vn);
        }
        self.vreg[vn as usize].ok_or_else(|| anyhow::anyhow!("vreg v{} is not defined", vn))
    }

    pub(super) fn write_gpr(&mut self, rd: Reg, v: SymVal) -> Result<()> {
        match rd {
            Reg::Xzr => Ok(()),
            Reg::Sp => bail!("write_gpr cannot write SP"),
            Reg::Gpr(idx) if idx < 31 => {
                self.gpr[idx as usize] = Some(v);
                Ok(())
            }
            _ => bail!("invalid GPR {:?}", rd),
        }
    }

    pub(super) fn emit0(&mut self, op: PureOp) -> usize {
        self.push_op(Op::Pure(op, vec![]))
    }

    pub(super) fn emit1(&mut self, op: PureOp, a: usize) -> usize {
        let da = to_db(self.next_id, a);
        self.push_op(Op::Pure(op, vec![da]))
    }

    pub(super) fn emit2(&mut self, op: PureOp, a: usize, b: usize) -> usize {
        let da = to_db(self.next_id, a);
        let db = to_db(self.next_id, b);
        self.push_op(Op::Pure(op, vec![da, db]))
    }

    pub(super) fn emit3(&mut self, op: PureOp, a: usize, b: usize, c: usize) -> usize {
        let da = to_db(self.next_id, a);
        let db = to_db(self.next_id, b);
        let dc = to_db(self.next_id, c);
        self.push_op(Op::Pure(op, vec![da, db, dc]))
    }

    pub(super) fn emit_many(&mut self, op: PureOp, args: &[usize]) -> usize {
        let dbs = args.iter().map(|&id| to_db(self.next_id, id)).collect();
        self.push_op(Op::Pure(op, dbs))
    }

    pub(super) fn materialize_entry_sp(&mut self, lay: &FrameLayout, off: i64) -> Result<usize> {
        let rel = lay.frame_size as i64 + off;
        if rel < 0 {
            bail!("entrySp({}) below frame bottom", off);
        }
        let Some((a_id, delta)) = lay.find_alloca_ptr(rel as usize) else {
            bail!("entrySp({}) (rel {}) does not point into any alloca", off, rel);
        };
        Ok(self.emit0(PureOp::AllocaAddr(a_id, delta)))
    }

    pub(super) fn materialize64(&mut self, lay: &FrameLayout, sv: SymVal) -> Result<usize> {
        match sv {
            SymVal::Ssa(id, IrTy::I64) => Ok(id),
            SymVal::Ssa(id, IrTy::I32) => Ok(self.emit1(PureOp::Zext32to64, id)),
            SymVal::Ssa(_, IrTy::V128) => bail!("cannot materialize64 v128"),
            SymVal::EntrySp(off) => self.materialize_entry_sp(lay, off),
            SymVal::SavedCallee(_)
            | SymVal::SavedD(_)
            | SymVal::SymPage { .. }
            | SymVal::GotPage { .. }
            | SymVal::CodeAnchor { .. }
            | SymVal::CodeTarget { .. } => Ok(self.push_op(Op::Undef64)),
        }
    }

    pub(super) fn materialize32(&mut self, sv: SymVal) -> Result<usize> {
        match sv {
            SymVal::Ssa(id, IrTy::I32) => Ok(id),
            SymVal::Ssa(id, IrTy::I64) => Ok(self.emit1(PureOp::Trunc64to32, id)),
            SymVal::SavedCallee(_)
            | SymVal::SavedD(_)
            | SymVal::SymPage { .. }
            | SymVal::GotPage { .. }
            | SymVal::CodeAnchor { .. }
            | SymVal::CodeTarget { .. } => {
                let id64 = self.push_op(Op::Undef64);
                Ok(self.emit1(PureOp::Trunc64to32, id64))
            }
            other => bail!("cannot materialize32 {:?}", other),
        }
    }

    pub(super) fn read_reg64(&mut self, lay: &FrameLayout, r: Reg) -> Result<usize> {
        match r {
            Reg::Xzr => Ok(self.emit0(PureOp::Const64(0))),
            Reg::Sp => self.materialize_entry_sp(lay, self.sp_off),
            Reg::Gpr(idx) if idx < 31 => {
                let Some(sv) = self.gpr[idx as usize].clone() else {
                    bail!("register x{} is not defined", idx);
                };
                self.materialize64(lay, sv)
            }
            _ => bail!("invalid GPR {:?}", r),
        }
    }

    pub(super) fn read_reg64_or_undef(&mut self, lay: &FrameLayout, r: Reg) -> Result<usize> {
        match r {
            Reg::Xzr => Ok(self.emit0(PureOp::Const64(0))),
            Reg::Sp => self.materialize_entry_sp(lay, self.sp_off),
            Reg::Gpr(idx) if idx < 31 => match self.gpr[idx as usize].clone() {
                Some(sv) => self.materialize64(lay, sv),
                None => Ok(self.push_op(Op::Undef64)),
            },
            _ => bail!("invalid GPR {:?}", r),
        }
    }

    pub(super) fn read_reg32(&mut self, r: Reg) -> Result<usize> {
        match r {
            Reg::Xzr => Ok(self.emit0(PureOp::Const32(0))),
            Reg::Sp => bail!("cannot read SP as 32-bit"),
            Reg::Gpr(idx) if idx < 31 => {
                let Some(sv) = self.gpr[idx as usize].clone() else {
                    bail!("register w{} is not defined", idx);
                };
                self.materialize32(sv)
            }
            _ => bail!("invalid GPR {:?}", r),
        }
    }

    pub(super) fn read_reg32_or_undef(&mut self, r: Reg) -> Result<usize> {
        match r {
            Reg::Xzr => Ok(self.emit0(PureOp::Const32(0))),
            Reg::Sp => bail!("cannot read SP as 32-bit"),
            Reg::Gpr(idx) if idx < 31 => match self.gpr[idx as usize].clone() {
                Some(sv) => self.materialize32(sv),
                None => {
                    let id64 = self.push_op(Op::Undef64);
                    Ok(self.emit1(PureOp::Trunc64to32, id64))
                }
            },
            _ => bail!("invalid GPR {:?}", r),
        }
    }

    pub(super) fn read_reg_w(&mut self, lay: &FrameLayout, w: RegWidth, r: Reg) -> Result<usize> {
        match w {
            RegWidth::W64 => self.read_reg64(lay, r),
            RegWidth::W32 => self.read_reg32(r),
        }
    }

    pub(super) fn read_reg_sym(&self, r: Reg) -> Option<SymVal> {
        match r {
            Reg::Sp => Some(SymVal::EntrySp(self.sp_off)),
            Reg::Xzr => None,
            Reg::Gpr(idx) if idx < 31 => self.gpr[idx as usize].clone(),
            _ => None,
        }
    }

    pub(super) fn clobber_for_call(&mut self, preserve_d_mask: u8) {
        for idx in 0..=18 {
            self.gpr[idx] = None;
        }
        self.gpr[30] = None;
        let vreg_pre = self.vreg;
        self.vreg = [None; 32];
        self.flags = None;
        if preserve_d_mask != 0 {
            for bit_idx in 0..8u8 {
                if ((preserve_d_mask >> bit_idx) & 1) != 0 {
                    let reg_idx = (8 + bit_idx) as usize;
                    if let Some(old_id) = vreg_pre[reg_idx] {
                        let lo_id = self.emit1(PureOp::Fmov64FromD, old_id);
                        let hi_id = self.push_op(Op::Undef64);
                        let v0_id = self.emit1(PureOp::FmovDFrom64, lo_id);
                        let v_new_id = self.emit2(PureOp::FmovHiDFrom64, v0_id, hi_id);
                        self.vreg[reg_idx] = Some(v_new_id);
                    }
                }
            }
        }
    }

    pub(super) fn resolve_direct_slot(
        &self,
        lay: &FrameLayout,
        rn: Reg,
        imm: u64,
        width: usize,
    ) -> Option<usize> {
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

    pub(super) fn resolve_direct_slot_pair(
        &self,
        lay: &FrameLayout,
        rn: Reg,
        imm: u64,
    ) -> Option<(usize, usize)> {
        if !is_frame_base_reg(rn) {
            return None;
        }
        if let Some(SymVal::EntrySp(base_off)) = self.read_reg_sym(rn) {
            let eff_off = base_off + (imm as i64);
            let rel = lay.frame_size as i64 + eff_off;
            if self.sp_off <= eff_off && rel >= 0 {
                let r = rel as usize;
                if let (Some(s1), Some(s2)) =
                    (lay.find_slot_exact(r, 8), lay.find_slot_exact(r + 8, 8))
                {
                    return Some((s1, s2));
                }
            }
        }
        None
    }

    /// Resolve a direct `[sp|x29, #imm]` read at `eff_off >= 0` into `(slot_idx, byte_off)`
    /// inside the read-only incoming caller stack argument area `[0 .. lay.stack_args_bytes)`.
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

    /// Resolve a direct `[sp|x29, #imm]` 16-byte pair read at `eff_off >= 0` (`eff_off % 8 == 0`)
    /// into adjacent incoming caller stack argument slots `(slot_idx, slot_idx + 1)`.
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
}
