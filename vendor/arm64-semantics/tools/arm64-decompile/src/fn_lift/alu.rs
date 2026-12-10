// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! GPR/ALU, logical, bitfield, move-wide, and conditional-select instruction lifting.

use super::state::{FnLiftState, ty_of_width};
use super::{FrameLayout, SymVal};
use crate::cfg::IrTy;
use crate::decode::{
    AddSubOp, BitfieldOp, CondCode, CondSelectOp, DataProc1Op, DataProc2Op, DataProc3Op,
    ExtendType, LogicalOp, MoveWideOp, Reg, RegWidth, ShiftType,
};
use crate::lift::PureOp;
use anyhow::{Result, bail};

impl FnLiftState {
    fn lift_shift_imm(
        &mut self,
        w: RegWidth,
        sh: ShiftType,
        amt: u8,
        v: usize,
        allow_ror: bool,
    ) -> Result<usize> {
        if matches!(sh, ShiftType::ROR) && !allow_ror {
            bail!("ROR shift unsupported for this instruction");
        }
        if amt == 0 {
            return Ok(v);
        }
        match (w, sh) {
            (RegWidth::W64, ShiftType::LSL) => Ok(self.emit1(PureOp::Shl64Imm(amt), v)),
            (RegWidth::W64, ShiftType::LSR) => Ok(self.emit1(PureOp::Lsr64Imm(amt), v)),
            (RegWidth::W64, ShiftType::ASR) => Ok(self.emit1(PureOp::Asr64Imm(amt), v)),
            (RegWidth::W64, ShiftType::ROR) => {
                let k = self.emit0(PureOp::Const64((amt % 64) as u64));
                Ok(self.emit2(PureOp::Ror64, v, k))
            }
            (RegWidth::W32, ShiftType::LSL) => Ok(self.emit1(PureOp::Shl32Imm(amt), v)),
            (RegWidth::W32, ShiftType::LSR) => Ok(self.emit1(PureOp::Lsr32Imm(amt), v)),
            (RegWidth::W32, ShiftType::ASR) => Ok(self.emit1(PureOp::Asr32Imm(amt), v)),
            (RegWidth::W32, ShiftType::ROR) => {
                let k = self.emit0(PureOp::Const32((amt % 32) as u32));
                Ok(self.emit2(PureOp::Ror32, v, k))
            }
        }
    }

    pub(super) fn lift_move_wide(
        &mut self,
        lay: &FrameLayout,
        w: RegWidth,
        op: MoveWideOp,
        rd: Reg,
        imm16: u16,
        hw: u8,
    ) -> Result<()> {
        let shifted = (imm16 as u64) << hw;
        match (w, op) {
            (RegWidth::W64, MoveWideOp::MOVZ) => {
                let id = self.emit0(PureOp::Const64(shifted));
                self.write_gpr(rd, SymVal::Ssa(id, IrTy::I64))
            }
            (RegWidth::W32, MoveWideOp::MOVZ) => {
                let id = self.emit0(PureOp::Const32(shifted as u32));
                self.write_gpr(rd, SymVal::Ssa(id, IrTy::I32))
            }
            (RegWidth::W64, MoveWideOp::MOVN) => {
                let id = self.emit0(PureOp::Const64(!shifted));
                self.write_gpr(rd, SymVal::Ssa(id, IrTy::I64))
            }
            (RegWidth::W32, MoveWideOp::MOVN) => {
                let id = self.emit0(PureOp::Const32((!shifted) as u32));
                self.write_gpr(rd, SymVal::Ssa(id, IrTy::I32))
            }
            (RegWidth::W64, MoveWideOp::MOVK) => {
                let old_id = self.read_reg64(lay, rd)?;
                let mask = !(0xffffu64 << hw);
                let mask_id = self.emit0(PureOp::Const64(mask));
                let cleared = self.emit2(PureOp::And64, old_id, mask_id);
                let ins = self.emit0(PureOp::Const64(shifted));
                let res = self.emit2(PureOp::Or64, cleared, ins);
                self.write_gpr(rd, SymVal::Ssa(res, IrTy::I64))
            }
            (RegWidth::W32, MoveWideOp::MOVK) => {
                let old_id = self.read_reg32(rd)?;
                let mask = (!(0xffffu64 << hw)) as u32;
                let mask_id = self.emit0(PureOp::Const32(mask));
                let cleared = self.emit2(PureOp::And32, old_id, mask_id);
                let ins = self.emit0(PureOp::Const32(shifted as u32));
                let res = self.emit2(PureOp::Or32, cleared, ins);
                self.write_gpr(rd, SymVal::Ssa(res, IrTy::I32))
            }
        }
    }

    fn lift_add_sub_imm_gen(
        &mut self,
        lay: &FrameLayout,
        w: RegWidth,
        op: AddSubOp,
        rd: Reg,
        rn: Reg,
        imm12: u16,
        shift12: bool,
    ) -> Result<()> {
        let imm_val = (imm12 as u64) << (if shift12 { 12 } else { 0 });
        let vn = self.read_reg_w(lay, w, rn)?;
        let vi = match w {
            RegWidth::W64 => self.emit0(PureOp::Const64(imm_val)),
            RegWidth::W32 => self.emit0(PureOp::Const32(imm_val as u32)),
        };
        let res_op = match (w, op.is_sub()) {
            (RegWidth::W64, false) => PureOp::Add64,
            (RegWidth::W64, true) => PureOp::Sub64,
            (RegWidth::W32, false) => PureOp::Add32,
            (RegWidth::W32, true) => PureOp::Sub32,
        };
        let vres = self.emit2(res_op, vn, vi);
        if op.sets_flags() {
            let fl_op = match (w, op.is_sub()) {
                (RegWidth::W64, false) => PureOp::AddFlags64,
                (RegWidth::W64, true) => PureOp::SubFlags64,
                (RegWidth::W32, false) => PureOp::AddFlags32,
                (RegWidth::W32, true) => PureOp::SubFlags32,
            };
            let vfl = self.emit2(fl_op, vn, vi);
            self.flags = Some(vfl);
        }
        self.write_gpr(rd, SymVal::Ssa(vres, ty_of_width(w)))
    }

    pub(super) fn lift_add_sub_imm(
        &mut self,
        lay: &FrameLayout,
        w: RegWidth,
        op: AddSubOp,
        rd: Reg,
        rn: Reg,
        imm12: u16,
        shift12: bool,
    ) -> Result<()> {
        let imm_val = (imm12 as i64) * (if shift12 { 4096 } else { 1 });
        if let Some(SymVal::EntrySp(base_off)) = self.read_reg_sym(rn) {
            match (w, op, rd) {
                (RegWidth::W64, AddSubOp::SUB, Reg::Sp) => {
                    let new_off = base_off - imm_val;
                    if -(lay.frame_size as i64) <= new_off && new_off <= 0 && new_off % 16 == 0 {
                        self.sp_off = new_off;
                        return Ok(());
                    }
                    bail!("invalid symbolic SP sub -> {}", new_off);
                }
                (RegWidth::W64, AddSubOp::ADD, Reg::Sp) => {
                    let new_off = base_off + imm_val;
                    if -(lay.frame_size as i64) <= new_off && new_off <= 0 && new_off % 16 == 0 {
                        self.sp_off = new_off;
                        return Ok(());
                    }
                    bail!("invalid symbolic SP add -> {}", new_off);
                }
                (RegWidth::W64, AddSubOp::ADD, Reg::Gpr(_)) => {
                    let new_off = base_off + imm_val;
                    if -(lay.frame_size as i64) <= new_off && new_off <= 0 {
                        return self.write_gpr(rd, SymVal::EntrySp(new_off));
                    }
                    bail!("symbolic add off {} out of frame", new_off);
                }
                (RegWidth::W64, AddSubOp::SUB, Reg::Gpr(_)) => {
                    let new_off = base_off - imm_val;
                    if -(lay.frame_size as i64) <= new_off && new_off <= 0 {
                        return self.write_gpr(rd, SymVal::EntrySp(new_off));
                    }
                    bail!("symbolic sub off {} out of frame", new_off);
                }
                _ => {}
            }
        }
        self.lift_add_sub_imm_gen(lay, w, op, rd, rn, imm12, shift12)
    }

    pub(super) fn lift_add_sub_shift(
        &mut self,
        lay: &FrameLayout,
        w: RegWidth,
        op: AddSubOp,
        rd: Reg,
        rn: Reg,
        rm: Reg,
        sh: ShiftType,
        amt: u8,
    ) -> Result<()> {
        if w == RegWidth::W64 && op == AddSubOp::ADD && sh == ShiftType::LSL {
            if let Some(SymVal::CodeAnchor { anchor_off }) = self.read_reg_sym(rn) {
                let off_id = self.read_reg64(lay, rm)?;
                return self.write_gpr(
                    rd,
                    SymVal::CodeTarget {
                        anchor_off,
                        off_id,
                        shift: amt as usize,
                    },
                );
            }
            if amt == 0 {
                if let Some(SymVal::CodeAnchor { anchor_off }) = self.read_reg_sym(rm) {
                    let off_id = self.read_reg64(lay, rn)?;
                    return self.write_gpr(
                        rd,
                        SymVal::CodeTarget {
                            anchor_off,
                            off_id,
                            shift: 0,
                        },
                    );
                }
            }
        }
        let vn = self.read_reg_w(lay, w, rn)?;
        let vm0 = self.read_reg_w(lay, w, rm)?;
        let vm = self.lift_shift_imm(w, sh, amt, vm0, false)?;
        let res_op = match (w, op.is_sub()) {
            (RegWidth::W64, false) => PureOp::Add64,
            (RegWidth::W64, true) => PureOp::Sub64,
            (RegWidth::W32, false) => PureOp::Add32,
            (RegWidth::W32, true) => PureOp::Sub32,
        };
        let vres = self.emit2(res_op, vn, vm);
        if op.sets_flags() {
            let fl_op = match (w, op.is_sub()) {
                (RegWidth::W64, false) => PureOp::AddFlags64,
                (RegWidth::W64, true) => PureOp::SubFlags64,
                (RegWidth::W32, false) => PureOp::AddFlags32,
                (RegWidth::W32, true) => PureOp::SubFlags32,
            };
            let vfl = self.emit2(fl_op, vn, vm);
            self.flags = Some(vfl);
        }
        self.write_gpr(rd, SymVal::Ssa(vres, ty_of_width(w)))
    }

    pub(super) fn lift_add_sub_ext(
        &mut self,
        lay: &FrameLayout,
        w: RegWidth,
        op: AddSubOp,
        rd: Reg,
        rn: Reg,
        rm: Reg,
        ext: ExtendType,
        shift: u8,
    ) -> Result<()> {
        if shift > 4 {
            bail!("unsupported addSubExt shift {}", shift);
        }
        if w == RegWidth::W64
            && op == AddSubOp::ADD
            && matches!(
                ext,
                ExtendType::UXTW | ExtendType::SXTW | ExtendType::UXTX | ExtendType::SXTX
            )
        {
            if let Some(SymVal::CodeAnchor { anchor_off }) = self.read_reg_sym(rn) {
                let off_id = match ext {
                    ExtendType::UXTW => {
                        let rm32 = self.read_reg32(rm)?;
                        self.emit1(PureOp::Zext32to64, rm32)
                    }
                    ExtendType::SXTW => {
                        let rm32 = self.read_reg32(rm)?;
                        self.emit1(PureOp::Sext32to64, rm32)
                    }
                    ExtendType::UXTX | ExtendType::SXTX => self.read_reg64(lay, rm)?,
                    _ => unreachable!(),
                };
                return self.write_gpr(
                    rd,
                    SymVal::CodeTarget {
                        anchor_off,
                        off_id,
                        shift: shift as usize,
                    },
                );
            }
        }
        match w {
            RegWidth::W64 => {
                let rn_id = self.read_reg64(lay, rn)?;
                let ext_id = match ext {
                    ExtendType::UXTW => {
                        let rm32 = self.read_reg32(rm)?;
                        self.emit1(PureOp::Zext32to64, rm32)
                    }
                    ExtendType::SXTW => {
                        let rm32 = self.read_reg32(rm)?;
                        self.emit1(PureOp::Sext32to64, rm32)
                    }
                    ExtendType::UXTB => {
                        let rm64 = self.read_reg64(lay, rm)?;
                        self.emit1(PureOp::Zext8to64, rm64)
                    }
                    ExtendType::UXTH => {
                        let rm64 = self.read_reg64(lay, rm)?;
                        self.emit1(PureOp::Zext16to64, rm64)
                    }
                    ExtendType::SXTB => {
                        let rm64 = self.read_reg64(lay, rm)?;
                        self.emit1(PureOp::Sext8to64, rm64)
                    }
                    ExtendType::SXTH => {
                        let rm64 = self.read_reg64(lay, rm)?;
                        self.emit1(PureOp::Sext16to64, rm64)
                    }
                    ExtendType::UXTX | ExtendType::SXTX => self.read_reg64(lay, rm)?,
                };
                let off_id = if shift == 0 {
                    ext_id
                } else {
                    self.emit1(PureOp::Shl64Imm(shift), ext_id)
                };
                let res_op = if op.is_sub() {
                    PureOp::Sub64
                } else {
                    PureOp::Add64
                };
                let res_id = self.emit2(res_op, rn_id, off_id);
                if op.sets_flags() {
                    let fl_op = if op.is_sub() {
                        PureOp::SubFlags64
                    } else {
                        PureOp::AddFlags64
                    };
                    let f_id = self.emit2(fl_op, rn_id, off_id);
                    self.flags = Some(f_id);
                }
                self.write_gpr(rd, SymVal::Ssa(res_id, IrTy::I64))
            }
            RegWidth::W32 => {
                let rn_id = self.read_reg32(rn)?;
                let rm_id = self.read_reg32(rm)?;
                let ext_id = match ext {
                    ExtendType::UXTB => self.emit1(PureOp::Zext8to32, rm_id),
                    ExtendType::UXTH => self.emit1(PureOp::Zext16to32, rm_id),
                    ExtendType::SXTB => self.emit1(PureOp::Sext8to32, rm_id),
                    ExtendType::SXTH => self.emit1(PureOp::Sext16to32, rm_id),
                    _ => rm_id,
                };
                let off_id = if shift == 0 {
                    ext_id
                } else {
                    self.emit1(PureOp::Shl32Imm(shift), ext_id)
                };
                let res_op = if op.is_sub() {
                    PureOp::Sub32
                } else {
                    PureOp::Add32
                };
                let res_id = self.emit2(res_op, rn_id, off_id);
                if op.sets_flags() {
                    let fl_op = if op.is_sub() {
                        PureOp::SubFlags32
                    } else {
                        PureOp::AddFlags32
                    };
                    let f_id = self.emit2(fl_op, rn_id, off_id);
                    self.flags = Some(f_id);
                }
                self.write_gpr(rd, SymVal::Ssa(res_id, IrTy::I32))
            }
        }
    }

    pub(super) fn lift_add_sub_carry(
        &mut self,
        lay: &FrameLayout,
        w: RegWidth,
        op: AddSubOp,
        rd: Reg,
        rn: Reg,
        rm: Reg,
    ) -> Result<()> {
        let Some(f_id) = self.flags else {
            bail!("addSubCarry without live flags");
        };
        let rn_id = self.read_reg_w(lay, w, rn)?;
        let rm_id = self.read_reg_w(lay, w, rm)?;
        let res_op = match (w, op.is_sub()) {
            (RegWidth::W64, false) => PureOp::Adc64,
            (RegWidth::W32, false) => PureOp::Adc32,
            (RegWidth::W64, true) => PureOp::Sbc64,
            (RegWidth::W32, true) => PureOp::Sbc32,
        };
        let res_id = self.emit3(res_op, rn_id, rm_id, f_id);
        if op.sets_flags() {
            let fl_op = match (w, op.is_sub()) {
                (RegWidth::W64, false) => PureOp::AdcFlags64,
                (RegWidth::W32, false) => PureOp::AdcFlags32,
                (RegWidth::W64, true) => PureOp::SbcFlags64,
                (RegWidth::W32, true) => PureOp::SbcFlags32,
            };
            let new_f = self.emit3(fl_op, rn_id, rm_id, f_id);
            self.flags = Some(new_f);
        }
        self.write_gpr(rd, SymVal::Ssa(res_id, ty_of_width(w)))
    }

    pub(super) fn lift_logical_imm(
        &mut self,
        lay: &FrameLayout,
        w: RegWidth,
        op: LogicalOp,
        rd: Reg,
        rn: Reg,
        mask: u64,
    ) -> Result<()> {
        let vn = self.read_reg_w(lay, w, rn)?;
        let vi = match w {
            RegWidth::W64 => self.emit0(PureOp::Const64(mask)),
            RegWidth::W32 => self.emit0(PureOp::Const32(mask as u32)),
        };
        let res_op = match (w, op) {
            (RegWidth::W64, LogicalOp::AND | LogicalOp::ANDS) => PureOp::And64,
            (RegWidth::W64, LogicalOp::ORR) => PureOp::Or64,
            (RegWidth::W64, LogicalOp::EOR) => PureOp::Xor64,
            (RegWidth::W32, LogicalOp::AND | LogicalOp::ANDS) => PureOp::And32,
            (RegWidth::W32, LogicalOp::ORR) => PureOp::Or32,
            (RegWidth::W32, LogicalOp::EOR) => PureOp::Xor32,
            _ => bail!("unsupported logicalImm op {:?}", op),
        };
        let vres = self.emit2(res_op, vn, vi);
        if matches!(op, LogicalOp::ANDS) {
            let fl_op = match w {
                RegWidth::W64 => PureOp::AndFlags64,
                RegWidth::W32 => PureOp::AndFlags32,
            };
            let vfl = self.emit2(fl_op, vn, vi);
            self.flags = Some(vfl);
        }
        self.write_gpr(rd, SymVal::Ssa(vres, ty_of_width(w)))
    }

    fn lift_logical_shift_gen(
        &mut self,
        lay: &FrameLayout,
        w: RegWidth,
        op: LogicalOp,
        rd: Reg,
        rn: Reg,
        rm: Reg,
        sh: ShiftType,
        amt: u8,
    ) -> Result<()> {
        let vn = self.read_reg_w(lay, w, rn)?;
        let vm0 = self.read_reg_w(lay, w, rm)?;
        let vm = self.lift_shift_imm(w, sh, amt, vm0, true)?;
        let res_op = match (w, op) {
            (RegWidth::W64, LogicalOp::AND | LogicalOp::ANDS) => PureOp::And64,
            (RegWidth::W64, LogicalOp::ORR) => PureOp::Or64,
            (RegWidth::W64, LogicalOp::EOR) => PureOp::Xor64,
            (RegWidth::W64, LogicalOp::BIC | LogicalOp::BICS) => PureOp::Bic64,
            (RegWidth::W64, LogicalOp::ORN) => PureOp::Orn64,
            (RegWidth::W64, LogicalOp::EON) => PureOp::Eon64,
            (RegWidth::W32, LogicalOp::AND | LogicalOp::ANDS) => PureOp::And32,
            (RegWidth::W32, LogicalOp::ORR) => PureOp::Or32,
            (RegWidth::W32, LogicalOp::EOR) => PureOp::Xor32,
            (RegWidth::W32, LogicalOp::BIC | LogicalOp::BICS) => PureOp::Bic32,
            (RegWidth::W32, LogicalOp::ORN) => PureOp::Orn32,
            (RegWidth::W32, LogicalOp::EON) => PureOp::Eon32,
        };
        let vres = self.emit2(res_op, vn, vm);
        match op {
            LogicalOp::ANDS => {
                let fl_op = match w {
                    RegWidth::W64 => PureOp::AndFlags64,
                    RegWidth::W32 => PureOp::AndFlags32,
                };
                let vfl = self.emit2(fl_op, vn, vm);
                self.flags = Some(vfl);
            }
            LogicalOp::BICS => {
                let (not_op, fl_op) = match w {
                    RegWidth::W64 => (PureOp::Not64, PureOp::AndFlags64),
                    RegWidth::W32 => (PureOp::Not32, PureOp::AndFlags32),
                };
                let not_vm = self.emit1(not_op, vm);
                let vfl = self.emit2(fl_op, vn, not_vm);
                self.flags = Some(vfl);
            }
            _ => {}
        }
        self.write_gpr(rd, SymVal::Ssa(vres, ty_of_width(w)))
    }

    pub(super) fn lift_logical_shift(
        &mut self,
        lay: &FrameLayout,
        w: RegWidth,
        op: LogicalOp,
        rd: Reg,
        rn: Reg,
        rm: Reg,
        sh: ShiftType,
        amt: u8,
    ) -> Result<()> {
        if let Some(sv) = self.read_reg_sym(rm) {
            if (sv.is_symbolic() || matches!(sv, SymVal::CodeTarget { .. }))
                && w == RegWidth::W64
                && op == LogicalOp::ORR
                && rn == Reg::Xzr
                && sh == ShiftType::LSL
                && amt == 0
            {
                return self.write_gpr(rd, sv);
            }
        }
        self.lift_logical_shift_gen(lay, w, op, rd, rn, rm, sh, amt)
    }

    pub(super) fn lift_cond_select(
        &mut self,
        lay: &FrameLayout,
        w: RegWidth,
        op: CondSelectOp,
        rd: Reg,
        rn: Reg,
        rm: Reg,
        cond: CondCode,
    ) -> Result<()> {
        let Some(fid) = self.flags else {
            bail!("condSelect without live flags");
        };
        let vn = self.read_reg_w(lay, w, rn)?;
        let vm = self.read_reg_w(lay, w, rm)?;
        let pop = match (w, op) {
            (RegWidth::W64, CondSelectOp::CSEL) => PureOp::Csel64(cond),
            (RegWidth::W32, CondSelectOp::CSEL) => PureOp::Csel32(cond),
            (RegWidth::W64, CondSelectOp::CSINC) => PureOp::Csinc64(cond),
            (RegWidth::W32, CondSelectOp::CSINC) => PureOp::Csinc32(cond),
            (RegWidth::W64, CondSelectOp::CSINV) => PureOp::Csinv64(cond),
            (RegWidth::W32, CondSelectOp::CSINV) => PureOp::Csinv32(cond),
            (RegWidth::W64, CondSelectOp::CSNEG) => PureOp::Csneg64(cond),
            (RegWidth::W32, CondSelectOp::CSNEG) => PureOp::Csneg32(cond),
        };
        let vres = self.emit3(pop, vn, vm, fid);
        self.write_gpr(rd, SymVal::Ssa(vres, ty_of_width(w)))
    }

    pub(super) fn lift_cond_compare_reg(
        &mut self,
        lay: &FrameLayout,
        w: RegWidth,
        is_sub: bool,
        rn: Reg,
        rm: Reg,
        nzcv: u8,
        cond: CondCode,
    ) -> Result<()> {
        let Some(fid) = self.flags else {
            bail!("condCompareReg without live flags");
        };
        let vn = self.read_reg_w(lay, w, rn)?;
        let vm = self.read_reg_w(lay, w, rm)?;
        let pop = match (w, is_sub) {
            (RegWidth::W64, true) => PureOp::Ccmp64(cond, nzcv),
            (RegWidth::W32, true) => PureOp::Ccmp32(cond, nzcv),
            (RegWidth::W64, false) => PureOp::Ccmn64(cond, nzcv),
            (RegWidth::W32, false) => PureOp::Ccmn32(cond, nzcv),
        };
        let new_fid = self.emit3(pop, vn, vm, fid);
        self.flags = Some(new_fid);
        Ok(())
    }

    pub(super) fn lift_cond_compare_imm(
        &mut self,
        lay: &FrameLayout,
        w: RegWidth,
        is_sub: bool,
        rn: Reg,
        imm5: u8,
        nzcv: u8,
        cond: CondCode,
    ) -> Result<()> {
        let Some(fid) = self.flags else {
            bail!("condCompareImm without live flags");
        };
        let vn = self.read_reg_w(lay, w, rn)?;
        let vi = match w {
            RegWidth::W64 => self.emit0(PureOp::Const64(imm5 as u64)),
            RegWidth::W32 => self.emit0(PureOp::Const32(imm5 as u32)),
        };
        let pop = match (w, is_sub) {
            (RegWidth::W64, true) => PureOp::Ccmp64(cond, nzcv),
            (RegWidth::W32, true) => PureOp::Ccmp32(cond, nzcv),
            (RegWidth::W64, false) => PureOp::Ccmn64(cond, nzcv),
            (RegWidth::W32, false) => PureOp::Ccmn32(cond, nzcv),
        };
        let new_fid = self.emit3(pop, vn, vi, fid);
        self.flags = Some(new_fid);
        Ok(())
    }

    pub(super) fn lift_data_proc1(
        &mut self,
        lay: &FrameLayout,
        w: RegWidth,
        op: DataProc1Op,
        rd: Reg,
        rn: Reg,
    ) -> Result<()> {
        match (w, op) {
            (RegWidth::W64, DataProc1Op::RBIT) => {
                let vn = self.read_reg64(lay, rn)?;
                let res = self.emit1(PureOp::Rbit64, vn);
                self.write_gpr(rd, SymVal::Ssa(res, IrTy::I64))
            }
            (RegWidth::W64, DataProc1Op::CLZ) => {
                let vn = self.read_reg64(lay, rn)?;
                let res = self.emit1(PureOp::Clz64, vn);
                self.write_gpr(rd, SymVal::Ssa(res, IrTy::I64))
            }
            (RegWidth::W64, DataProc1Op::CLS) => {
                let vn = self.read_reg64(lay, rn)?;
                let res = self.emit1(PureOp::Cls64, vn);
                self.write_gpr(rd, SymVal::Ssa(res, IrTy::I64))
            }
            (RegWidth::W64, DataProc1Op::REV) => {
                let vn = self.read_reg64(lay, rn)?;
                let res = self.emit1(PureOp::Rev64, vn);
                self.write_gpr(rd, SymVal::Ssa(res, IrTy::I64))
            }
            (RegWidth::W64, DataProc1Op::REV16) => {
                let vn = self.read_reg64(lay, rn)?;
                let res = self.emit1(PureOp::Rev16_64, vn);
                self.write_gpr(rd, SymVal::Ssa(res, IrTy::I64))
            }
            (RegWidth::W64, DataProc1Op::REV32) => {
                let vn = self.read_reg64(lay, rn)?;
                let res = self.emit1(PureOp::Rev32_64, vn);
                self.write_gpr(rd, SymVal::Ssa(res, IrTy::I64))
            }
            (RegWidth::W32, DataProc1Op::RBIT) => {
                let vn = self.read_reg32(rn)?;
                let res = self.emit1(PureOp::Rbit32, vn);
                self.write_gpr(rd, SymVal::Ssa(res, IrTy::I32))
            }
            (RegWidth::W32, DataProc1Op::CLZ) => {
                let vn = self.read_reg32(rn)?;
                let res = self.emit1(PureOp::Clz32, vn);
                self.write_gpr(rd, SymVal::Ssa(res, IrTy::I32))
            }
            (RegWidth::W32, DataProc1Op::CLS) => {
                let vn = self.read_reg32(rn)?;
                let res = self.emit1(PureOp::Cls32, vn);
                self.write_gpr(rd, SymVal::Ssa(res, IrTy::I32))
            }
            (RegWidth::W32, DataProc1Op::REV) => {
                let vn = self.read_reg32(rn)?;
                let res = self.emit1(PureOp::Rev32, vn);
                self.write_gpr(rd, SymVal::Ssa(res, IrTy::I32))
            }
            (RegWidth::W32, DataProc1Op::REV16) => {
                let vn = self.read_reg32(rn)?;
                let res = self.emit1(PureOp::Rev16_32, vn);
                self.write_gpr(rd, SymVal::Ssa(res, IrTy::I32))
            }
            _ => bail!("unsupported dataProc1 ({:?}, {:?})", w, op),
        }
    }

    pub(super) fn lift_data_proc2(
        &mut self,
        lay: &FrameLayout,
        w: RegWidth,
        op: DataProc2Op,
        rd: Reg,
        rn: Reg,
        rm: Reg,
    ) -> Result<()> {
        match w {
            RegWidth::W64 => {
                let pop = match op {
                    DataProc2Op::LSLV => PureOp::Shl64,
                    DataProc2Op::LSRV => PureOp::Lsr64,
                    DataProc2Op::ASRV => PureOp::Asr64,
                    DataProc2Op::RORV => PureOp::Ror64,
                    DataProc2Op::UDIV => PureOp::Udiv64,
                    DataProc2Op::SDIV => PureOp::Sdiv64,
                };
                let rn_id = self.read_reg64(lay, rn)?;
                let rm_id = self.read_reg64(lay, rm)?;
                let res_id = self.emit2(pop, rn_id, rm_id);
                self.write_gpr(rd, SymVal::Ssa(res_id, IrTy::I64))
            }
            RegWidth::W32 => {
                let pop = match op {
                    DataProc2Op::LSLV => PureOp::Shl32,
                    DataProc2Op::LSRV => PureOp::Lsr32,
                    DataProc2Op::ASRV => PureOp::Asr32,
                    DataProc2Op::RORV => PureOp::Ror32,
                    DataProc2Op::UDIV => PureOp::Udiv32,
                    DataProc2Op::SDIV => PureOp::Sdiv32,
                };
                let rn_id = self.read_reg32(rn)?;
                let rm_id = self.read_reg32(rm)?;
                let res_id = self.emit2(pop, rn_id, rm_id);
                self.write_gpr(rd, SymVal::Ssa(res_id, IrTy::I32))
            }
        }
    }

    pub(super) fn lift_data_proc3(
        &mut self,
        lay: &FrameLayout,
        w: RegWidth,
        op: DataProc3Op,
        rd: Reg,
        rn: Reg,
        rm: Reg,
        ra: Reg,
    ) -> Result<()> {
        match (w, op, ra) {
            (RegWidth::W64, DataProc3Op::MADD, Reg::Xzr) => {
                let vn = self.read_reg64(lay, rn)?;
                let vm = self.read_reg64(lay, rm)?;
                let res = self.emit2(PureOp::Mul64, vn, vm);
                self.write_gpr(rd, SymVal::Ssa(res, IrTy::I64))
            }
            (RegWidth::W32, DataProc3Op::MADD, Reg::Xzr) => {
                let vn = self.read_reg32(rn)?;
                let vm = self.read_reg32(rm)?;
                let res = self.emit2(PureOp::Mul32, vn, vm);
                self.write_gpr(rd, SymVal::Ssa(res, IrTy::I32))
            }
            (RegWidth::W64, DataProc3Op::MADD, ra) => {
                let vn = self.read_reg64(lay, rn)?;
                let vm = self.read_reg64(lay, rm)?;
                let va = self.read_reg64(lay, ra)?;
                let res = self.emit3(PureOp::Madd64, vn, vm, va);
                self.write_gpr(rd, SymVal::Ssa(res, IrTy::I64))
            }
            (RegWidth::W32, DataProc3Op::MADD, ra) => {
                let vn = self.read_reg32(rn)?;
                let vm = self.read_reg32(rm)?;
                let va = self.read_reg32(ra)?;
                let res = self.emit3(PureOp::Madd32, vn, vm, va);
                self.write_gpr(rd, SymVal::Ssa(res, IrTy::I32))
            }
            (RegWidth::W64, DataProc3Op::MSUB, ra) => {
                let vn = self.read_reg64(lay, rn)?;
                let vm = self.read_reg64(lay, rm)?;
                let va = self.read_reg64(lay, ra)?;
                let res = self.emit3(PureOp::Msub64, vn, vm, va);
                self.write_gpr(rd, SymVal::Ssa(res, IrTy::I64))
            }
            (RegWidth::W32, DataProc3Op::MSUB, ra) => {
                let vn = self.read_reg32(rn)?;
                let vm = self.read_reg32(rm)?;
                let va = self.read_reg32(ra)?;
                let res = self.emit3(PureOp::Msub32, vn, vm, va);
                self.write_gpr(rd, SymVal::Ssa(res, IrTy::I32))
            }
            (
                RegWidth::W64,
                op @ (DataProc3Op::UMADDL
                | DataProc3Op::UMSUBL
                | DataProc3Op::SMADDL
                | DataProc3Op::SMSUBL),
                ra,
            ) => {
                let pop = match op {
                    DataProc3Op::UMADDL => PureOp::Umaddl,
                    DataProc3Op::UMSUBL => PureOp::Umsubl,
                    DataProc3Op::SMADDL => PureOp::Smaddl,
                    DataProc3Op::SMSUBL => PureOp::Smsubl,
                    _ => unreachable!(),
                };
                let vn = self.read_reg32(rn)?;
                let vm = self.read_reg32(rm)?;
                let va = self.read_reg64(lay, ra)?;
                let res = self.emit3(pop, vn, vm, va);
                self.write_gpr(rd, SymVal::Ssa(res, IrTy::I64))
            }
            (RegWidth::W64, DataProc3Op::UMULH, _) => {
                let vn = self.read_reg64(lay, rn)?;
                let vm = self.read_reg64(lay, rm)?;
                let res = self.emit2(PureOp::Umulh, vn, vm);
                self.write_gpr(rd, SymVal::Ssa(res, IrTy::I64))
            }
            (RegWidth::W64, DataProc3Op::SMULH, _) => {
                let vn = self.read_reg64(lay, rn)?;
                let vm = self.read_reg64(lay, rm)?;
                let res = self.emit2(PureOp::Smulh, vn, vm);
                self.write_gpr(rd, SymVal::Ssa(res, IrTy::I64))
            }
            _ => bail!("unsupported dataProc3 ({:?}, {:?}, {:?})", w, op, ra),
        }
    }

    pub(super) fn lift_bitfield(
        &mut self,
        lay: &FrameLayout,
        w: RegWidth,
        op: BitfieldOp,
        rd: Reg,
        rn: Reg,
        immr: u8,
        imms: u8,
    ) -> Result<()> {
        match (w, op) {
            (RegWidth::W64, BitfieldOp::UBFM) if imms == 63 && immr < 64 => {
                let vn = self.read_reg64(lay, rn)?;
                let res = self.emit1(PureOp::Lsr64Imm(immr), vn);
                self.write_gpr(rd, SymVal::Ssa(res, IrTy::I64))
            }
            (RegWidth::W64, BitfieldOp::UBFM) if immr < 64 && imms + 1 == immr => {
                let vn = self.read_reg64(lay, rn)?;
                let res = self.emit1(PureOp::Shl64Imm(64 - immr), vn);
                self.write_gpr(rd, SymVal::Ssa(res, IrTy::I64))
            }
            (RegWidth::W64, BitfieldOp::UBFM) if immr < 64 && imms < 64 => {
                let vn = self.read_reg64(lay, rn)?;
                let res = self.emit1(PureOp::Ubfm64(immr, imms), vn);
                self.write_gpr(rd, SymVal::Ssa(res, IrTy::I64))
            }
            (RegWidth::W32, BitfieldOp::UBFM) if imms == 31 && immr < 32 => {
                let vn = self.read_reg32(rn)?;
                let res = self.emit1(PureOp::Lsr32Imm(immr), vn);
                self.write_gpr(rd, SymVal::Ssa(res, IrTy::I32))
            }
            (RegWidth::W32, BitfieldOp::UBFM) if immr < 32 && imms + 1 == immr => {
                let vn = self.read_reg32(rn)?;
                let res = self.emit1(PureOp::Shl32Imm(32 - immr), vn);
                self.write_gpr(rd, SymVal::Ssa(res, IrTy::I32))
            }
            (RegWidth::W32, BitfieldOp::UBFM) if immr <= imms && imms < 31 => {
                let rn_id = self.read_reg32(rn)?;
                let sh_id = if immr == 0 {
                    rn_id
                } else {
                    self.emit1(PureOp::Lsr32Imm(immr), rn_id)
                };
                let mask: u32 = (1u32 << (imms - immr + 1)) - 1;
                let mask_id = self.emit0(PureOp::Const32(mask));
                let res_id = self.emit2(PureOp::And32, sh_id, mask_id);
                self.write_gpr(rd, SymVal::Ssa(res_id, IrTy::I32))
            }
            (RegWidth::W32, BitfieldOp::UBFM) if immr < 32 && imms < 32 => {
                let vn = self.read_reg32(rn)?;
                let res = self.emit1(PureOp::Ubfm32(immr, imms), vn);
                self.write_gpr(rd, SymVal::Ssa(res, IrTy::I32))
            }
            (RegWidth::W64, BitfieldOp::SBFM) if imms == 63 && immr < 64 => {
                let vn = self.read_reg64(lay, rn)?;
                let res = self.emit1(PureOp::Asr64Imm(immr), vn);
                self.write_gpr(rd, SymVal::Ssa(res, IrTy::I64))
            }
            (RegWidth::W64, BitfieldOp::SBFM) if immr < 64 && imms < 64 => {
                let vn = self.read_reg64(lay, rn)?;
                let res = self.emit1(PureOp::Sbfm64(immr, imms), vn);
                self.write_gpr(rd, SymVal::Ssa(res, IrTy::I64))
            }
            (RegWidth::W32, BitfieldOp::SBFM) if imms == 31 && immr < 32 => {
                let vn = self.read_reg32(rn)?;
                let res = self.emit1(PureOp::Asr32Imm(immr), vn);
                self.write_gpr(rd, SymVal::Ssa(res, IrTy::I32))
            }
            (RegWidth::W32, BitfieldOp::SBFM) if immr < 32 && imms < 32 => {
                let vn = self.read_reg32(rn)?;
                let res = self.emit1(PureOp::Sbfm32(immr, imms), vn);
                self.write_gpr(rd, SymVal::Ssa(res, IrTy::I32))
            }
            (RegWidth::W64, BitfieldOp::BFM) if immr < 64 && imms < 64 => {
                let vd = self.read_reg64(lay, rd)?;
                let vn = self.read_reg64(lay, rn)?;
                let res = self.emit2(PureOp::Bfm64(immr, imms), vd, vn);
                self.write_gpr(rd, SymVal::Ssa(res, IrTy::I64))
            }
            (RegWidth::W32, BitfieldOp::BFM) if immr < 32 && imms < 32 => {
                let vd = self.read_reg32(rd)?;
                let vn = self.read_reg32(rn)?;
                let res = self.emit2(PureOp::Bfm32(immr, imms), vd, vn);
                self.write_gpr(rd, SymVal::Ssa(res, IrTy::I32))
            }
            _ => bail!(
                "unsupported bitfield ({:?}, {:?}, immr={}, imms={})",
                w,
                op,
                immr,
                imms
            ),
        }
    }

    pub(super) fn lift_extr(
        &mut self,
        lay: &FrameLayout,
        w: RegWidth,
        rd: Reg,
        rn: Reg,
        rm: Reg,
        lsb: u8,
    ) -> Result<()> {
        match w {
            RegWidth::W64 if lsb < 64 => {
                let vn = self.read_reg64(lay, rn)?;
                let vm = self.read_reg64(lay, rm)?;
                let res = self.emit2(PureOp::Extr64(lsb), vn, vm);
                self.write_gpr(rd, SymVal::Ssa(res, IrTy::I64))
            }
            RegWidth::W32 if lsb < 32 => {
                let vn = self.read_reg32(rn)?;
                let vm = self.read_reg32(rm)?;
                let res = self.emit2(PureOp::Extr32(lsb), vn, vm);
                self.write_gpr(rd, SymVal::Ssa(res, IrTy::I32))
            }
            _ => bail!("unsupported extr ({:?}, lsb={})", w, lsb),
        }
    }
}
