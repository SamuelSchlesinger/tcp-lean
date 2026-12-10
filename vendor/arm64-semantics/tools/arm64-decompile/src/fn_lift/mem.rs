// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Addressing modes and private-slot vs general memory (`ldr`/`str`/`ldp`/`stp`) lifting.

use super::state::{FnLiftState, to_db, ty_of_width};
use super::{FrameLayout, Loc, SymVal};
use crate::cfg::IrTy;
use crate::decode::{AddrMode, AtomicOp, ExtendType, MemWidth, Reg, RegWidth};
use crate::lift::{Op, PureOp};
use anyhow::{Result, bail};

impl FnLiftState {
    pub(super) fn lift_addr_mode(
        &mut self,
        lay: &FrameLayout,
        addr: AddrMode,
    ) -> Result<(usize, Option<(Reg, usize)>)> {
        match addr {
            AddrMode::Offset(rn, imm) | AddrMode::UnscaledOffset(rn, imm) => {
                if let Some(SymVal::EntrySp(base_off)) = self.read_reg_sym(rn) {
                    let eff_off = base_off.wrapping_add(imm as i64);
                    if !(imm != 0 && lay.same_alloca_entry_sp(base_off, eff_off)) {
                        if let Ok(addr_id) = self.materialize_entry_sp(lay, eff_off) {
                            return Ok((addr_id, None));
                        }
                    }
                }
                let base = self.read_reg64(lay, rn)?;
                if imm == 0 {
                    Ok((base, None))
                } else {
                    let imm_id = self.emit0(PureOp::Const64(imm));
                    let addr_id = self.emit2(PureOp::Add64, base, imm_id);
                    Ok((addr_id, None))
                }
            }
            AddrMode::PreIndex(rn, imm) => {
                if rn == Reg::Sp {
                    bail!("PreIndex SP only allowed on private slot stp");
                }
                let base = self.read_reg64(lay, rn)?;
                let imm_id = self.emit0(PureOp::Const64(imm));
                let addr_id = self.emit2(PureOp::Add64, base, imm_id);
                Ok((addr_id, Some((rn, addr_id))))
            }
            AddrMode::PostIndex(rn, imm) => {
                if rn == Reg::Sp {
                    bail!("PostIndex SP only allowed on private slot ldp");
                }
                let base = self.read_reg64(lay, rn)?;
                let imm_id = self.emit0(PureOp::Const64(imm));
                let wb_id = self.emit2(PureOp::Add64, base, imm_id);
                Ok((base, Some((rn, wb_id))))
            }
            AddrMode::RegOffset(rn, rm, ext, shift_amt) => match ext {
                ExtendType::UXTX | ExtendType::SXTX if shift_amt <= 4 => {
                    let base = self.read_reg64(lay, rn)?;
                    let rm64 = self.read_reg64(lay, rm)?;
                    let off_id = if shift_amt == 0 {
                        rm64
                    } else {
                        self.emit1(PureOp::Shl64Imm(shift_amt), rm64)
                    };
                    let addr_id = self.emit2(PureOp::Add64, base, off_id);
                    Ok((addr_id, None))
                }
                ExtendType::UXTW if shift_amt <= 4 => {
                    let base_id = self.read_reg64(lay, rn)?;
                    let idx32_id = self.read_reg32(rm)?;
                    let idx64_id = self.emit1(PureOp::Zext32to64, idx32_id);
                    let off_id = if shift_amt == 0 {
                        idx64_id
                    } else {
                        self.emit1(PureOp::Shl64Imm(shift_amt), idx64_id)
                    };
                    let addr_id = self.emit2(PureOp::Add64, base_id, off_id);
                    Ok((addr_id, None))
                }
                ExtendType::SXTW if shift_amt <= 4 => {
                    let base_id = self.read_reg64(lay, rn)?;
                    let idx32_id = self.read_reg32(rm)?;
                    let idx64_id = self.emit1(PureOp::Sext32to64, idx32_id);
                    let off_id = if shift_amt == 0 {
                        idx64_id
                    } else {
                        self.emit1(PureOp::Shl64Imm(shift_amt), idx64_id)
                    };
                    let addr_id = self.emit2(PureOp::Add64, base_id, off_id);
                    Ok((addr_id, None))
                }
                _ => bail!("unsupported RegOffset ({:?}, {})", ext, shift_amt),
            },
        }
    }

    fn lift_ldr_gen(
        &mut self,
        lay: &FrameLayout,
        rw: RegWidth,
        mw: MemWidth,
        signed: bool,
        rt: Reg,
        addr: AddrMode,
    ) -> Result<()> {
        let (addr_id, wb) = self.lift_addr_mode(lay, addr)?;
        let out64 = matches!(rw, RegWidth::W64);
        let d_addr = to_db(self.next_id, addr_id);
        let val_id = self.push_op(Op::Load {
            width: mw,
            signed,
            out64,
            addr: d_addr,
        });
        if let Some((rn, wb_id)) = wb {
            if rt == rn {
                bail!("load writeback overlap");
            }
            self.write_gpr(rn, SymVal::Ssa(wb_id, IrTy::I64))?;
        }
        self.write_gpr(rt, SymVal::Ssa(val_id, ty_of_width(rw)))
    }

    fn lift_str_gen(
        &mut self,
        lay: &FrameLayout,
        mw: MemWidth,
        rt: Reg,
        addr: AddrMode,
    ) -> Result<()> {
        let (addr_id, wb) = self.lift_addr_mode(lay, addr)?;
        let val_id = match mw {
            MemWidth::X64 => self.read_reg64_or_undef(lay, rt)?,
            _ => self.read_reg32_or_undef(rt)?,
        };
        let d_addr = to_db(self.next_id, addr_id);
        let d_val = to_db(self.next_id, val_id);
        self.push_effect(Op::Store {
            width: mw,
            addr: d_addr,
            val: d_val,
        });
        if let Some((rn, wb_id)) = wb {
            if rt == rn {
                bail!("store writeback overlap");
            }
            self.write_gpr(rn, SymVal::Ssa(wb_id, IrTy::I64))?;
        }
        Ok(())
    }

    pub(super) fn lift_ldp_gen(
        &mut self,
        lay: &FrameLayout,
        rt1: Reg,
        rt2: Reg,
        addr: AddrMode,
    ) -> Result<()> {
        if rt1 == rt2 {
            bail!("ldp duplicate targets");
        }
        let (addr_id, wb) = self.lift_addr_mode(lay, addr)?;
        if let Some((wb_reg, _)) = wb {
            if rt1 == wb_reg || rt2 == wb_reg {
                bail!("ldp writeback overlap");
            }
        }
        let d_addr = to_db(self.next_id, addr_id);
        let (id1, id2) = self.push_pair_op(Op::LoadPair64 { addr: d_addr });
        if let Some((wb_reg, wb_id)) = wb {
            self.write_gpr(wb_reg, SymVal::Ssa(wb_id, IrTy::I64))?;
        }
        self.write_gpr(rt1, SymVal::Ssa(id1, IrTy::I64))?;
        self.write_gpr(rt2, SymVal::Ssa(id2, IrTy::I64))
    }

    pub(super) fn lift_stp_gen(
        &mut self,
        lay: &FrameLayout,
        rt1: Reg,
        rt2: Reg,
        addr: AddrMode,
    ) -> Result<()> {
        let (addr_id, wb) = self.lift_addr_mode(lay, addr)?;
        if let Some((wb_reg, _)) = wb {
            if rt1 == wb_reg || rt2 == wb_reg {
                bail!("stp writeback overlap");
            }
        }
        let v1_id = self.read_reg64_or_undef(lay, rt1)?;
        let v2_id = self.read_reg64_or_undef(lay, rt2)?;
        let d_addr = to_db(self.next_id, addr_id);
        let d_v1 = to_db(self.next_id, v1_id);
        let d_v2 = to_db(self.next_id, v2_id);
        self.push_effect(Op::StorePair64 {
            addr: d_addr,
            val1: d_v1,
            val2: d_v2,
        });
        if let Some((wb_reg, wb_id)) = wb {
            self.write_gpr(wb_reg, SymVal::Ssa(wb_id, IrTy::I64))?;
        }
        Ok(())
    }

    fn read_reg_sym_for_slot64(&mut self, rt: Reg) -> Result<SymVal> {
        if rt == Reg::Xzr {
            let z_id = self.emit0(PureOp::Const64(0));
            return Ok(SymVal::Ssa(z_id, IrTy::I64));
        }
        match self.read_reg_sym(rt) {
            Some(SymVal::Ssa(id, IrTy::I32)) => {
                let id64 = self.emit1(PureOp::Zext32to64, id);
                Ok(SymVal::Ssa(id64, IrTy::I64))
            }
            Some(other) => Ok(other),
            None => match rt {
                Reg::Gpr(idx) if idx < 31 => {
                    let u_id = self.push_op(Op::Undef64);
                    Ok(SymVal::Ssa(u_id, IrTy::I64))
                }
                _ => bail!("cannot save undefined reg {:?} to 64-bit private slot", rt),
            },
        }
    }

    fn lift_read_stack_arg_scalar(
        &mut self,
        rw: RegWidth,
        mw: MemWidth,
        signed: bool,
        rt: Reg,
        id: usize,
        byte_off: usize,
    ) -> Result<()> {
        let shifted = if byte_off == 0 {
            id
        } else {
            self.emit1(PureOp::Lsr64Imm((byte_off * 8) as u8), id)
        };
        match (rw, mw, signed) {
            (RegWidth::W64, MemWidth::X64, _) => self.write_gpr(rt, SymVal::Ssa(shifted, IrTy::I64)),
            (RegWidth::W32, MemWidth::X64, _) | (RegWidth::W32, MemWidth::W32, _) => {
                let v32 = self.emit1(PureOp::Trunc64to32, shifted);
                self.write_gpr(rt, SymVal::Ssa(v32, IrTy::I32))
            }
            (RegWidth::W64, MemWidth::W32, false) => {
                let v32 = self.emit1(PureOp::Trunc64to32, shifted);
                let v64 = self.emit1(PureOp::Zext32to64, v32);
                self.write_gpr(rt, SymVal::Ssa(v64, IrTy::I64))
            }
            (RegWidth::W64, MemWidth::W32, true) => {
                let v32 = self.emit1(PureOp::Trunc64to32, shifted);
                let v64 = self.emit1(PureOp::Sext32to64, v32);
                self.write_gpr(rt, SymVal::Ssa(v64, IrTy::I64))
            }
            (RegWidth::W32, MemWidth::H16, false) => {
                let v32 = self.emit1(PureOp::Trunc64to32, shifted);
                let res = self.emit1(PureOp::Zext16to32, v32);
                self.write_gpr(rt, SymVal::Ssa(res, IrTy::I32))
            }
            (RegWidth::W32, MemWidth::H16, true) => {
                let v32 = self.emit1(PureOp::Trunc64to32, shifted);
                let res = self.emit1(PureOp::Sext16to32, v32);
                self.write_gpr(rt, SymVal::Ssa(res, IrTy::I32))
            }
            (RegWidth::W64, MemWidth::H16, false) => {
                let res = self.emit1(PureOp::Zext16to64, shifted);
                self.write_gpr(rt, SymVal::Ssa(res, IrTy::I64))
            }
            (RegWidth::W64, MemWidth::H16, true) => {
                let res = self.emit1(PureOp::Sext16to64, shifted);
                self.write_gpr(rt, SymVal::Ssa(res, IrTy::I64))
            }
            (RegWidth::W32, MemWidth::B8, false) => {
                let v32 = self.emit1(PureOp::Trunc64to32, shifted);
                let res = self.emit1(PureOp::Zext8to32, v32);
                self.write_gpr(rt, SymVal::Ssa(res, IrTy::I32))
            }
            (RegWidth::W32, MemWidth::B8, true) => {
                let v32 = self.emit1(PureOp::Trunc64to32, shifted);
                let res = self.emit1(PureOp::Sext8to32, v32);
                self.write_gpr(rt, SymVal::Ssa(res, IrTy::I32))
            }
            (RegWidth::W64, MemWidth::B8, false) => {
                let res = self.emit1(PureOp::Zext8to64, shifted);
                self.write_gpr(rt, SymVal::Ssa(res, IrTy::I64))
            }
            (RegWidth::W64, MemWidth::B8, true) => {
                let res = self.emit1(PureOp::Sext8to64, shifted);
                self.write_gpr(rt, SymVal::Ssa(res, IrTy::I64))
            }
        }
    }

    pub(super) fn lift_ldr(
        &mut self,
        lay: &FrameLayout,
        rw: RegWidth,
        mw: MemWidth,
        signed: bool,
        rt: Reg,
        addr: AddrMode,
    ) -> Result<()> {
        if let (
            RegWidth::W64,
            MemWidth::X64,
            false,
            AddrMode::PostIndex(Reg::Sp, imm),
        ) = (rw, mw, signed, addr)
        {
            let Some(slot_id) = self.resolve_direct_slot(lay, Reg::Sp, 0, 8) else {
                bail!("ldr PostIndex SP failed to resolve private slot");
            };
            let Some(sv) = self.slots[slot_id].clone() else {
                bail!("ldr PostIndex SP uninitialized slot {}", slot_id);
            };
            if matches!(sv, SymVal::Ssa(_, IrTy::I32) | SymVal::SavedD(_)) {
                bail!("64-bit ldr PostIndex SP from incompatible private slot {}", slot_id);
            }
            let new_off = self.sp_off + (imm as i64);
            if !(-(lay.frame_size as i64) <= new_off && new_off <= 0 && new_off % 16 == 0) {
                bail!("ldr PostIndex SP invalid newOff {}", new_off);
            }
            self.sp_off = new_off;
            return self.write_gpr(rt, sv);
        }
        if let (
            RegWidth::W64,
            MemWidth::X64,
            false,
            AddrMode::Offset(rn, imm) | AddrMode::UnscaledOffset(rn, imm),
        ) = (rw, mw, signed, addr)
        {
            if let Some(slot_id) = self.resolve_direct_slot(lay, rn, imm, 8) {
                let Some(sv) = self.slots[slot_id].clone() else {
                    bail!("uninitialized private slot {}", slot_id);
                };
                if matches!(sv, SymVal::Ssa(_, IrTy::I32) | SymVal::SavedD(_)) {
                    bail!("64-bit load from incompatible private slot {}", slot_id);
                }
                return self.write_gpr(rt, sv);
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
                match self.slots[slot_id] {
                    Some(SymVal::Ssa(id, IrTy::I32)) => {
                        return self.write_gpr(rt, SymVal::Ssa(id, IrTy::I32));
                    }
                    ref other => {
                        bail!("32-bit load from private slot {} expected i32, got {:?}", slot_id, other);
                    }
                }
            }
        }
        if let AddrMode::Offset(rn, imm) | AddrMode::UnscaledOffset(rn, imm) = addr {
            if let Some((slot_idx, byte_off)) =
                self.resolve_direct_stack_arg(lay, rn, imm, mw.bytes())
            {
                let Some(id) = self.stack_args.get(slot_idx).copied().flatten() else {
                    bail!("uninitialized incoming stackArg slot {}", slot_idx);
                };
                return self.lift_read_stack_arg_scalar(rw, mw, signed, rt, id, byte_off);
            }
        }
        self.lift_ldr_gen(lay, rw, mw, signed, rt, addr)
    }

    pub(super) fn lift_str(
        &mut self,
        lay: &FrameLayout,
        mw: MemWidth,
        rt: Reg,
        addr: AddrMode,
    ) -> Result<()> {
        if let (MemWidth::X64, AddrMode::PreIndex(Reg::Sp, imm)) = (mw, addr) {
            let new_off = self.sp_off + (imm as i64);
            if !(-(lay.frame_size as i64) <= new_off && new_off <= 0 && new_off % 16 == 0) {
                bail!("str PreIndex SP invalid newOff {}", new_off);
            }
            let rel = (lay.frame_size as i64) + new_off;
            let slot_opt = if rel >= 0 {
                lay.find_slot_exact(rel as usize, 8)
            } else {
                None
            };
            if let Some(slot_id) = slot_opt {
                let sv = self.read_reg_sym_for_slot64(rt)?;
                self.sp_off = new_off;
                return self.set_loc(Loc::Slot(slot_id), Some(sv));
            }
            let addr_id = self.materialize_entry_sp(lay, new_off)?;
            let val_id = self.read_reg64(lay, rt)?;
            let d_addr = to_db(self.next_id, addr_id);
            let d_val = to_db(self.next_id, val_id);
            self.push_effect(Op::Store {
                width: MemWidth::X64,
                addr: d_addr,
                val: d_val,
            });
            self.sp_off = new_off;
            return Ok(());
        }
        if let (MemWidth::X64, AddrMode::PostIndex(Reg::Sp, imm)) = (mw, addr) {
            let new_off = self.sp_off + (imm as i64);
            if !(-(lay.frame_size as i64) <= new_off && new_off <= 0 && new_off % 16 == 0) {
                bail!("str PostIndex SP invalid newOff {}", new_off);
            }
            if let Some(slot_id) = self.resolve_direct_slot(lay, Reg::Sp, 0, 8) {
                let sv = self.read_reg_sym_for_slot64(rt)?;
                self.sp_off = new_off;
                return self.set_loc(Loc::Slot(slot_id), Some(sv));
            }
            let addr_id = self.materialize_entry_sp(lay, self.sp_off)?;
            let val_id = self.read_reg64(lay, rt)?;
            let d_addr = to_db(self.next_id, addr_id);
            let d_val = to_db(self.next_id, val_id);
            self.push_effect(Op::Store {
                width: MemWidth::X64,
                addr: d_addr,
                val: d_val,
            });
            self.sp_off = new_off;
            return Ok(());
        }
        if let (MemWidth::X64, AddrMode::Offset(rn, imm) | AddrMode::UnscaledOffset(rn, imm)) =
            (mw, addr)
        {
            if let Some(slot_id) = self.resolve_direct_slot(lay, rn, imm, 8) {
                let sv = self.read_reg_sym_for_slot64(rt)?;
                return self.set_loc(Loc::Slot(slot_id), Some(sv));
            }
        }
        if let (MemWidth::W32, AddrMode::Offset(rn, imm) | AddrMode::UnscaledOffset(rn, imm)) =
            (mw, addr)
        {
            if let Some(slot_id) = self.resolve_direct_slot(lay, rn, imm, 8) {
                let id = self.read_reg32(rt)?;
                return self.set_loc(Loc::Slot(slot_id), Some(SymVal::Ssa(id, IrTy::I32)));
            }
        }
        self.lift_str_gen(lay, mw, rt, addr)
    }

    pub(super) fn lift_stp_offset(
        &mut self,
        lay: &FrameLayout,
        rt1: Reg,
        rt2: Reg,
        rn: Reg,
        imm: u64,
    ) -> Result<()> {
        if let Some((s1, s2)) = self.resolve_direct_slot_pair(lay, rn, imm) {
            let sv1 = self.read_reg_sym_for_slot64(rt1)?;
            let sv2 = self.read_reg_sym_for_slot64(rt2)?;
            self.set_loc(Loc::Slot(s1), Some(sv1))?;
            self.set_loc(Loc::Slot(s2), Some(sv2))
        } else {
            self.lift_stp_gen(lay, rt1, rt2, AddrMode::Offset(rn, imm))
        }
    }

    pub(super) fn lift_stp_pre_sp(
        &mut self,
        lay: &FrameLayout,
        rt1: Reg,
        rt2: Reg,
        imm: u64,
    ) -> Result<()> {
        let new_off = self.sp_off + (imm as i64);
        if !(-(lay.frame_size as i64) <= new_off && new_off <= 0 && new_off % 16 == 0) {
            bail!("stp PreIndex SP invalid newOff {}", new_off);
        }
        let sv1 = self.read_reg_sym_for_slot64(rt1)?;
        let sv2 = self.read_reg_sym_for_slot64(rt2)?;
        self.sp_off = new_off;
        let Some((s1, s2)) = self.resolve_direct_slot_pair(lay, Reg::Sp, 0) else {
            bail!("stp PreIndex SP failed to resolve slot pair");
        };
        self.set_loc(Loc::Slot(s1), Some(sv1))?;
        self.set_loc(Loc::Slot(s2), Some(sv2))
    }

    pub(super) fn lift_ldp_w64_offset(
        &mut self,
        lay: &FrameLayout,
        rt1: Reg,
        rt2: Reg,
        rn: Reg,
        imm: u64,
    ) -> Result<()> {
        if rt1 == rt2 {
            bail!("ldp duplicate targets");
        }
        if let Some((s1, s2)) = self.resolve_direct_slot_pair(lay, rn, imm) {
            let Some(sv1) = self.slots[s1].clone() else {
                bail!("ldp uninitialized slot {}", s1);
            };
            let Some(sv2) = self.slots[s2].clone() else {
                bail!("ldp uninitialized slot {}", s2);
            };
            if matches!(sv1, SymVal::Ssa(_, IrTy::I32) | SymVal::SavedD(_))
                || matches!(sv2, SymVal::Ssa(_, IrTy::I32) | SymVal::SavedD(_))
            {
                bail!("64-bit ldp from incompatible private slot pair ({}, {})", s1, s2);
            }
            self.write_gpr(rt1, sv1)?;
            self.write_gpr(rt2, sv2)
        } else if let Some((s1, s2)) = self.resolve_direct_stack_arg_pair(lay, rn, imm) {
            let Some(id1) = self.stack_args.get(s1).copied().flatten() else {
                bail!("ldp uninitialized incoming stackArg slot {}", s1);
            };
            let Some(id2) = self.stack_args.get(s2).copied().flatten() else {
                bail!("ldp uninitialized incoming stackArg slot {}", s2);
            };
            self.write_gpr(rt1, SymVal::Ssa(id1, IrTy::I64))?;
            self.write_gpr(rt2, SymVal::Ssa(id2, IrTy::I64))
        } else {
            self.lift_ldp_gen(lay, rt1, rt2, AddrMode::Offset(rn, imm))
        }
    }

    pub(super) fn lift_ldp_w64_post_sp(
        &mut self,
        lay: &FrameLayout,
        rt1: Reg,
        rt2: Reg,
        imm: u64,
    ) -> Result<()> {
        if rt1 == rt2 {
            bail!("ldp duplicate targets");
        }
        let Some((s1, s2)) = self.resolve_direct_slot_pair(lay, Reg::Sp, 0) else {
            bail!("ldp PostIndex SP failed to resolve private slot pair");
        };
        let Some(sv1) = self.slots[s1].clone() else {
            bail!("ldp uninitialized slot {}", s1);
        };
        let Some(sv2) = self.slots[s2].clone() else {
            bail!("ldp uninitialized slot {}", s2);
        };
        if matches!(sv1, SymVal::Ssa(_, IrTy::I32) | SymVal::SavedD(_))
            || matches!(sv2, SymVal::Ssa(_, IrTy::I32) | SymVal::SavedD(_))
        {
            bail!(
                "64-bit ldp PostIndex SP from incompatible private slot pair ({}, {})",
                s1,
                s2
            );
        }
        let new_off = self.sp_off + (imm as i64);
        if !(-(lay.frame_size as i64) <= new_off && new_off <= 0 && new_off % 16 == 0) {
            bail!("ldp PostIndex SP invalid newOff {}", new_off);
        }
        self.sp_off = new_off;
        self.write_gpr(rt1, sv1)?;
        self.write_gpr(rt2, sv2)
    }

    pub(super) fn lift_stp_w32(
        &mut self,
        lay: &FrameLayout,
        rt1: Reg,
        rt2: Reg,
        addr: AddrMode,
    ) -> Result<()> {
        let v1 = self.read_reg32_or_undef(rt1)?;
        let v1_64 = self.emit1(PureOp::Zext32to64, v1);
        let v2 = self.read_reg32_or_undef(rt2)?;
        let v2_64 = self.emit1(PureOp::Zext32to64, v2);
        let v2_hi = self.emit1(PureOp::Shl64Imm(32), v2_64);
        let packed = self.emit2(PureOp::Or64, v1_64, v2_hi);
        let (addr_id, wb) = self.lift_addr_mode(lay, addr)?;
        if let Some((wb_reg, _)) = wb {
            if rt1 == wb_reg || rt2 == wb_reg {
                bail!("stp32 writeback overlap");
            }
        }
        let d_addr = to_db(self.next_id, addr_id);
        let d_val = to_db(self.next_id, packed);
        self.push_effect(Op::Store {
            width: MemWidth::X64,
            addr: d_addr,
            val: d_val,
        });
        if let Some((wb_reg, wb_id)) = wb {
            self.write_gpr(wb_reg, SymVal::Ssa(wb_id, IrTy::I64))?;
        }
        Ok(())
    }

    pub(super) fn lift_ldp_w32(
        &mut self,
        lay: &FrameLayout,
        rt1: Reg,
        rt2: Reg,
        addr: AddrMode,
    ) -> Result<()> {
        if rt1 == rt2 {
            bail!("ldp duplicate targets");
        }
        if let AddrMode::Offset(rn, imm) = addr {
            if let Some((slot_idx, 0)) = self.resolve_direct_stack_arg(lay, rn, imm, 8) {
                let Some(w64_id) = self.stack_args.get(slot_idx).copied().flatten() else {
                    bail!("ldp32 uninitialized incoming stackArg slot {}", slot_idx);
                };
                let v1_id = self.emit1(PureOp::Trunc64to32, w64_id);
                let hi_id = self.emit1(PureOp::Lsr64Imm(32), w64_id);
                let v2_id = self.emit1(PureOp::Trunc64to32, hi_id);
                self.write_gpr(rt1, SymVal::Ssa(v1_id, IrTy::I32))?;
                return self.write_gpr(rt2, SymVal::Ssa(v2_id, IrTy::I32));
            }
        }
        let (addr_id, wb) = self.lift_addr_mode(lay, addr)?;
        if let Some((wb_reg, _)) = wb {
            if rt1 == wb_reg || rt2 == wb_reg {
                bail!("ldp32 writeback overlap");
            }
        }
        let d_addr = to_db(self.next_id, addr_id);
        let w64_id = self.push_op(Op::Load {
            width: MemWidth::X64,
            signed: false,
            out64: true,
            addr: d_addr,
        });
        let v1_id = self.emit1(PureOp::Trunc64to32, w64_id);
        let hi_id = self.emit1(PureOp::Lsr64Imm(32), w64_id);
        let v2_id = self.emit1(PureOp::Trunc64to32, hi_id);
        if let Some((wb_reg, wb_id)) = wb {
            self.write_gpr(wb_reg, SymVal::Ssa(wb_id, IrTy::I64))?;
        }
        self.write_gpr(rt1, SymVal::Ssa(v1_id, IrTy::I32))?;
        self.write_gpr(rt2, SymVal::Ssa(v2_id, IrTy::I32))
    }

    pub(super) fn lift_ldpsw(
        &mut self,
        lay: &FrameLayout,
        rt1: Reg,
        rt2: Reg,
        addr: AddrMode,
    ) -> Result<()> {
        if rt1 == rt2 {
            bail!("ldpsw duplicate targets");
        }
        if let AddrMode::Offset(rn, imm) = addr {
            if let Some((slot_idx, 0)) = self.resolve_direct_stack_arg(lay, rn, imm, 8) {
                let Some(w64_id) = self.stack_args.get(slot_idx).copied().flatten() else {
                    bail!("ldpsw uninitialized incoming stackArg slot {}", slot_idx);
                };
                let lo32_id = self.emit1(PureOp::Trunc64to32, w64_id);
                let v1_id = self.emit1(PureOp::Sext32to64, lo32_id);
                let hi64_id = self.emit1(PureOp::Lsr64Imm(32), w64_id);
                let hi32_id = self.emit1(PureOp::Trunc64to32, hi64_id);
                let v2_id = self.emit1(PureOp::Sext32to64, hi32_id);
                self.write_gpr(rt1, SymVal::Ssa(v1_id, IrTy::I64))?;
                return self.write_gpr(rt2, SymVal::Ssa(v2_id, IrTy::I64));
            }
        }
        let (addr_id, wb) = self.lift_addr_mode(lay, addr)?;
        if let Some((wb_reg, _)) = wb {
            if rt1 == wb_reg || rt2 == wb_reg {
                bail!("ldpsw writeback overlap");
            }
        }
        let d_addr = to_db(self.next_id, addr_id);
        let w64_id = self.push_op(Op::Load {
            width: MemWidth::X64,
            signed: false,
            out64: true,
            addr: d_addr,
        });
        let lo32_id = self.emit1(PureOp::Trunc64to32, w64_id);
        let v1_id = self.emit1(PureOp::Sext32to64, lo32_id);
        let hi64_id = self.emit1(PureOp::Lsr64Imm(32), w64_id);
        let hi32_id = self.emit1(PureOp::Trunc64to32, hi64_id);
        let v2_id = self.emit1(PureOp::Sext32to64, hi32_id);
        if let Some((wb_reg, wb_id)) = wb {
            self.write_gpr(wb_reg, SymVal::Ssa(wb_id, IrTy::I64))?;
        }
        self.write_gpr(rt1, SymVal::Ssa(v1_id, IrTy::I64))?;
        self.write_gpr(rt2, SymVal::Ssa(v2_id, IrTy::I64))
    }

    pub(super) fn lift_ldar_stlr(
        &mut self,
        lay: &FrameLayout,
        sz: MemWidth,
        is_load: bool,
        rn: Reg,
        rt: Reg,
    ) -> Result<()> {
        let addr_id = self.read_reg64(lay, rn)?;
        if is_load {
            let out64 = matches!(sz, MemWidth::X64);
            let d_addr = to_db(self.next_id, addr_id);
            let val_id = self.push_op(Op::LoadAtomic {
                width: sz,
                out64,
                addr: d_addr,
            });
            let rw = if out64 { RegWidth::W64 } else { RegWidth::W32 };
            self.write_gpr(rt, SymVal::Ssa(val_id, ty_of_width(rw)))
        } else {
            let val_id = match sz {
                MemWidth::X64 => self.read_reg64(lay, rt)?,
                _ => self.read_reg32(rt)?,
            };
            let d_addr = to_db(self.next_id, addr_id);
            let d_val = to_db(self.next_id, val_id);
            self.push_effect(Op::StoreAtomic {
                width: sz,
                addr: d_addr,
                val: d_val,
            });
            Ok(())
        }
    }

    pub(super) fn lift_stxr(
        &mut self,
        lay: &FrameLayout,
        sz: MemWidth,
        rs: Reg,
        rn: Reg,
        rt: Reg,
    ) -> Result<()> {
        let addr_id = self.read_reg64(lay, rn)?;
        let val_id = match sz {
            MemWidth::X64 => self.read_reg64(lay, rt)?,
            _ => self.read_reg32(rt)?,
        };
        let d_addr = to_db(self.next_id, addr_id);
        let d_val = to_db(self.next_id, val_id);
        let status_id = self.push_op(Op::Stxr {
            width: sz,
            addr: d_addr,
            val: d_val,
        });
        self.write_gpr(rs, SymVal::Ssa(status_id, IrTy::I32))
    }

    pub(super) fn lift_atomic_rmw(
        &mut self,
        lay: &FrameLayout,
        op: AtomicOp,
        sz: MemWidth,
        rs: Reg,
        rn: Reg,
        rt: Reg,
    ) -> Result<()> {
        let addr_id = self.read_reg64(lay, rn)?;
        let val_id = match sz {
            MemWidth::X64 => self.read_reg64(lay, rs)?,
            _ => self.read_reg32(rs)?,
        };
        let out64 = matches!(sz, MemWidth::X64);
        let d_addr = to_db(self.next_id, addr_id);
        let d_val = to_db(self.next_id, val_id);
        let old_id = self.push_op(Op::AtomicRmw {
            op,
            width: sz,
            out64,
            addr: d_addr,
            val: d_val,
        });
        let rw = if out64 { RegWidth::W64 } else { RegWidth::W32 };
        self.write_gpr(rt, SymVal::Ssa(old_id, ty_of_width(rw)))
    }

    pub(super) fn lift_cas(
        &mut self,
        lay: &FrameLayout,
        sz: MemWidth,
        rs: Reg,
        rn: Reg,
        rt: Reg,
    ) -> Result<()> {
        let addr_id = self.read_reg64(lay, rn)?;
        let cmp_id = match sz {
            MemWidth::X64 => self.read_reg64(lay, rs)?,
            _ => self.read_reg32(rs)?,
        };
        let new_id = match sz {
            MemWidth::X64 => self.read_reg64(lay, rt)?,
            _ => self.read_reg32(rt)?,
        };
        let out64 = matches!(sz, MemWidth::X64);
        let d_addr = to_db(self.next_id, addr_id);
        let d_cmp = to_db(self.next_id, cmp_id);
        let d_new = to_db(self.next_id, new_id);
        let old_id = self.push_op(Op::Cas {
            width: sz,
            out64,
            addr: d_addr,
            cmp: d_cmp,
            new_val: d_new,
        });
        let rw = if out64 { RegWidth::W64 } else { RegWidth::W32 };
        self.write_gpr(rs, SymVal::Ssa(old_id, ty_of_width(rw)))
    }
}
