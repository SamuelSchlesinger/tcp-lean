// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! NEON/SIMD ALU and memory instruction lifting (`FMOV`, `MOVI`/`MVNI`, shifts, three-same,
//! two-reg misc, across-lanes, permute, `EXT`, `TBL`/`TBX`, `PMULL`, three-different,
//! `LD1`/`LD1R`/`LD4R`/`ST1`, `LD2`-`LD4`/`ST2`-`ST4`, and `LDR`/`STR`/`LDP`/`STP`).

use super::state::{FnLiftState, to_db};
use super::{FrameLayout, Loc, SymVal};
use crate::cfg::IrTy;
use crate::decode::{
    AddrMode, MemWidth, Reg, SimdMemSize, valid_simd_ld_st1_single, valid_simd_three_diff,
};
use crate::lift::{Op, PureOp};
use anyhow::{Result, bail};

pub(super) fn is_callee_saved_vreg_idx(idx: u8) -> bool {
    (8..=15).contains(&idx)
}

fn vfp_expand_imm32(imm8: u8) -> u32 {
    let sign = ((imm8 >> 7) as u32) << 31;
    let b6 = ((imm8 >> 6) & 1) != 0;
    let not_b6 = if b6 { 0 } else { 1u32 << 30 };
    let rep_b6 = if b6 { 0x1fu32 << 25 } else { 0 };
    let rest = ((imm8 & 0x3f) as u32) << 19;
    sign | not_b6 | rep_b6 | rest
}

fn vfp_expand_imm64(imm8: u8) -> u64 {
    let sign = ((imm8 >> 7) as u64) << 63;
    let b6 = ((imm8 >> 6) & 1) != 0;
    let not_b6 = if b6 { 0 } else { 1u64 << 62 };
    let rep_b6 = if b6 { 0xffu64 << 54 } else { 0 };
    let rest = ((imm8 & 0x3f) as u64) << 48;
    sign | not_b6 | rep_b6 | rest
}

fn adv_simd_expand_imm(op: bool, cmode: u8, imm8: u8) -> u64 {
    let c31 = (cmode >> 1) & 7;
    let c0 = (cmode & 1) != 0;
    match c31 {
        0..=3 => {
            let w32 = (imm8 as u32) << (c31 * 8);
            ((w32 as u64) << 32) | (w32 as u64)
        }
        4..=5 => {
            let h16 = (imm8 as u16) << ((c31 - 4) * 8);
            let w32 = ((h16 as u32) << 16) | (h16 as u32);
            ((w32 as u64) << 32) | (w32 as u64)
        }
        6 => {
            let w32 = if !c0 {
                ((imm8 as u32) << 8) | 0xff
            } else {
                ((imm8 as u32) << 16) | 0xffff
            };
            ((w32 as u64) << 32) | (w32 as u64)
        }
        _ => {
            if !c0 && !op {
                let mut d64 = 0u64;
                for i in 0..8 {
                    d64 |= (imm8 as u64) << (i * 8);
                }
                d64
            } else if !c0 && op {
                let mut d64 = 0u64;
                for i in 0..8 {
                    if ((imm8 >> i) & 1) != 0 {
                        d64 |= 0xffu64 << (i * 8);
                    }
                }
                d64
            } else if c0 && !op {
                let w32 = vfp_expand_imm32(imm8);
                ((w32 as u64) << 32) | (w32 as u64)
            } else {
                vfp_expand_imm64(imm8)
            }
        }
    }
}

pub(crate) fn eval_simd_movi_imm(
    q: bool,
    op: bool,
    immh: u8,
    immb: u8,
    opc: u8,
    rn: u8,
) -> Option<u128> {
    if immh != 0 || (opc & 1) != 0 {
        return None;
    }
    let imm8: u8 = ((immb & 7) << 5) | (rn & 0x1f);
    let cmode: u8 = (opc >> 1) & 0xf;
    let imm64 = adv_simd_expand_imm(op, cmode, imm8);
    let expand = |d64: u64| -> u128 {
        if q {
            ((d64 as u128) << 64) | (d64 as u128)
        } else {
            d64 as u128
        }
    };
    if !op
        && ((cmode & 0b1001) == 0b0000
            || (cmode & 0b1101) == 0b1000
            || (cmode & 0b1110) == 0b1100
            || cmode == 0b1110
            || cmode == 0b1111)
    {
        Some(expand(imm64))
    } else if op
        && ((cmode & 0b1001) == 0b0000
            || (cmode & 0b1101) == 0b1000
            || (cmode & 0b1110) == 0b1100)
    {
        Some(expand(!imm64))
    } else if op && cmode == 0b1110 {
        Some(expand(imm64))
    } else if op && cmode == 0b1111 && q {
        Some(expand(imm64))
    } else {
        None
    }
}

pub(crate) fn valid_simd_mod_imm_rmw(opc: u8) -> bool {
    let cmode = (opc >> 1) & 0xf;
    (opc & 1) == 0 && ((cmode & 0b1001) == 0b0001 || (cmode & 0b1101) == 0b1001)
}

pub(crate) fn valid_simd_imm_shift(q: bool, op: bool, immh: u8, opc: u8) -> bool {
    let immh_b3 = (immh & 0b1000) != 0;
    if immh == 0 {
        false
    } else if !op && opc == 0b01010 && !(immh_b3 && !q) {
        true
    } else if opc == 0b10100 && !immh_b3 {
        true
    } else if op && (opc == 0b01000 || opc == 0b01010) && !(immh_b3 && !q) {
        true
    } else if (opc == 0b00000 || opc == 0b00010 || opc == 0b00100 || opc == 0b00110)
        && !(immh_b3 && !q)
    {
        true
    } else if op && opc == 0b01100 && !(immh_b3 && !q) {
        true
    } else if opc == 0b01110 && !(immh_b3 && !q) {
        true
    } else if (opc == 0b10000 || opc == 0b10001 || opc == 0b10010 || opc == 0b10011) && !immh_b3 {
        true
    } else {
        false
    }
}

pub(crate) fn simd_imm_shift_is_rmw(q: bool, op: bool, opc: u8) -> bool {
    (opc == 0b00010 || opc == 0b00110)
        || (op && (opc == 0b01000 || opc == 0b01010))
        || (q && (opc == 0b10000 || opc == 0b10001 || opc == 0b10010 || opc == 0b10011))
}

pub(crate) fn valid_simd_three_same(q: bool, u: bool, size: u8, opc: u8) -> bool {
    if opc == 0b00011 {
        true
    } else if size == 0b11 && !q {
        false
    } else if opc == 0b10000
        || opc == 0b10001
        || opc == 0b00111
        || opc == 0b00110
        || opc == 0b01000
    {
        true
    } else if !u && opc == 0b10111 {
        true
    } else if opc == 0b10010 && size != 0b11 {
        true
    } else if opc == 0b10011 && !u && size != 0b11 {
        true
    } else if opc == 0b10011 && u && size == 0b00 {
        true
    } else if (opc == 0b00000 || opc == 0b00010 || opc == 0b00100) && size != 0b11 {
        true
    } else if opc == 0b00001 || opc == 0b00101 {
        true
    } else if opc == 0b01001 || opc == 0b01010 || opc == 0b01011 {
        true
    } else if (opc == 0b01100 || opc == 0b01101 || opc == 0b01110 || opc == 0b01111) && size != 0b11
    {
        true
    } else if (opc == 0b10100 || opc == 0b10101) && size != 0b11 {
        true
    } else if opc == 0b10110 && (size == 0b01 || size == 0b10) {
        true
    } else {
        false
    }
}

pub(crate) fn simd_three_same_is_rmw(u: bool, size: u8, opc: u8) -> bool {
    (opc == 0b00011 && u && size != 0b00)
        || (opc == 0b01111 && size != 0b11)
        || (opc == 0b10010 && size != 0b11)
}

pub(crate) fn valid_simd_two_reg_misc(q: bool, u: bool, size: u8, opc: u8) -> bool {
    if !u && opc == 0b00000 && size != 0b11 {
        true
    } else if u && opc == 0b00000 && size < 2 {
        true
    } else if !u && opc == 0b00001 && size == 0b00 {
        true
    } else if (opc == 0b00010 || opc == 0b00110) && size != 0b11 {
        true
    } else if opc == 0b00011 && !(size == 0b11 && !q) {
        true
    } else if opc == 0b00100 && size != 0b11 {
        true
    } else if opc == 0b00101 && size == 0b00 {
        true
    } else if u && opc == 0b00101 && size == 0b01 {
        true
    } else if (opc == 0b00111 || opc == 0b01000 || opc == 0b01001 || opc == 0b01011)
        && !(size == 0b11 && !q)
    {
        true
    } else if !u && opc == 0b01010 && !(size == 0b11 && !q) {
        true
    } else if opc == 0b01111 && (size & 2) != 0 && !(size == 0b11 && !q) {
        true
    } else if (opc == 0b10010 || opc == 0b10100) && size != 0b11 {
        true
    } else if u && opc == 0b10011 && size != 0b11 {
        true
    } else if opc == 0b11100 && size == 0b10 {
        true
    } else {
        false
    }
}

pub(crate) fn simd_two_reg_misc_is_rmw(q: bool, size: u8, opc: u8) -> bool {
    (opc == 0b00110 && size != 0b11)
        || (opc == 0b00011 && !(size == 0b11 && !q))
        || (q && (opc == 0b10010 || opc == 0b10100) && size != 0b11)
}

pub(crate) fn valid_simd_across_lanes(q: bool, u: bool, size: u8, opc: u8) -> bool {
    !(size == 0b10 && !q)
        && size != 0b11
        && (opc == 0b00011 || (!u && opc == 0b11011) || opc == 0b01010 || opc == 0b11010)
}

pub(crate) fn valid_simd_permute(q: bool, size: u8, opc: u8) -> bool {
    !(opc == 0b000 || opc == 0b100) && !(size == 0b11 && !q)
}

pub(crate) fn valid_simd_ext(q: bool, imm4: u8) -> bool {
    !(!q && (imm4 & 0b1000) != 0)
}

pub(crate) fn simd_three_diff_is_rmw(q: bool, opc: u8) -> bool {
    (q && (opc == 4 || opc == 6)) || opc == 5 || opc == 8 || opc == 10
}

pub(crate) fn valid_simd_dup_scalar(imm5: u8) -> bool {
    (imm5 & 0xf) != 0
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum SimdInsDupKind {
    DupGpr,
    DupElem,
    InsGpr,
    InsElem,
    MoveToGpr { is64: bool },
}

pub(crate) fn classify_simd_ins_dup(q: bool, op: bool, imm5: u8, imm4: u8) -> Option<SimdInsDupKind> {
    if (imm5 & 0xf) == 0 {
        return None;
    }
    let esize: usize = if (imm5 & 1) != 0 {
        8
    } else if (imm5 & 2) != 0 {
        16
    } else if (imm5 & 4) != 0 {
        32
    } else {
        64
    };
    if !op && imm4 == 0b0001 && !(esize == 64 && !q) {
        Some(SimdInsDupKind::DupGpr)
    } else if !op && imm4 == 0b0000 && !(esize == 64 && !q) {
        Some(SimdInsDupKind::DupElem)
    } else if q && !op && imm4 == 0b0011 {
        Some(SimdInsDupKind::InsGpr)
    } else if !op && imm4 == 0b0111 && ((q && esize == 64) || (!q && esize < 64)) {
        Some(SimdInsDupKind::MoveToGpr { is64: q })
    } else if !op && imm4 == 0b0101 && ((q && esize < 64) || (!q && esize < 32)) {
        Some(SimdInsDupKind::MoveToGpr { is64: q })
    } else if q && op {
        Some(SimdInsDupKind::InsElem)
    } else {
        None
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum FmovGprVecKind {
    ToGpr64FromD,
    ToGpr32FromS,
    ToGpr64FromHiD,
    ToDFromGpr64,
    ToSFromGpr32,
    ToHiDFromGpr64,
}

pub(crate) fn classify_fmov_gpr_vec(
    sf: bool,
    ftype: u8,
    rmode: u8,
    opcode: u8,
) -> Option<FmovGprVecKind> {
    if opcode == 0b110 && sf && ftype == 0b01 && rmode == 0b00 {
        Some(FmovGprVecKind::ToGpr64FromD)
    } else if opcode == 0b110 && !sf && ftype == 0b00 && rmode == 0b00 {
        Some(FmovGprVecKind::ToGpr32FromS)
    } else if opcode == 0b110 && sf && ftype == 0b10 && rmode == 0b01 {
        Some(FmovGprVecKind::ToGpr64FromHiD)
    } else if opcode == 0b111 && sf && ftype == 0b01 && rmode == 0b00 {
        Some(FmovGprVecKind::ToDFromGpr64)
    } else if opcode == 0b111 && !sf && ftype == 0b00 && rmode == 0b00 {
        Some(FmovGprVecKind::ToSFromGpr32)
    } else if opcode == 0b111 && sf && ftype == 0b10 && rmode == 0b01 {
        Some(FmovGprVecKind::ToHiDFromGpr64)
    } else {
        None
    }
}

pub(crate) fn simd_ld_st_single_info(
    q: bool,
    scale: u8,
    s_bit: bool,
    size: u8,
) -> Option<(MemWidth, usize)> {
    if !crate::decode::valid_simd_ld_st_single(scale, s_bit, size) {
        return None;
    }
    let q_nat = if q { 1usize } else { 0 };
    let s_nat = if s_bit { 1usize } else { 0 };
    if scale == 0 {
        Some((MemWidth::B8, (q_nat << 3) | (s_nat << 2) | (size as usize)))
    } else if scale == 1 {
        Some((
            MemWidth::H16,
            (q_nat << 2) | (s_nat << 1) | (((size >> 1) & 1) as usize),
        ))
    } else if (size & 1) == 0 {
        Some((MemWidth::W32, (q_nat << 1) | s_nat))
    } else {
        Some((MemWidth::X64, q_nat))
    }
}

pub(crate) fn simd_ld_st1_single_info(
    q: bool,
    opcode: u8,
    s_bit: bool,
    size: u8,
) -> Option<(MemWidth, usize)> {
    if !valid_simd_ld_st1_single(opcode, s_bit, size) {
        return None;
    }
    let q_nat = if q { 1usize } else { 0 };
    let s_nat = if s_bit { 1usize } else { 0 };
    let opc_hi = (opcode >> 1) & 3;
    if opc_hi == 0 {
        Some((MemWidth::B8, (q_nat << 3) | (s_nat << 2) | (size as usize)))
    } else if opc_hi == 1 {
        Some((
            MemWidth::H16,
            (q_nat << 2) | (s_nat << 1) | (((size >> 1) & 1) as usize),
        ))
    } else if (size & 1) == 0 {
        Some((MemWidth::W32, (q_nat << 1) | s_nat))
    } else {
        Some((MemWidth::X64, q_nat))
    }
}

impl FnLiftState {
    pub(super) fn lift_ldr_simd(
        &mut self,
        lay: &FrameLayout,
        sz: SimdMemSize,
        vt: u8,
        addr: AddrMode,
    ) -> Result<()> {
        if let (SimdMemSize::D64, AddrMode::PostIndex(Reg::Sp, imm)) = (sz, addr) {
            if !is_callee_saved_vreg_idx(vt) {
                bail!("ldrSimd PostIndex SP requires callee-saved d8..d15, got d{}", vt);
            }
            let Some(slot_id) = self.resolve_direct_slot(lay, Reg::Sp, 0, 8) else {
                bail!("ldrSimd PostIndex SP failed to resolve private slot");
            };
            let k = vt - 8;
            if self.slots[slot_id] != Some(SymVal::SavedD(k)) {
                bail!(
                    "ldrSimd PostIndex SP slot {} expected SavedD({}), got {:?}",
                    slot_id,
                    k,
                    self.slots[slot_id]
                );
            }
            let new_off = self.sp_off + (imm as i64);
            if !(-(lay.frame_size as i64) <= new_off && new_off <= 0 && new_off % 16 == 0) {
                bail!("ldrSimd PostIndex SP invalid newOff {}", new_off);
            }
            self.sp_off = new_off;
            self.vreg[vt as usize] = None;
            self.set_d_saved(vt);
            return Ok(());
        }
        if let (
            SimdMemSize::D64,
            AddrMode::Offset(rn, imm) | AddrMode::UnscaledOffset(rn, imm),
        ) = (sz, addr)
        {
            if let Some(slot_id) = self.resolve_direct_slot(lay, rn, imm, 8) {
                if !is_callee_saved_vreg_idx(vt) {
                    bail!(
                        "ldrSimd from private slot {} requires callee-saved d8..d15, got d{}",
                        slot_id,
                        vt
                    );
                }
                let k = vt - 8;
                if self.slots[slot_id] != Some(SymVal::SavedD(k)) {
                    bail!(
                        "ldrSimd from private slot {} expected SavedD({}), got {:?}",
                        slot_id,
                        k,
                        self.slots[slot_id]
                    );
                }
                self.vreg[vt as usize] = None;
                self.set_d_saved(vt);
                return Ok(());
            }
            if let Some((slot_idx, 0)) = self.resolve_direct_stack_arg(lay, rn, imm, 8) {
                let Some(id) = self.stack_args.get(slot_idx).copied().flatten() else {
                    bail!("ldrSimd D64 uninitialized incoming stackArg slot {}", slot_idx);
                };
                let val_id = self.emit1(PureOp::FmovDFrom64, id);
                return self.write_vreg(vt, val_id);
            }
        }
        if let (
            SimdMemSize::Q128,
            AddrMode::Offset(rn, imm) | AddrMode::UnscaledOffset(rn, imm),
        ) = (sz, addr)
        {
            if let Some((s1, s2)) = self.resolve_direct_stack_arg_pair(lay, rn, imm) {
                let Some(id1) = self.stack_args.get(s1).copied().flatten() else {
                    bail!("ldrSimd Q128 uninitialized incoming stackArg slot {}", s1);
                };
                let Some(id2) = self.stack_args.get(s2).copied().flatten() else {
                    bail!("ldrSimd Q128 uninitialized incoming stackArg slot {}", s2);
                };
                let v0_id = self.emit1(PureOp::FmovDFrom64, id1);
                let val_id = self.emit2(PureOp::FmovHiDFrom64, v0_id, id2);
                return self.write_vreg(vt, val_id);
            }
        }
        let (addr_id, wb) = self.lift_addr_mode(lay, addr)?;
        let d_addr = to_db(self.next_id, addr_id);
        let val_id = match sz {
            SimdMemSize::Q128 => self.push_op(Op::LoadQ { addr: d_addr }),
            SimdMemSize::D64 => self.push_op(Op::LoadD { addr: d_addr }),
            SimdMemSize::S32 | SimdMemSize::H16 | SimdMemSize::B8 => {
                let mw = match sz {
                    SimdMemSize::S32 => MemWidth::W32,
                    SimdMemSize::H16 => MemWidth::H16,
                    SimdMemSize::B8 => MemWidth::B8,
                    _ => unreachable!(),
                };
                let g64_id = self.push_op(Op::Load {
                    width: mw,
                    signed: false,
                    out64: true,
                    addr: d_addr,
                });
                self.emit1(PureOp::FmovDFrom64, g64_id)
            }
        };
        if let Some((wb_reg, wb_id)) = wb {
            self.write_gpr(wb_reg, SymVal::Ssa(wb_id, IrTy::I64))?;
        }
        self.write_vreg(vt, val_id)
    }

    pub(super) fn lift_str_simd(
        &mut self,
        lay: &FrameLayout,
        sz: SimdMemSize,
        vt: u8,
        addr: AddrMode,
    ) -> Result<()> {
        if let (SimdMemSize::D64, AddrMode::PreIndex(Reg::Sp, imm)) = (sz, addr) {
            if !self.is_d_saved(vt) {
                bail!("strSimd PreIndex SP requires untouched callee-saved d{}", vt);
            }
            let new_off = self.sp_off + (imm as i64);
            if !(-(lay.frame_size as i64) <= new_off && new_off <= 0 && new_off % 16 == 0) {
                bail!("strSimd PreIndex SP invalid newOff {}", new_off);
            }
            self.sp_off = new_off;
            let Some(slot_id) = self.resolve_direct_slot(lay, Reg::Sp, 0, 8) else {
                bail!("strSimd PreIndex SP failed to resolve private slot");
            };
            return self.set_loc(Loc::Slot(slot_id), Some(SymVal::SavedD(vt - 8)));
        }
        if let (
            SimdMemSize::D64,
            AddrMode::Offset(rn, imm) | AddrMode::UnscaledOffset(rn, imm),
        ) = (sz, addr)
        {
            if let Some(slot_id) = self.resolve_direct_slot(lay, rn, imm, 8) {
                if !self.is_d_saved(vt) {
                    bail!(
                        "strSimd to private slot {} requires untouched callee-saved d{}",
                        slot_id,
                        vt
                    );
                }
                return self.set_loc(Loc::Slot(slot_id), Some(SymVal::SavedD(vt - 8)));
            }
        }
        let (addr_id, wb) = self.lift_addr_mode(lay, addr)?;
        let v_id = self.read_vreg(vt)?;
        match sz {
            SimdMemSize::Q128 => {
                let d_addr = to_db(self.next_id, addr_id);
                let d_val = to_db(self.next_id, v_id);
                self.push_effect(Op::StoreQ {
                    addr: d_addr,
                    val: d_val,
                });
            }
            SimdMemSize::D64 => {
                let d_addr = to_db(self.next_id, addr_id);
                let d_val = to_db(self.next_id, v_id);
                self.push_effect(Op::StoreD {
                    addr: d_addr,
                    val: d_val,
                });
            }
            SimdMemSize::S32 | SimdMemSize::H16 | SimdMemSize::B8 => {
                let mw = match sz {
                    SimdMemSize::S32 => MemWidth::W32,
                    SimdMemSize::H16 => MemWidth::H16,
                    SimdMemSize::B8 => MemWidth::B8,
                    _ => unreachable!(),
                };
                let g64_id = self.emit1(PureOp::Fmov64FromD, v_id);
                let d_addr = to_db(self.next_id, addr_id);
                let d_val = to_db(self.next_id, g64_id);
                self.push_effect(Op::Store {
                    width: mw,
                    addr: d_addr,
                    val: d_val,
                });
            }
        }
        if let Some((wb_reg, wb_id)) = wb {
            self.write_gpr(wb_reg, SymVal::Ssa(wb_id, IrTy::I64))?;
        }
        Ok(())
    }

    pub(super) fn lift_ldp_simd(
        &mut self,
        lay: &FrameLayout,
        sz: SimdMemSize,
        vt1: u8,
        vt2: u8,
        addr: AddrMode,
    ) -> Result<()> {
        if vt1 == vt2 {
            bail!("ldpSimd duplicate targets");
        }
        if let (SimdMemSize::D64, AddrMode::PostIndex(Reg::Sp, imm)) = (sz, addr) {
            if !is_callee_saved_vreg_idx(vt1) || !is_callee_saved_vreg_idx(vt2) {
                bail!(
                    "ldpSimd PostIndex SP requires callee-saved d8..d15, got d{}, d{}",
                    vt1,
                    vt2
                );
            }
            let Some((s1, s2)) = self.resolve_direct_slot_pair(lay, Reg::Sp, 0) else {
                bail!("ldpSimd PostIndex SP failed to resolve private slot pair");
            };
            let (k1, k2) = (vt1 - 8, vt2 - 8);
            if self.slots[s1] != Some(SymVal::SavedD(k1))
                || self.slots[s2] != Some(SymVal::SavedD(k2))
            {
                bail!(
                    "ldpSimd PostIndex SP slots ({}, {}) expected SavedD({}, {}), got ({:?}, {:?})",
                    s1,
                    s2,
                    k1,
                    k2,
                    self.slots[s1],
                    self.slots[s2]
                );
            }
            let new_off = self.sp_off + (imm as i64);
            if !(-(lay.frame_size as i64) <= new_off && new_off <= 0 && new_off % 16 == 0) {
                bail!("ldpSimd PostIndex SP invalid newOff {}", new_off);
            }
            self.sp_off = new_off;
            self.vreg[vt1 as usize] = None;
            self.vreg[vt2 as usize] = None;
            self.set_d_saved(vt1);
            self.set_d_saved(vt2);
            return Ok(());
        }
        if let (SimdMemSize::D64, AddrMode::Offset(rn, imm)) = (sz, addr) {
            if let Some((s1, s2)) = self.resolve_direct_slot_pair(lay, rn, imm) {
                if !is_callee_saved_vreg_idx(vt1) || !is_callee_saved_vreg_idx(vt2) {
                    bail!(
                        "ldpSimd from private slot pair ({}, {}) requires callee-saved d8..d15, got d{}, d{}",
                        s1,
                        s2,
                        vt1,
                        vt2
                    );
                }
                let (k1, k2) = (vt1 - 8, vt2 - 8);
                if self.slots[s1] != Some(SymVal::SavedD(k1))
                    || self.slots[s2] != Some(SymVal::SavedD(k2))
                {
                    bail!(
                        "ldpSimd from private slot pair ({}, {}) expected SavedD({}, {}), got ({:?}, {:?})",
                        s1,
                        s2,
                        k1,
                        k2,
                        self.slots[s1],
                        self.slots[s2]
                    );
                }
                self.vreg[vt1 as usize] = None;
                self.vreg[vt2 as usize] = None;
                self.set_d_saved(vt1);
                self.set_d_saved(vt2);
                return Ok(());
            }
        }
        let (addr_id, wb) = self.lift_addr_mode(lay, addr)?;
        let d_addr = to_db(self.next_id, addr_id);
        let (v1_id, v2_id) = match sz {
            SimdMemSize::Q128 => self.push_pair_op(Op::LoadPairQ { addr: d_addr }),
            SimdMemSize::D64 => {
                let (g1, g2) = self.push_pair_op(Op::LoadPair64 { addr: d_addr });
                let v1 = self.emit1(PureOp::FmovDFrom64, g1);
                let v2 = self.emit1(PureOp::FmovDFrom64, g2);
                (v1, v2)
            }
            SimdMemSize::S32 => {
                let w64 = self.push_op(Op::Load {
                    width: MemWidth::X64,
                    signed: false,
                    out64: true,
                    addr: d_addr,
                });
                let lo32 = self.emit1(PureOp::Trunc64to32, w64);
                let lo64 = self.emit1(PureOp::Zext32to64, lo32);
                let v1 = self.emit1(PureOp::FmovDFrom64, lo64);
                let hi64 = self.emit1(PureOp::Lsr64Imm(32), w64);
                let v2 = self.emit1(PureOp::FmovDFrom64, hi64);
                (v1, v2)
            }
            other => bail!("unsupported ldpSimd size {:?}", other),
        };
        if let Some((wb_reg, wb_id)) = wb {
            self.write_gpr(wb_reg, SymVal::Ssa(wb_id, IrTy::I64))?;
        }
        self.write_vreg(vt1, v1_id)?;
        self.write_vreg(vt2, v2_id)
    }

    pub(super) fn lift_stp_simd(
        &mut self,
        lay: &FrameLayout,
        sz: SimdMemSize,
        vt1: u8,
        vt2: u8,
        addr: AddrMode,
    ) -> Result<()> {
        if let (SimdMemSize::D64, AddrMode::PreIndex(Reg::Sp, imm)) = (sz, addr) {
            if !self.is_d_saved(vt1) || !self.is_d_saved(vt2) {
                bail!(
                    "stpSimd PreIndex SP requires untouched callee-saved d{}, d{}",
                    vt1,
                    vt2
                );
            }
            let new_off = self.sp_off + (imm as i64);
            if !(-(lay.frame_size as i64) <= new_off && new_off <= 0 && new_off % 16 == 0) {
                bail!("stpSimd PreIndex SP invalid newOff {}", new_off);
            }
            self.sp_off = new_off;
            let Some((s1, s2)) = self.resolve_direct_slot_pair(lay, Reg::Sp, 0) else {
                bail!("stpSimd PreIndex SP failed to resolve private slot pair");
            };
            self.set_loc(Loc::Slot(s1), Some(SymVal::SavedD(vt1 - 8)))?;
            return self.set_loc(Loc::Slot(s2), Some(SymVal::SavedD(vt2 - 8)));
        }
        if let (SimdMemSize::D64, AddrMode::Offset(rn, imm)) = (sz, addr) {
            if let Some((s1, s2)) = self.resolve_direct_slot_pair(lay, rn, imm) {
                if !self.is_d_saved(vt1) || !self.is_d_saved(vt2) {
                    bail!(
                        "stpSimd to private slot pair ({}, {}) requires untouched callee-saved d{}, d{}",
                        s1,
                        s2,
                        vt1,
                        vt2
                    );
                }
                self.set_loc(Loc::Slot(s1), Some(SymVal::SavedD(vt1 - 8)))?;
                return self.set_loc(Loc::Slot(s2), Some(SymVal::SavedD(vt2 - 8)));
            }
        }
        let (addr_id, wb) = self.lift_addr_mode(lay, addr)?;
        let v1_id = self.read_vreg(vt1)?;
        let v2_id = self.read_vreg(vt2)?;
        match sz {
            SimdMemSize::Q128 => {
                let d_addr = to_db(self.next_id, addr_id);
                let d_v1 = to_db(self.next_id, v1_id);
                let d_v2 = to_db(self.next_id, v2_id);
                self.push_effect(Op::StorePairQ {
                    addr: d_addr,
                    val1: d_v1,
                    val2: d_v2,
                });
            }
            SimdMemSize::D64 => {
                let g1 = self.emit1(PureOp::Fmov64FromD, v1_id);
                let g2 = self.emit1(PureOp::Fmov64FromD, v2_id);
                let d_addr = to_db(self.next_id, addr_id);
                let d_v1 = to_db(self.next_id, g1);
                let d_v2 = to_db(self.next_id, g2);
                self.push_effect(Op::StorePair64 {
                    addr: d_addr,
                    val1: d_v1,
                    val2: d_v2,
                });
            }
            SimdMemSize::S32 => {
                let g1 = self.emit1(PureOp::Fmov64FromD, v1_id);
                let g1_32 = self.emit1(PureOp::Trunc64to32, g1);
                let g1_z = self.emit1(PureOp::Zext32to64, g1_32);
                let g2 = self.emit1(PureOp::Fmov64FromD, v2_id);
                let g2_hi = self.emit1(PureOp::Shl64Imm(32), g2);
                let packed = self.emit2(PureOp::Or64, g1_z, g2_hi);
                let d_addr = to_db(self.next_id, addr_id);
                let d_val = to_db(self.next_id, packed);
                self.push_effect(Op::Store {
                    width: MemWidth::X64,
                    addr: d_addr,
                    val: d_val,
                });
            }
            other => bail!("unsupported stpSimd size {:?}", other),
        }
        if let Some((wb_reg, wb_id)) = wb {
            self.write_gpr(wb_reg, SymVal::Ssa(wb_id, IrTy::I64))?;
        }
        Ok(())
    }

    pub(super) fn lift_fmov_gpr_vec(
        &mut self,
        lay: &FrameLayout,
        sf: bool,
        ftype: u8,
        rmode: u8,
        opcode: u8,
        rn: u8,
        rd: u8,
    ) -> Result<()> {
        match classify_fmov_gpr_vec(sf, ftype, rmode, opcode) {
            Some(FmovGprVecKind::ToGpr64FromD) => {
                let vn = self.read_vreg(rn)?;
                let res = self.emit1(PureOp::Fmov64FromD, vn);
                self.write_gpr(Reg::from_zr(rd as u32), SymVal::Ssa(res, IrTy::I64))
            }
            Some(FmovGprVecKind::ToGpr32FromS) => {
                let vn = self.read_vreg(rn)?;
                let res = self.emit1(PureOp::Fmov32FromS, vn);
                self.write_gpr(Reg::from_zr(rd as u32), SymVal::Ssa(res, IrTy::I32))
            }
            Some(FmovGprVecKind::ToGpr64FromHiD) => {
                let vn = self.read_vreg(rn)?;
                let res = self.emit1(PureOp::Fmov64FromHiD, vn);
                self.write_gpr(Reg::from_zr(rd as u32), SymVal::Ssa(res, IrTy::I64))
            }
            Some(FmovGprVecKind::ToDFromGpr64) => {
                let rn_id = self.read_reg64(lay, Reg::from_zr(rn as u32))?;
                let res = self.emit1(PureOp::FmovDFrom64, rn_id);
                self.write_vreg(rd, res)
            }
            Some(FmovGprVecKind::ToSFromGpr32) => {
                let rn_id = self.read_reg32(Reg::from_zr(rn as u32))?;
                let res = self.emit1(PureOp::FmovSFrom32, rn_id);
                self.write_vreg(rd, res)
            }
            Some(FmovGprVecKind::ToHiDFromGpr64) => {
                let vd = self.read_vreg(rd)?;
                let rn_id = self.read_reg64(lay, Reg::from_zr(rn as u32))?;
                let res = self.emit2(PureOp::FmovHiDFrom64, vd, rn_id);
                self.write_vreg(rd, res)
            }
            None => bail!("unsupported fmovGprVec"),
        }
    }

    pub(super) fn lift_simd_imm_shift(
        &mut self,
        q: bool,
        op: bool,
        immh: u8,
        immb: u8,
        opcode: u8,
        rn: u8,
        rd: u8,
    ) -> Result<()> {
        if immh == 0 {
            if let Some(c128) = eval_simd_movi_imm(q, op, immh, immb, opcode, rn) {
                let res = self.emit0(PureOp::Const128(c128));
                return self.write_vreg(rd, res);
            }
            if valid_simd_mod_imm_rmw(opcode) {
                let vd = self.read_vreg(rd)?;
                let res = self.emit1(
                    PureOp::SimdModImmRmw {
                        q,
                        op,
                        immb,
                        opc: opcode,
                        rn,
                    },
                    vd,
                );
                return self.write_vreg(rd, res);
            }
            bail!("unsupported simdImmShift modified immediate");
        }
        if !valid_simd_imm_shift(q, op, immh, opcode) {
            bail!("unsupported simdImmShift");
        }
        let vn = self.read_vreg(rn)?;
        let pure_op = PureOp::SimdImmShift {
            q,
            op,
            immh,
            immb,
            opc: opcode,
        };
        let res = if simd_imm_shift_is_rmw(q, op, opcode) {
            let vd = self.read_vreg(rd)?;
            self.emit2(pure_op, vn, vd)
        } else {
            self.emit1(pure_op, vn)
        };
        self.write_vreg(rd, res)
    }

    pub(super) fn lift_simd_ins_dup(
        &mut self,
        lay: &FrameLayout,
        q: bool,
        op: bool,
        imm5: u8,
        imm4: u8,
        rn: u8,
        rd: u8,
    ) -> Result<()> {
        if !q && !op && imm5 == 1 && imm4 == 1 {
            let rn_id = self.read_reg32(Reg::from_zr(rn as u32))?;
            let res = self.emit1(PureOp::Dup8b, rn_id);
            return self.write_vreg(rd, res);
        }
        let pure_op = PureOp::SimdInsDup { q, op, imm5, imm4 };
        match classify_simd_ins_dup(q, op, imm5, imm4) {
            Some(SimdInsDupKind::DupGpr) => {
                let rn_id = self.read_reg64(lay, Reg::from_zr(rn as u32))?;
                let res = self.emit1(pure_op, rn_id);
                self.write_vreg(rd, res)
            }
            Some(SimdInsDupKind::DupElem) => {
                let vn = self.read_vreg(rn)?;
                let res = self.emit1(pure_op, vn);
                self.write_vreg(rd, res)
            }
            Some(SimdInsDupKind::InsGpr) => {
                let rn_id = self.read_reg64(lay, Reg::from_zr(rn as u32))?;
                let vd = self.read_vreg(rd)?;
                let res = self.emit2(pure_op, rn_id, vd);
                self.write_vreg(rd, res)
            }
            Some(SimdInsDupKind::InsElem) => {
                let vn = self.read_vreg(rn)?;
                let vd = self.read_vreg(rd)?;
                let res = self.emit2(pure_op, vn, vd);
                self.write_vreg(rd, res)
            }
            Some(SimdInsDupKind::MoveToGpr { is64 }) => {
                let vn = self.read_vreg(rn)?;
                let res = self.emit1(pure_op, vn);
                let ty = if is64 { IrTy::I64 } else { IrTy::I32 };
                self.write_gpr(Reg::from_zr(rd as u32), SymVal::Ssa(res, ty))
            }
            None => bail!("unsupported simdInsDup"),
        }
    }

    pub(super) fn lift_simd_three_same(
        &mut self,
        q: bool,
        u: bool,
        size: u8,
        rm: u8,
        opcode: u8,
        rn: u8,
        rd: u8,
    ) -> Result<()> {
        if !q && u && size == 0 && opcode == 0b10001 {
            let vn = self.read_vreg(rn)?;
            let vm = self.read_vreg(rm)?;
            let res = self.emit2(PureOp::Cmeq8b, vn, vm);
            return self.write_vreg(rd, res);
        }
        if !valid_simd_three_same(q, u, size, opcode) {
            bail!("unsupported simdThreeSame");
        }
        let vn = self.read_vreg(rn)?;
        let vm = self.read_vreg(rm)?;
        let pure_op = PureOp::SimdThreeSame {
            q,
            u,
            size,
            opc: opcode,
        };
        let res = if simd_three_same_is_rmw(u, size, opcode) {
            let vd = self.read_vreg(rd)?;
            self.emit3(pure_op, vn, vm, vd)
        } else {
            self.emit2(pure_op, vn, vm)
        };
        self.write_vreg(rd, res)
    }

    pub(super) fn lift_simd_two_reg_misc(
        &mut self,
        q: bool,
        u: bool,
        size: u8,
        opcode: u8,
        rn: u8,
        rd: u8,
    ) -> Result<()> {
        if !q && !u && size == 0 && opcode == 0b01010 {
            let vn = self.read_vreg(rn)?;
            let res = self.emit1(PureOp::CmltZero8b, vn);
            return self.write_vreg(rd, res);
        }
        if !valid_simd_two_reg_misc(q, u, size, opcode) {
            bail!("unsupported simdTwoRegMisc");
        }
        let vn = self.read_vreg(rn)?;
        let pure_op = PureOp::SimdTwoRegMisc {
            q,
            u,
            size,
            opc: opcode,
        };
        let res = if simd_two_reg_misc_is_rmw(q, size, opcode) {
            let vd = self.read_vreg(rd)?;
            self.emit2(pure_op, vn, vd)
        } else {
            self.emit1(pure_op, vn)
        };
        self.write_vreg(rd, res)
    }

    pub(super) fn lift_simd_across_lanes(
        &mut self,
        q: bool,
        u: bool,
        size: u8,
        opcode: u8,
        rn: u8,
        rd: u8,
    ) -> Result<()> {
        if !q && u && size == 0 && opcode == 0b01010 {
            let vn = self.read_vreg(rn)?;
            let res = self.emit1(PureOp::Umaxv8b, vn);
            return self.write_vreg(rd, res);
        }
        if !valid_simd_across_lanes(q, u, size, opcode) {
            bail!("unsupported simdAcrossLanes");
        }
        let vn = self.read_vreg(rn)?;
        let res = self.emit1(
            PureOp::SimdAcrossLanes {
                q,
                u,
                size,
                opc: opcode,
            },
            vn,
        );
        self.write_vreg(rd, res)
    }

    pub(super) fn lift_simd_permute(
        &mut self,
        q: bool,
        size: u8,
        rm: u8,
        opcode: u8,
        rn: u8,
        rd: u8,
    ) -> Result<()> {
        if !valid_simd_permute(q, size, opcode) {
            bail!("unsupported simdPermute");
        }
        let vn = self.read_vreg(rn)?;
        let vm = self.read_vreg(rm)?;
        let res = self.emit2(
            PureOp::SimdPermute {
                q,
                size,
                opc: opcode,
            },
            vn,
            vm,
        );
        self.write_vreg(rd, res)
    }

    pub(super) fn lift_simd_ext(
        &mut self,
        q: bool,
        rm: u8,
        imm4: u8,
        rn: u8,
        rd: u8,
    ) -> Result<()> {
        if !valid_simd_ext(q, imm4) {
            bail!("unsupported simdExt");
        }
        let vn = self.read_vreg(rn)?;
        let vm = self.read_vreg(rm)?;
        let res = self.emit2(PureOp::SimdExt { q, imm4 }, vn, vm);
        self.write_vreg(rd, res)
    }

    pub(super) fn lift_simd_tbl(
        &mut self,
        q: bool,
        rm: u8,
        len: u8,
        is_tbx: bool,
        rn: u8,
        rd: u8,
    ) -> Result<()> {
        let n_tbl = (len as usize) + 1;
        let mut args = Vec::with_capacity(n_tbl + 1 + usize::from(is_tbx));
        for k in 0..n_tbl {
            args.push(self.read_vreg((rn + k as u8) & 31)?);
        }
        args.push(self.read_vreg(rm)?);
        if is_tbx {
            args.push(self.read_vreg(rd)?);
        }
        let res = self.emit_many(PureOp::SimdTbl { q, len, is_tbx }, &args);
        self.write_vreg(rd, res)
    }

    pub(super) fn lift_simd_three_diff(
        &mut self,
        q: bool,
        u: bool,
        size: u8,
        rm: u8,
        opcode: u8,
        rn: u8,
        rd: u8,
    ) -> Result<()> {
        if !valid_simd_three_diff(size, opcode) {
            bail!("unsupported simdThreeDiff");
        }
        let vn = self.read_vreg(rn)?;
        let vm = self.read_vreg(rm)?;
        let pure_op = PureOp::SimdThreeDiff {
            q,
            u,
            size,
            opc: opcode,
        };
        let res = if simd_three_diff_is_rmw(q, opcode) {
            let vd = self.read_vreg(rd)?;
            self.emit3(pure_op, vn, vm, vd)
        } else {
            self.emit2(pure_op, vn, vm)
        };
        self.write_vreg(rd, res)
    }

    pub(super) fn lift_simd_dup_scalar(&mut self, imm5: u8, rn: u8, rd: u8) -> Result<()> {
        if !valid_simd_dup_scalar(imm5) {
            bail!("unsupported simdDupScalar");
        }
        let vn = self.read_vreg(rn)?;
        let res = self.emit1(PureOp::SimdDupScalar { imm5 }, vn);
        self.write_vreg(rd, res)
    }

    pub(super) fn lift_simd_addp_scalar(&mut self, rn: u8, rd: u8) -> Result<()> {
        let vn = self.read_vreg(rn)?;
        let res = self.emit1(PureOp::SimdAddpScalar, vn);
        self.write_vreg(rd, res)
    }

    pub(super) fn lift_simd_shl_scalar(&mut self, shift: u8, rn: u8, rd: u8) -> Result<()> {
        let vn = self.read_vreg(rn)?;
        let res = self.emit1(PureOp::SimdShlScalar { shift }, vn);
        self.write_vreg(rd, res)
    }

    pub(super) fn lift_simd_pmull(
        &mut self,
        q: bool,
        is64: bool,
        rm: u8,
        rn: u8,
        rd: u8,
    ) -> Result<()> {
        let vn = self.read_vreg(rn)?;
        let vm = self.read_vreg(rm)?;
        let res = self.emit2(PureOp::SimdPmull { q, is64 }, vn, vm);
        self.write_vreg(rd, res)
    }

    fn lift_simd_mem_addr(
        &mut self,
        lay: &FrameLayout,
        rn: Reg,
        post_idx: bool,
        rm: u8,
        step_bytes: usize,
    ) -> Result<(usize, Option<(Reg, usize)>)> {
        if post_idx && rn == Reg::Sp {
            bail!("SIMD post-index writeback cannot target SP");
        }
        let base_id = self.read_reg64(lay, rn)?;
        if !post_idx {
            return Ok((base_id, None));
        }
        let inc_id = if rm == 31 {
            self.emit0(PureOp::Const64(step_bytes as u64))
        } else {
            self.read_reg64(lay, Reg::from_zr(rm as u32))?
        };
        let wb_id = self.emit2(PureOp::Add64, base_id, inc_id);
        Ok((base_id, Some((rn, wb_id))))
    }

    pub(super) fn lift_simd_ld_st1_multi(
        &mut self,
        lay: &FrameLayout,
        is_load: bool,
        q: bool,
        nregs: usize,
        rn: Reg,
        post_idx: bool,
        rm: u8,
        vt: u8,
    ) -> Result<()> {
        if !(1..=4).contains(&nregs) {
            bail!("unsupported simdLdSt1Multi nregs={}", nregs);
        }
        let elem_bytes = if q { 16 } else { 8 };
        let total = nregs * elem_bytes;
        let (addr_id, wb) = self.lift_simd_mem_addr(lay, rn, post_idx, rm, total)?;
        if is_load {
            let d_addr = to_db(self.next_id, addr_id);
            let base_id = self.push_multi_op(
                Op::LoadVecN {
                    q,
                    n: nregs,
                    addr: d_addr,
                },
                nregs,
            );
            if let Some((wb_reg, wb_id)) = wb {
                self.write_gpr(wb_reg, SymVal::Ssa(wb_id, IrTy::I64))?;
            }
            for k in 0..nregs {
                self.write_vreg((vt + k as u8) & 31, base_id + k)?;
            }
        } else {
            let mut v_ids = Vec::with_capacity(nregs);
            for k in 0..nregs {
                v_ids.push(self.read_vreg((vt + k as u8) & 31)?);
            }
            let d_addr = to_db(self.next_id, addr_id);
            let d_vals = v_ids
                .into_iter()
                .map(|id| to_db(self.next_id, id))
                .collect();
            self.push_effect(Op::StoreVecN {
                q,
                addr: d_addr,
                vals: d_vals,
            });
            if let Some((wb_reg, wb_id)) = wb {
                self.write_gpr(wb_reg, SymVal::Ssa(wb_id, IrTy::I64))?;
            }
        }
        Ok(())
    }

    pub(super) fn lift_simd_ld_st_multi(
        &mut self,
        lay: &FrameLayout,
        is_load: bool,
        q: bool,
        size: u8,
        selem: usize,
        rn: Reg,
        post_idx: bool,
        rm: u8,
        vt: u8,
    ) -> Result<()> {
        if (size == 3 && !q) || !(2..=4).contains(&selem) {
            bail!("unsupported simdLdStMulti size={} selem={}", size, selem);
        }
        let elem_bytes = if q { 16 } else { 8 };
        let total = selem * elem_bytes;
        let (addr_id, wb) = self.lift_simd_mem_addr(lay, rn, post_idx, rm, total)?;
        if is_load {
            let d_addr = to_db(self.next_id, addr_id);
            let base_id = self.push_multi_op(
                Op::LoadVecN {
                    q,
                    n: selem,
                    addr: d_addr,
                },
                selem,
            );
            let raw_ids: Vec<usize> = (0..selem).map(|k| base_id + k).collect();
            let mut out_ids = Vec::with_capacity(selem);
            for s_idx in 0..selem {
                out_ids.push(self.emit_many(
                    PureOp::SimdDeinterleave {
                        q,
                        size,
                        selem,
                        s_idx,
                    },
                    &raw_ids,
                ));
            }
            if let Some((wb_reg, wb_id)) = wb {
                self.write_gpr(wb_reg, SymVal::Ssa(wb_id, IrTy::I64))?;
            }
            for (s_idx, out_id) in out_ids.into_iter().enumerate() {
                self.write_vreg((vt + s_idx as u8) & 31, out_id)?;
            }
        } else {
            let mut v_ids = Vec::with_capacity(selem);
            for s_idx in 0..selem {
                v_ids.push(self.read_vreg((vt + s_idx as u8) & 31)?);
            }
            let mut chunk_ids = Vec::with_capacity(selem);
            for k in 0..selem {
                chunk_ids.push(self.emit_many(
                    PureOp::SimdInterleave { q, size, selem, k },
                    &v_ids,
                ));
            }
            let d_addr = to_db(self.next_id, addr_id);
            let d_vals = chunk_ids
                .into_iter()
                .map(|id| to_db(self.next_id, id))
                .collect();
            self.push_effect(Op::StoreVecN {
                q,
                addr: d_addr,
                vals: d_vals,
            });
            if let Some((wb_reg, wb_id)) = wb {
                self.write_gpr(wb_reg, SymVal::Ssa(wb_id, IrTy::I64))?;
            }
        }
        Ok(())
    }

    pub(super) fn lift_simd_ld1r(
        &mut self,
        lay: &FrameLayout,
        q: bool,
        size: u8,
        rn: Reg,
        post_idx: bool,
        rm: u8,
        vt: u8,
    ) -> Result<()> {
        let msz = MemWidth::from_bits(size);
        let (addr_id, wb) = self.lift_simd_mem_addr(lay, rn, post_idx, rm, msz.bytes())?;
        let d_addr = to_db(self.next_id, addr_id);
        let elem = self.push_op(Op::Load {
            width: msz,
            signed: false,
            out64: true,
            addr: d_addr,
        });
        let res = self.emit1(PureOp::SimdReplicate { q, w: msz }, elem);
        if let Some((wb_reg, wb_id)) = wb {
            self.write_gpr(wb_reg, SymVal::Ssa(wb_id, IrTy::I64))?;
        }
        self.write_vreg(vt, res)
    }

    pub(super) fn lift_simd_ld4r(
        &mut self,
        lay: &FrameLayout,
        q: bool,
        size: u8,
        rn: Reg,
        post_idx: bool,
        rm: u8,
        vt: u8,
    ) -> Result<()> {
        let msz = MemWidth::from_bits(size);
        let total = 4 * msz.bytes();
        let (addr_id, wb) = self.lift_simd_mem_addr(lay, rn, post_idx, rm, total)?;
        let d_addr = to_db(self.next_id, addr_id);
        let raw_ids: Vec<usize> = match size {
            0 => vec![self.push_op(Op::Load {
                width: MemWidth::W32,
                signed: false,
                out64: false,
                addr: d_addr,
            })],
            1 => vec![self.push_op(Op::Load {
                width: MemWidth::X64,
                signed: false,
                out64: true,
                addr: d_addr,
            })],
            2 => vec![self.push_op(Op::LoadQ { addr: d_addr })],
            _ => {
                let (r0, r1) = self.push_pair_op(Op::LoadPairQ { addr: d_addr });
                vec![r0, r1]
            }
        };
        let mut out_ids = Vec::with_capacity(4);
        for s in 0..4 {
            out_ids.push(self.emit_many(PureOp::SimdLd4rLane { q, size, s }, &raw_ids));
        }
        if let Some((wb_reg, wb_id)) = wb {
            self.write_gpr(wb_reg, SymVal::Ssa(wb_id, IrTy::I64))?;
        }
        for (s, out_id) in out_ids.into_iter().enumerate() {
            self.write_vreg((vt + s as u8) & 31, out_id)?;
        }
        Ok(())
    }

    pub(super) fn lift_simd_ld_st1_single(
        &mut self,
        lay: &FrameLayout,
        is_load: bool,
        q: bool,
        post_idx: bool,
        rm: u8,
        opcode: u8,
        s_bit: bool,
        size: u8,
        rn: Reg,
        vt: u8,
    ) -> Result<()> {
        let Some((msz, idx)) = simd_ld_st1_single_info(q, opcode, s_bit, size) else {
            bail!("unsupported simdLdSt1Single");
        };
        let esize = msz.bytes();
        let (addr_id, wb) = self.lift_simd_mem_addr(lay, rn, post_idx, rm, esize)?;
        if is_load {
            let old_v = self.read_vreg(vt)?;
            let d_addr = to_db(self.next_id, addr_id);
            let elem = self.push_op(Op::Load {
                width: msz,
                signed: false,
                out64: true,
                addr: d_addr,
            });
            let res = self.emit2(PureOp::SimdSetLane { esize, idx }, old_v, elem);
            if let Some((wb_reg, wb_id)) = wb {
                self.write_gpr(wb_reg, SymVal::Ssa(wb_id, IrTy::I64))?;
            }
            self.write_vreg(vt, res)
        } else {
            let v = self.read_vreg(vt)?;
            let elem = self.emit1(PureOp::SimdGetLane { esize, idx }, v);
            let d_addr = to_db(self.next_id, addr_id);
            let d_val = to_db(self.next_id, elem);
            self.push_effect(Op::Store {
                width: msz,
                addr: d_addr,
                val: d_val,
            });
            if let Some((wb_reg, wb_id)) = wb {
                self.write_gpr(wb_reg, SymVal::Ssa(wb_id, IrTy::I64))?;
            }
            Ok(())
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn lift_simd_ld_st_single(
        &mut self,
        lay: &FrameLayout,
        is_load: bool,
        q: bool,
        post_idx: bool,
        selem: usize,
        rm: u8,
        scale: u8,
        s_bit: bool,
        size: u8,
        rn: Reg,
        vt: u8,
    ) -> Result<()> {
        if !(selem == 2 || selem == 4) {
            bail!("unsupported simdLdStSingle selem={}", selem);
        }
        let Some((msz, idx)) = simd_ld_st_single_info(q, scale, s_bit, size) else {
            bail!("unsupported simdLdStSingle");
        };
        let total = selem * msz.bytes();
        let (addr_id, wb) = self.lift_simd_mem_addr(lay, rn, post_idx, rm, total)?;
        if is_load {
            if selem == 2 {
                let old0 = self.read_vreg(vt)?;
                let old1 = self.read_vreg((vt + 1) & 31)?;
                let d_addr = to_db(self.next_id, addr_id);
                let load_op = match msz {
                    MemWidth::B8 => Op::Load {
                        width: MemWidth::H16,
                        signed: false,
                        out64: false,
                        addr: d_addr,
                    },
                    MemWidth::H16 => Op::Load {
                        width: MemWidth::W32,
                        signed: false,
                        out64: false,
                        addr: d_addr,
                    },
                    MemWidth::W32 => Op::Load {
                        width: MemWidth::X64,
                        signed: false,
                        out64: true,
                        addr: d_addr,
                    },
                    MemWidth::X64 => Op::LoadQ { addr: d_addr },
                };
                let raw = self.push_op(load_op);
                let r0 = self.emit2(
                    PureOp::SimdSetLaneFromChunk { w: msz, idx, s: 0 },
                    old0,
                    raw,
                );
                let r1 = self.emit2(
                    PureOp::SimdSetLaneFromChunk { w: msz, idx, s: 1 },
                    old1,
                    raw,
                );
                if let Some((wb_reg, wb_id)) = wb {
                    self.write_gpr(wb_reg, SymVal::Ssa(wb_id, IrTy::I64))?;
                }
                self.write_vreg(vt, r0)?;
                self.write_vreg((vt + 1) & 31, r1)
            } else {
                let old0 = self.read_vreg(vt)?;
                let old1 = self.read_vreg((vt + 1) & 31)?;
                let old2 = self.read_vreg((vt + 2) & 31)?;
                let old3 = self.read_vreg((vt + 3) & 31)?;
                let d_addr = to_db(self.next_id, addr_id);
                let (r0, r1, r2, r3) = if msz == MemWidth::X64 {
                    let (raw0, raw1) = self.push_pair_op(Op::LoadPairQ { addr: d_addr });
                    let r0 = self.emit2(
                        PureOp::SimdSetLaneFromChunk {
                            w: MemWidth::X64,
                            idx,
                            s: 0,
                        },
                        old0,
                        raw0,
                    );
                    let r1 = self.emit2(
                        PureOp::SimdSetLaneFromChunk {
                            w: MemWidth::X64,
                            idx,
                            s: 1,
                        },
                        old1,
                        raw0,
                    );
                    let r2 = self.emit2(
                        PureOp::SimdSetLaneFromChunk {
                            w: MemWidth::X64,
                            idx,
                            s: 0,
                        },
                        old2,
                        raw1,
                    );
                    let r3 = self.emit2(
                        PureOp::SimdSetLaneFromChunk {
                            w: MemWidth::X64,
                            idx,
                            s: 1,
                        },
                        old3,
                        raw1,
                    );
                    (r0, r1, r2, r3)
                } else {
                    let load_op = match msz {
                        MemWidth::B8 => Op::Load {
                            width: MemWidth::W32,
                            signed: false,
                            out64: false,
                            addr: d_addr,
                        },
                        MemWidth::H16 => Op::Load {
                            width: MemWidth::X64,
                            signed: false,
                            out64: true,
                            addr: d_addr,
                        },
                        _ => Op::LoadQ { addr: d_addr },
                    };
                    let raw = self.push_op(load_op);
                    let r0 = self.emit2(
                        PureOp::SimdSetLaneFromChunk { w: msz, idx, s: 0 },
                        old0,
                        raw,
                    );
                    let r1 = self.emit2(
                        PureOp::SimdSetLaneFromChunk { w: msz, idx, s: 1 },
                        old1,
                        raw,
                    );
                    let r2 = self.emit2(
                        PureOp::SimdSetLaneFromChunk { w: msz, idx, s: 2 },
                        old2,
                        raw,
                    );
                    let r3 = self.emit2(
                        PureOp::SimdSetLaneFromChunk { w: msz, idx, s: 3 },
                        old3,
                        raw,
                    );
                    (r0, r1, r2, r3)
                };
                if let Some((wb_reg, wb_id)) = wb {
                    self.write_gpr(wb_reg, SymVal::Ssa(wb_id, IrTy::I64))?;
                }
                self.write_vreg(vt, r0)?;
                self.write_vreg((vt + 1) & 31, r1)?;
                self.write_vreg((vt + 2) & 31, r2)?;
                self.write_vreg((vt + 3) & 31, r3)
            }
        } else if selem == 2 {
            let v0 = self.read_vreg(vt)?;
            let v1 = self.read_vreg((vt + 1) & 31)?;
            let val = self.emit_many(PureOp::SimdPackSingle { w: msz, idx }, &[v0, v1]);
            let d_addr = to_db(self.next_id, addr_id);
            let d_val = to_db(self.next_id, val);
            let store_op = match msz {
                MemWidth::B8 => Op::Store {
                    width: MemWidth::H16,
                    addr: d_addr,
                    val: d_val,
                },
                MemWidth::H16 => Op::Store {
                    width: MemWidth::W32,
                    addr: d_addr,
                    val: d_val,
                },
                MemWidth::W32 => Op::Store {
                    width: MemWidth::X64,
                    addr: d_addr,
                    val: d_val,
                },
                MemWidth::X64 => Op::StoreQ {
                    addr: d_addr,
                    val: d_val,
                },
            };
            self.push_effect(store_op);
            if let Some((wb_reg, wb_id)) = wb {
                self.write_gpr(wb_reg, SymVal::Ssa(wb_id, IrTy::I64))?;
            }
            Ok(())
        } else {
            let v0 = self.read_vreg(vt)?;
            let v1 = self.read_vreg((vt + 1) & 31)?;
            let v2 = self.read_vreg((vt + 2) & 31)?;
            let v3 = self.read_vreg((vt + 3) & 31)?;
            if msz == MemWidth::X64 {
                let c0 = self.emit_many(
                    PureOp::SimdPackSingle {
                        w: MemWidth::X64,
                        idx,
                    },
                    &[v0, v1],
                );
                let c1 = self.emit_many(
                    PureOp::SimdPackSingle {
                        w: MemWidth::X64,
                        idx,
                    },
                    &[v2, v3],
                );
                let d_addr = to_db(self.next_id, addr_id);
                let d_c0 = to_db(self.next_id, c0);
                let d_c1 = to_db(self.next_id, c1);
                self.push_effect(Op::StorePairQ {
                    addr: d_addr,
                    val1: d_c0,
                    val2: d_c1,
                });
            } else {
                let val = self.emit_many(
                    PureOp::SimdPackSingle { w: msz, idx },
                    &[v0, v1, v2, v3],
                );
                let d_addr = to_db(self.next_id, addr_id);
                let d_val = to_db(self.next_id, val);
                let store_op = match msz {
                    MemWidth::B8 => Op::Store {
                        width: MemWidth::W32,
                        addr: d_addr,
                        val: d_val,
                    },
                    MemWidth::H16 => Op::Store {
                        width: MemWidth::X64,
                        addr: d_addr,
                        val: d_val,
                    },
                    _ => Op::StoreQ {
                        addr: d_addr,
                        val: d_val,
                    },
                };
                self.push_effect(store_op);
            }
            if let Some((wb_reg, wb_id)) = wb {
                self.write_gpr(wb_reg, SymVal::Ssa(wb_id, IrTy::I64))?;
            }
            Ok(())
        }
    }
}
