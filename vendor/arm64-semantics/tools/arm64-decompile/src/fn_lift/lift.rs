// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Full-function IR lifter (`lift_fn`): instruction dispatch, relocations, jump-argument
//! materialization, block initialization, and terminator lifting.

use super::mach_cfg::{branch_target, ldst_reloc_matches_width};
use super::state::{FnLiftState, to_db, ty_of_width};
use super::{
    CalleeReg, FnBlockInHint, FnHints, FnMachCfg, FnMachInst, FrameLayout, Loc, RelocExpect,
    SymVal,
};
use crate::atoms::RelocKind;
use crate::cfg::IrTy;
use crate::decode::{AddrMode, Instr, MemWidth, Reg, RegWidth, SimdMemSize};
use crate::lift::{BasicBlock, Cond, IrFn, Op, ParamTy, PureOp, Term};
use anyhow::{Result, bail};

impl FnLiftState {
    fn lift_stack_probe_step(&mut self, lay: &FrameLayout, probe_off: i64) -> Result<()> {
        let frame_neg = -(lay.frame_size as i64);
        if probe_off < frame_neg || probe_off > 0 || probe_off % 16 != 0 {
            bail!(
                "stackProbeLoop probeOff {} out of frame [{}..0] or misaligned",
                probe_off,
                frame_neg
            );
        }
        self.sp_off = probe_off;
        if let Some(slot_id) = self.resolve_direct_slot(lay, Reg::Sp, 0, 8) {
            self.set_loc(Loc::Slot(slot_id), None)?;
        } else {
            let rel_off = (lay.frame_size as i64 + probe_off) as usize;
            if !lay.is_in_pad(rel_off, 8) {
                let addr_id = self.materialize_entry_sp(lay, probe_off)?;
                let zero_id = self.emit0(PureOp::Const64(0));
                let addr_db = to_db(self.next_id, addr_id);
                let zero_db = to_db(self.next_id, zero_id);
                self.push_effect(Op::Store {
                    width: MemWidth::X64,
                    addr: addr_db,
                    val: zero_db,
                });
            }
        }
        Ok(())
    }

    fn lift_stack_probe_loop(
        &mut self,
        lay: &FrameLayout,
        lim_reg: u8,
        step_pages: u16,
    ) -> Result<()> {
        if lim_reg >= 31 || step_pages == 0 {
            bail!(
                "invalid stackProbeLoop parameters lim_reg={} step_pages={}",
                lim_reg,
                step_pages
            );
        }
        let Some(SymVal::EntrySp(lim_off)) = self.gpr[lim_reg as usize].clone() else {
            bail!(
                "stackProbeLoop limit register x{} is not symbolic entrySp",
                lim_reg
            );
        };
        let step_bytes = (step_pages as i64) * 4096;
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
            let next_off = self.sp_off - step_bytes;
            self.lift_stack_probe_step(lay, next_off)?;
        }
        self.flags = None;
        Ok(())
    }

    fn lift_inst(&mut self, lay: &FrameLayout, mi: &FnMachInst) -> Result<()> {
        match &mi.reloc {
            RelocExpect::Call26 {
                sym_id,
                arg_count,
                ret_count,
                preserve_d_mask,
                varg_count,
                vret_count,
                ..
            }
            | RelocExpect::Call26Sret {
                sym_id,
                arg_count,
                ret_count,
                preserve_d_mask,
                varg_count,
                vret_count,
                ..
            }
            | RelocExpect::SelfCall {
                sym_id,
                arg_count,
                ret_count,
                preserve_d_mask,
                varg_count,
                vret_count,
                ..
            } => {
                let is_sret = matches!(
                    mi.reloc,
                    RelocExpect::Call26Sret { .. } | RelocExpect::SelfCall { is_sret: true, .. }
                );
                if self.sp_off != -(lay.frame_size as i64) {
                    bail!(
                        "call26 requires full frame allocated (spOff {} != -{})",
                        self.sp_off,
                        lay.frame_size
                    );
                }
                if *varg_count > 8 || *vret_count > 8 {
                    bail!(
                        "call26 FP/SIMD counts out of range (vargs={}, vrets={})",
                        varg_count,
                        vret_count
                    );
                }
                let mut arg_ids =
                    Vec::with_capacity(*arg_count + *varg_count + usize::from(is_sret));
                if is_sret {
                    arg_ids.push(self.read_reg64(lay, Reg::Gpr(8))?);
                }
                for i in 0..*arg_count {
                    arg_ids.push(self.read_reg64_or_undef(lay, Reg::Gpr(i as u8))?);
                }
                for i in 0..*varg_count {
                    arg_ids.push(self.read_vreg_or_undef(i as u8)?);
                }
                let arg_dbs: Vec<usize> = arg_ids
                    .into_iter()
                    .map(|id| to_db(self.next_id, id))
                    .collect();
                let ret_base = self.push_call(*sym_id, arg_dbs, *ret_count, *vret_count);
                self.clobber_for_call(*preserve_d_mask);
                match *ret_count {
                    0 => {}
                    1 => self.write_gpr(Reg::Gpr(0), SymVal::Ssa(ret_base, IrTy::I64))?,
                    2 => {
                        self.write_gpr(Reg::Gpr(0), SymVal::Ssa(ret_base, IrTy::I64))?;
                        self.write_gpr(Reg::Gpr(1), SymVal::Ssa(ret_base + 1, IrTy::I64))?;
                    }
                    n => bail!("unsupported ret_count {}", n),
                }
                for j in 0..*vret_count {
                    self.write_vreg(j as u8, ret_base + *ret_count + j)?;
                }
                Ok(())
            }
            RelocExpect::AdrpAdd {
                sym_id,
                addend,
                rd,
                ..
            } => {
                let id = self.emit0(PureOp::SymAddr(*sym_id, *addend));
                self.write_gpr(Reg::Gpr(*rd), SymVal::Ssa(id, IrTy::I64))
            }
            RelocExpect::GotPair { sym_id, rd, .. } => {
                let id = self.emit0(PureOp::SymAddr(*sym_id, 0));
                self.write_gpr(Reg::Gpr(*rd), SymVal::Ssa(id, IrTy::I64))
            }
            RelocExpect::AdrpPage {
                sym_id,
                target,
                addend,
                rd,
            } => self.write_gpr(
                *rd,
                SymVal::SymPage {
                    sym_id: *sym_id,
                    target: target.clone(),
                    addend: *addend,
                },
            ),
            RelocExpect::AdrGotPage { sym_id, target, rd } => self.write_gpr(
                *rd,
                SymVal::GotPage {
                    sym_id: *sym_id,
                    target: target.clone(),
                },
            ),
            RelocExpect::AddLo12 {
                sym_id,
                target,
                addend,
                rd,
                rn,
            } => {
                let expected = SymVal::SymPage {
                    sym_id: *sym_id,
                    target: target.clone(),
                    addend: *addend,
                };
                if self.read_reg_sym(*rn).as_ref() != Some(&expected) {
                    bail!(
                        "addLo12 base {:?} mismatch: expected {:?}, got {:?}",
                        rn,
                        expected,
                        self.read_reg_sym(*rn)
                    );
                }
                let val_id = self.emit0(PureOp::SymAddr(*sym_id, *addend));
                self.write_gpr(*rd, SymVal::Ssa(val_id, IrTy::I64))
            }
            RelocExpect::Ld64GotLo12 {
                sym_id,
                target,
                rt,
                rn,
            } => {
                let expected = SymVal::GotPage {
                    sym_id: *sym_id,
                    target: target.clone(),
                };
                if self.read_reg_sym(*rn).as_ref() != Some(&expected) {
                    bail!(
                        "ld64GotLo12 base {:?} mismatch: expected {:?}, got {:?}",
                        rn,
                        expected,
                        self.read_reg_sym(*rn)
                    );
                }
                let val_id = self.emit0(PureOp::SymAddr(*sym_id, 0));
                self.write_gpr(*rt, SymVal::Ssa(val_id, IrTy::I64))
            }
            RelocExpect::LdstLo12 {
                sym_id,
                target,
                addend,
                kind,
            } => {
                let expected = SymVal::SymPage {
                    sym_id: *sym_id,
                    target: target.clone(),
                    addend: *addend,
                };
                match mi.inst {
                    Instr::Ldr {
                        rw,
                        mw,
                        signed,
                        rt,
                        addr: AddrMode::Offset(rn, 0),
                    } => {
                        if !ldst_reloc_matches_width(kind, mw) {
                            bail!("ldstLo12 kind {:?} mismatches LDR width {:?}", kind, mw);
                        }
                        if self.read_reg_sym(rn).as_ref() != Some(&expected) {
                            bail!(
                                "ldstLo12 LDR base {:?} mismatch: expected {:?}, got {:?}",
                                rn,
                                expected,
                                self.read_reg_sym(rn)
                            );
                        }
                        let addr_id = self.emit0(PureOp::SymAddr(*sym_id, *addend));
                        let out64 = matches!(rw, RegWidth::W64);
                        let d_addr = to_db(self.next_id, addr_id);
                        let val_id = self.push_op(Op::Load {
                            width: mw,
                            signed,
                            out64,
                            addr: d_addr,
                        });
                        self.write_gpr(rt, SymVal::Ssa(val_id, ty_of_width(rw)))
                    }
                    Instr::Str {
                        mw,
                        rt,
                        addr: AddrMode::Offset(rn, 0),
                    } => {
                        if !ldst_reloc_matches_width(kind, mw) {
                            bail!("ldstLo12 kind {:?} mismatches STR width {:?}", kind, mw);
                        }
                        if self.read_reg_sym(rn).as_ref() != Some(&expected) {
                            bail!(
                                "ldstLo12 STR base {:?} mismatch: expected {:?}, got {:?}",
                                rn,
                                expected,
                                self.read_reg_sym(rn)
                            );
                        }
                        let addr_id = self.emit0(PureOp::SymAddr(*sym_id, *addend));
                        let val_id = match mw {
                            MemWidth::X64 => self.read_reg64(lay, rt)?,
                            _ => self.read_reg32(rt)?,
                        };
                        let d_addr = to_db(self.next_id, addr_id);
                        let d_val = to_db(self.next_id, val_id);
                        self.push_effect(Op::Store {
                            width: mw,
                            addr: d_addr,
                            val: d_val,
                        });
                        Ok(())
                    }
                    Instr::LdrSimd {
                        sz: sz @ (SimdMemSize::Q128 | SimdMemSize::D64),
                        vt,
                        addr: AddrMode::Offset(rn, 0),
                    } => {
                        let expected_kind = match sz {
                            SimdMemSize::Q128 => RelocKind::Ldst128Lo12,
                            SimdMemSize::D64 => RelocKind::Ldst64Lo12,
                            _ => unreachable!(),
                        };
                        if *kind != expected_kind {
                            bail!("ldstLo12 kind {:?} mismatches LDR {:?}", kind, sz);
                        }
                        if self.read_reg_sym(rn).as_ref() != Some(&expected) {
                            bail!(
                                "ldstLo12 LDR {:?} base {:?} mismatch: expected {:?}, got {:?}",
                                sz,
                                rn,
                                expected,
                                self.read_reg_sym(rn)
                            );
                        }
                        let addr_id = self.emit0(PureOp::SymAddr(*sym_id, *addend));
                        let d_addr = to_db(self.next_id, addr_id);
                        let val_id = match sz {
                            SimdMemSize::Q128 => self.push_op(Op::LoadQ { addr: d_addr }),
                            SimdMemSize::D64 => self.push_op(Op::LoadD { addr: d_addr }),
                            _ => unreachable!(),
                        };
                        self.write_vreg(vt, val_id)
                    }
                    Instr::StrSimd {
                        sz: sz @ (SimdMemSize::Q128 | SimdMemSize::D64),
                        vt,
                        addr: AddrMode::Offset(rn, 0),
                    } => {
                        let expected_kind = match sz {
                            SimdMemSize::Q128 => RelocKind::Ldst128Lo12,
                            SimdMemSize::D64 => RelocKind::Ldst64Lo12,
                            _ => unreachable!(),
                        };
                        if *kind != expected_kind {
                            bail!("ldstLo12 kind {:?} mismatches STR {:?}", kind, sz);
                        }
                        if self.read_reg_sym(rn).as_ref() != Some(&expected) {
                            bail!(
                                "ldstLo12 STR {:?} base {:?} mismatch: expected {:?}, got {:?}",
                                sz,
                                rn,
                                expected,
                                self.read_reg_sym(rn)
                            );
                        }
                        let addr_id = self.emit0(PureOp::SymAddr(*sym_id, *addend));
                        let val_id = self.read_vreg(vt)?;
                        let d_addr = to_db(self.next_id, addr_id);
                        let d_val = to_db(self.next_id, val_id);
                        match sz {
                            SimdMemSize::Q128 => self.push_effect(Op::StoreQ {
                                addr: d_addr,
                                val: d_val,
                            }),
                            SimdMemSize::D64 => self.push_effect(Op::StoreD {
                                addr: d_addr,
                                val: d_val,
                            }),
                            _ => unreachable!(),
                        }
                        Ok(())
                    }
                    other => bail!("ldstLo12 reloc on unsupported instruction {:?}", other),
                }
            }
            RelocExpect::Blr {
                arg_count,
                ret_count,
                preserve_d_mask,
                is_sret,
                varg_count,
                vret_count,
            } => {
                let Instr::Blr(rn) = mi.inst else {
                    bail!("blr reloc on non-BLR instruction {:?}", mi.inst);
                };
                if self.sp_off != -(lay.frame_size as i64) {
                    bail!(
                        "blr requires full frame allocated (spOff {} != -{})",
                        self.sp_off,
                        lay.frame_size
                    );
                }
                if *varg_count > 8 || *vret_count > 8 {
                    bail!(
                        "blr FP/SIMD counts out of range (vargs={}, vrets={})",
                        varg_count,
                        vret_count
                    );
                }
                let target_id = self.read_reg64(lay, rn)?;
                let mut arg_ids =
                    Vec::with_capacity(*arg_count + *varg_count + usize::from(*is_sret));
                if *is_sret {
                    arg_ids.push(self.read_reg64(lay, Reg::Gpr(8))?);
                }
                for i in 0..*arg_count {
                    arg_ids.push(self.read_reg64_or_undef(lay, Reg::Gpr(i as u8))?);
                }
                for i in 0..*varg_count {
                    arg_ids.push(self.read_vreg_or_undef(i as u8)?);
                }
                let db_target = to_db(self.next_id, target_id);
                let db_args: Vec<usize> = arg_ids
                    .into_iter()
                    .map(|id| to_db(self.next_id, id))
                    .collect();
                let ret_base = self.push_call_indirect(
                    db_target,
                    db_args,
                    *ret_count,
                    *is_sret,
                    *varg_count,
                    *vret_count,
                );
                self.clobber_for_call(*preserve_d_mask);
                match *ret_count {
                    0 => {}
                    1 => self.write_gpr(Reg::Gpr(0), SymVal::Ssa(ret_base, IrTy::I64))?,
                    2 => {
                        self.write_gpr(Reg::Gpr(0), SymVal::Ssa(ret_base, IrTy::I64))?;
                        self.write_gpr(Reg::Gpr(1), SymVal::Ssa(ret_base + 1, IrTy::I64))?;
                    }
                    n => bail!("unsupported ret_count {}", n),
                }
                for j in 0..*vret_count {
                    self.write_vreg(j as u8, ret_base + *ret_count + j)?;
                }
                Ok(())
            }
            RelocExpect::Jump26 { .. }
            | RelocExpect::Jump26Sret { .. }
            | RelocExpect::SelfTailCall { .. } => {
                bail!("jump26/selfTailCall is only allowed as a block terminator")
            }
            RelocExpect::TailBr { .. } => {
                bail!("tailBr is only allowed as a block terminator")
            }
            RelocExpect::AdrAnchor { anchor_off } => {
                let Instr::Adr {
                    is_page: false, rd, ..
                } = mi.inst
                else {
                    bail!("adrAnchor reloc on non-ADR instruction {:?}", mi.inst);
                };
                self.write_gpr(
                    rd,
                    SymVal::CodeAnchor {
                        anchor_off: *anchor_off,
                    },
                )
            }
            RelocExpect::JumpTable { .. } => {
                bail!("jumpTable is only allowed as a block terminator")
            }
            RelocExpect::StackProbeLoop {
                lim_reg,
                step_pages,
                ..
            } => self.lift_stack_probe_loop(lay, *lim_reg, *step_pages),
            RelocExpect::None => match mi.inst {
                Instr::Nop
                | Instr::Prfm { .. }
                | Instr::PrfmLit { .. }
                | Instr::Hint { .. }
                | Instr::Barrier { .. } => Ok(()),
                Instr::LdarStlr {
                    sz,
                    is_load,
                    rn,
                    rt,
                } => self.lift_ldar_stlr(lay, sz, is_load, rn, rt),
                Instr::Ldapr { sz, rn, rt } | Instr::Ldxr { sz, rn, rt, .. } => {
                    self.lift_ldar_stlr(lay, sz, true, rn, rt)
                }
                Instr::Stxr { sz, rs, rn, rt, .. } => self.lift_stxr(lay, sz, rs, rn, rt),
                Instr::AtomicRmw {
                    op,
                    sz,
                    rs,
                    rn,
                    rt,
                    ..
                } => self.lift_atomic_rmw(lay, op, sz, rs, rn, rt),
                Instr::Cas { sz, rs, rn, rt, .. } => self.lift_cas(lay, sz, rs, rn, rt),
                Instr::MoveWide {
                    w,
                    op,
                    rd,
                    imm16,
                    hw,
                } => self.lift_move_wide(lay, w, op, rd, imm16, hw),
                Instr::AddSubImm {
                    w,
                    op,
                    rd,
                    rn,
                    imm12,
                    shift12,
                } => self.lift_add_sub_imm(lay, w, op, rd, rn, imm12, shift12),
                Instr::AddSubShift {
                    w,
                    op,
                    rd,
                    rn,
                    rm,
                    sh,
                    amt,
                } => self.lift_add_sub_shift(lay, w, op, rd, rn, rm, sh, amt),
                Instr::AddSubExt {
                    w,
                    op,
                    set_flags: _,
                    rd,
                    rn,
                    rm,
                    ext,
                    shift,
                } => self.lift_add_sub_ext(lay, w, op, rd, rn, rm, ext, shift),
                Instr::AddSubCarry { w, op, rd, rn, rm } => {
                    self.lift_add_sub_carry(lay, w, op, rd, rn, rm)
                }
                Instr::LogicalImm { w, op, rd, rn, mask } => {
                    self.lift_logical_imm(lay, w, op, rd, rn, mask)
                }
                Instr::LogicalShift {
                    w,
                    op,
                    rd,
                    rn,
                    rm,
                    sh,
                    amt,
                } => self.lift_logical_shift(lay, w, op, rd, rn, rm, sh, amt),
                Instr::CondSelect {
                    w,
                    op,
                    rd,
                    rn,
                    rm,
                    cond,
                } => self.lift_cond_select(lay, w, op, rd, rn, rm, cond),
                Instr::CondCompareReg {
                    w,
                    is_sub,
                    rn,
                    rm,
                    nzcv,
                    cond,
                } => self.lift_cond_compare_reg(lay, w, is_sub, rn, rm, nzcv, cond),
                Instr::CondCompareImm {
                    w,
                    is_sub,
                    rn,
                    imm5,
                    nzcv,
                    cond,
                } => self.lift_cond_compare_imm(lay, w, is_sub, rn, imm5, nzcv, cond),
                Instr::Ldr {
                    rw,
                    mw,
                    signed,
                    rt,
                    addr,
                } => self.lift_ldr(lay, rw, mw, signed, rt, addr),
                Instr::Str { mw, rt, addr } => self.lift_str(lay, mw, rt, addr),
                Instr::Stp {
                    w: RegWidth::W64,
                    rt1,
                    rt2,
                    addr: AddrMode::Offset(rn, imm),
                } => self.lift_stp_offset(lay, rt1, rt2, rn, imm),
                Instr::Stp {
                    w: RegWidth::W64,
                    rt1,
                    rt2,
                    addr: AddrMode::PreIndex(Reg::Sp, imm),
                } => self.lift_stp_pre_sp(lay, rt1, rt2, imm),
                Instr::Stp {
                    w: RegWidth::W64,
                    rt1,
                    rt2,
                    addr,
                } => self.lift_stp_gen(lay, rt1, rt2, addr),
                Instr::Stp {
                    w: RegWidth::W32,
                    rt1,
                    rt2,
                    addr,
                } => self.lift_stp_w32(lay, rt1, rt2, addr),
                Instr::Ldp {
                    w: RegWidth::W64,
                    signed: false,
                    rt1,
                    rt2,
                    addr: AddrMode::Offset(rn, imm),
                } => self.lift_ldp_w64_offset(lay, rt1, rt2, rn, imm),
                Instr::Ldp {
                    w: RegWidth::W64,
                    signed: false,
                    rt1,
                    rt2,
                    addr: AddrMode::PostIndex(Reg::Sp, imm),
                } => self.lift_ldp_w64_post_sp(lay, rt1, rt2, imm),
                Instr::Ldp {
                    w: RegWidth::W64,
                    signed: false,
                    rt1,
                    rt2,
                    addr,
                } => self.lift_ldp_gen(lay, rt1, rt2, addr),
                Instr::Ldp {
                    w: RegWidth::W64,
                    signed: true,
                    rt1,
                    rt2,
                    addr,
                } => self.lift_ldpsw(lay, rt1, rt2, addr),
                Instr::Ldp {
                    w: RegWidth::W32,
                    signed: false,
                    rt1,
                    rt2,
                    addr,
                } => self.lift_ldp_w32(lay, rt1, rt2, addr),
                Instr::DataProc1 { w, op, rd, rn } => self.lift_data_proc1(lay, w, op, rd, rn),
                Instr::DataProc2 { w, op, rd, rn, rm } => {
                    self.lift_data_proc2(lay, w, op, rd, rn, rm)
                }
                Instr::DataProc3 {
                    w,
                    op,
                    rd,
                    rn,
                    rm,
                    ra,
                } => self.lift_data_proc3(lay, w, op, rd, rn, rm, ra),
                Instr::Bitfield {
                    w,
                    op,
                    rd,
                    rn,
                    immr,
                    imms,
                } => self.lift_bitfield(lay, w, op, rd, rn, immr, imms),
                Instr::Extr { w, rd, rn, rm, lsb } => self.lift_extr(lay, w, rd, rn, rm, lsb),
                Instr::LdrSimd { sz, vt, addr } => self.lift_ldr_simd(lay, sz, vt, addr),
                Instr::StrSimd { sz, vt, addr } => self.lift_str_simd(lay, sz, vt, addr),
                Instr::LdpSimd { sz, vt1, vt2, addr } => {
                    self.lift_ldp_simd(lay, sz, vt1, vt2, addr)
                }
                Instr::StpSimd { sz, vt1, vt2, addr } => {
                    self.lift_stp_simd(lay, sz, vt1, vt2, addr)
                }
                Instr::St1SinglePost {
                    q,
                    rm,
                    opcode,
                    s_bit,
                    size,
                    rn,
                    vt,
                } => self.lift_simd_ld_st1_single(
                    lay, false, q, true, rm, opcode, s_bit, size, rn, vt,
                ),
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
                } => self.lift_simd_ld_st1_single(
                    lay, is_load, q, post_idx, rm, opcode, s_bit, size, rn, vt,
                ),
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
                } => self.lift_simd_ld_st_single(
                    lay, is_load, q, post_idx, selem, rm, scale, s_bit, size, rn, vt,
                ),
                Instr::SimdLdSt1Multi {
                    is_load,
                    q,
                    size: _,
                    nregs,
                    rn,
                    post_idx,
                    rm,
                    vt,
                } => self.lift_simd_ld_st1_multi(lay, is_load, q, nregs, rn, post_idx, rm, vt),
                Instr::SimdLdStMulti {
                    is_load,
                    q,
                    size,
                    selem,
                    rn,
                    post_idx,
                    rm,
                    vt,
                } => self.lift_simd_ld_st_multi(lay, is_load, q, size, selem, rn, post_idx, rm, vt),
                Instr::SimdLd1r {
                    q,
                    size,
                    rn,
                    post_idx,
                    rm,
                    vt,
                } => self.lift_simd_ld1r(lay, q, size, rn, post_idx, rm, vt),
                Instr::SimdLd4r {
                    q,
                    size,
                    rn,
                    post_idx,
                    rm,
                    vt,
                } => self.lift_simd_ld4r(lay, q, size, rn, post_idx, rm, vt),
                Instr::FmovGprVec {
                    sf,
                    ftype,
                    rmode,
                    opcode,
                    rn,
                    rd,
                } => self.lift_fmov_gpr_vec(lay, sf, ftype, rmode, opcode, rn, rd),
                Instr::SimdImmShift {
                    q,
                    op,
                    immh,
                    immb,
                    opcode,
                    rn,
                    rd,
                } => self.lift_simd_imm_shift(q, op, immh, immb, opcode, rn, rd),
                Instr::SimdInsDup {
                    q,
                    op,
                    imm5,
                    imm4,
                    rn,
                    rd,
                } => self.lift_simd_ins_dup(lay, q, op, imm5, imm4, rn, rd),
                Instr::SimdThreeSame {
                    q,
                    u,
                    size,
                    rm,
                    opcode,
                    rn,
                    rd,
                } => self.lift_simd_three_same(q, u, size, rm, opcode, rn, rd),
                Instr::SimdTwoRegMisc {
                    q,
                    u,
                    size,
                    opcode,
                    rn,
                    rd,
                } => self.lift_simd_two_reg_misc(q, u, size, opcode, rn, rd),
                Instr::SimdAcrossLanes {
                    q,
                    u,
                    size,
                    opcode,
                    rn,
                    rd,
                } => self.lift_simd_across_lanes(q, u, size, opcode, rn, rd),
                Instr::SimdPermute {
                    q,
                    size,
                    rm,
                    opcode,
                    rn,
                    rd,
                } => self.lift_simd_permute(q, size, rm, opcode, rn, rd),
                Instr::SimdExt {
                    q,
                    rm,
                    imm4,
                    rn,
                    rd,
                } => self.lift_simd_ext(q, rm, imm4, rn, rd),
                Instr::SimdTbl {
                    q,
                    rm,
                    len,
                    is_tbx,
                    rn,
                    rd,
                } => self.lift_simd_tbl(q, rm, len, is_tbx, rn, rd),
                Instr::SimdAddpScalar { rn, rd } => self.lift_simd_addp_scalar(rn, rd),
                Instr::SimdDupScalar { imm5, rn, rd } => self.lift_simd_dup_scalar(imm5, rn, rd),
                Instr::SimdShlScalar { shift, rn, rd } => self.lift_simd_shl_scalar(shift, rn, rd),
                Instr::SimdPmull {
                    q,
                    is64,
                    rm,
                    rn,
                    rd,
                } => self.lift_simd_pmull(q, is64, rm, rn, rd),
                Instr::SimdThreeDiff {
                    q,
                    u,
                    size,
                    rm,
                    opcode,
                    rn,
                    rd,
                } => self.lift_simd_three_diff(q, u, size, rm, opcode, rn, rd),
                other => bail!("unsupported FnMachInst {:?}", other),
            },
        }
    }

    fn lift_jump_args(&mut self, hints: &FnHints, bid: usize) -> Result<Vec<usize>> {
        let bin = hints
            .block_ins
            .get(bid)
            .ok_or_else(|| anyhow::anyhow!("missing FnBlockInHint for block {}", bid))?;
        if self.sp_off != bin.sp_off {
            bail!(
                "edge to block {} spOff mismatch: {} != {}",
                bid,
                self.sp_off,
                bin.sp_off
            );
        }
        if (self.d_saved & bin.d_saved) != bin.d_saved {
            bail!(
                "edge to block {} dSaved mismatch: {:#04x} does not satisfy {:#04x}",
                bid,
                self.d_saved,
                bin.d_saved
            );
        }
        for (loc, sv) in &bin.sym_locs {
            if !sv.is_symbolic() || self.get_loc(*loc).as_ref() != Some(sv) {
                bail!(
                    "edge to block {} symLoc {:?} mismatch: expected {:?}, got {:?}",
                    bid,
                    loc,
                    sv,
                    self.get_loc(*loc)
                );
            }
        }
        let mut ssa_ids = Vec::with_capacity(bin.ssa_locs.len());
        for &(loc, ty) in &bin.ssa_locs {
            let id = match self.get_loc(loc) {
                Some(sv) => match (loc, ty) {
                    (Loc::Slot(_), IrTy::I64) => match sv {
                        SymVal::Ssa(_, IrTy::I32) => bail!(
                            "edge to block {} 64-bit slot {:?} holds i32",
                            bid,
                            loc
                        ),
                        other => self.materialize64(&hints.layout, other)?,
                    },
                    (Loc::Slot(_), IrTy::I32) => match sv {
                        SymVal::Ssa(id, IrTy::I32) => id,
                        other => bail!(
                            "edge to block {} expected i32 for {:?}, got {:?}",
                            bid,
                            loc,
                            other
                        ),
                    },
                    (_, IrTy::I64) => self.materialize64(&hints.layout, sv)?,
                    (_, IrTy::I32) => self.materialize32(sv)?,
                    (_, IrTy::V128) => match sv {
                        SymVal::Ssa(id, IrTy::V128) => id,
                        other => bail!(
                            "edge to block {} expected v128 for {:?}, got {:?}",
                            bid,
                            loc,
                            other
                        ),
                    },
                },
                None => match (loc, ty) {
                    (Loc::Gpr(idx), IrTy::I64) if idx < 31 => self.push_op(Op::Undef64),
                    (Loc::Vreg(_), IrTy::V128) => {
                        let lo = self.push_op(Op::Undef64);
                        let hi = self.push_op(Op::Undef64);
                        let v0 = self.emit1(PureOp::FmovDFrom64, lo);
                        self.emit2(PureOp::FmovHiDFrom64, v0, hi)
                    }
                    _ => bail!("edge to block {} missing SSA loc {:?}", bid, loc),
                },
            };
            ssa_ids.push(id);
        }
        if bin.has_flags {
            let Some(fid) = self.flags else {
                bail!("edge to block {} missing live flags", bid);
            };
            ssa_ids.push(fid);
        }
        Ok(ssa_ids
            .into_iter()
            .map(|id| to_db(self.next_id, id))
            .collect())
    }
}

fn is_standard_ret_regs(ret_regs: &[(Reg, IrTy)]) -> bool {
    matches!(
        ret_regs,
        [] | [(Reg::Gpr(0), IrTy::I64)] | [(Reg::Gpr(0), IrTy::I64), (Reg::Gpr(1), IrTy::I64)]
    )
}

fn find_fn_block_by_off(cfg: &FnMachCfg, off: usize) -> Result<usize> {
    cfg.blocks
        .iter()
        .position(|b| b.start_off == off)
        .ok_or_else(|| anyhow::anyhow!("no block starting at offset +{:#x}", off))
}

fn init_fn_block_state(
    lay: &FrameLayout,
    bin: &FnBlockInHint,
) -> Result<(FnLiftState, Vec<ParamTy>)> {
    let mut st = FnLiftState {
        sp_off: bin.sp_off,
        gpr: std::array::from_fn(|_| None),
        vreg: [None; 32],
        d_saved: bin.d_saved,
        slots: vec![None; lay.num_slots()],
        stack_args: vec![None; lay.num_stack_args()],
        flags: None,
        next_id: 0,
        ops: Vec::new(),
    };
    for (loc, sv) in &bin.sym_locs {
        if !sv.is_symbolic() || st.get_loc(*loc).is_some() {
            bail!("invalid/duplicate symLoc {:?}", loc);
        }
        st.set_loc(*loc, Some(sv.clone()))?;
    }
    let mut params = Vec::new();
    for (id, &(loc, ty)) in bin.ssa_locs.iter().enumerate() {
        if st.get_loc(loc).is_some() {
            bail!("duplicate/overlapping ssaLoc {:?}", loc);
        }
        st.set_loc(loc, Some(SymVal::Ssa(id, ty)))?;
        params.push(match ty {
            IrTy::I32 => ParamTy::I32,
            IrTy::I64 => ParamTy::I64,
            IrTy::V128 => ParamTy::V128,
        });
    }
    let n = bin.ssa_locs.len();
    if bin.has_flags {
        st.flags = Some(n);
        st.next_id = n + 1;
        params.push(ParamTy::Flags);
    } else {
        st.next_id = n;
    }
    Ok((st, params))
}

/// Lift an entire `FnMachCfg` + `FnHints` into `IrFn` (bit-exact mirror of `VDec.Lift.liftFn`).
pub fn lift_fn(cfg: &FnMachCfg, hints: &FnHints) -> Result<IrFn> {
    if hints.block_ins.len() != cfg.blocks.len() {
        bail!("hints.block_ins.len() != cfg.blocks.len()");
    }
    let mut blocks = Vec::with_capacity(cfg.blocks.len());
    for (bid, mb) in cfg.blocks.iter().enumerate() {
        let bin = &hints.block_ins[bid];
        let (mut st, params) = init_fn_block_state(&hints.layout, bin)?;
        if mb.is_unreachable {
            blocks.push(BasicBlock {
                id: bid,
                params,
                ops: Vec::new(),
                term: Term::Unreachable,
            });
            continue;
        }
        for mi in &mb.insts {
            st.lift_inst(&hints.layout, mi)?;
        }
        let term_off = mb.term_off();
        let term = match &mb.term {
            None => {
                let tgt = find_fn_block_by_off(cfg, term_off)?;
                let args = st.lift_jump_args(hints, tgt)?;
                Term::Jump { target: tgt, args }
            }
            Some(mi) => match &mi.reloc {
                RelocExpect::Jump26 {
                    sym_id,
                    target,
                    arg_count,
                    addend,
                    varg_count,
                }
                | RelocExpect::Jump26Sret {
                    sym_id,
                    target,
                    arg_count,
                    addend,
                    varg_count,
                } => {
                    let is_sret = matches!(mi.reloc, RelocExpect::Jump26Sret { .. });
                    let Instr::B(_) = mi.inst else {
                        bail!(
                            "jump26 reloc in block {} on non-B instruction {:?}",
                            bid,
                            mi.inst
                        );
                    };
                    if st.sp_off != 0 {
                        bail!("jump26 in block {} with non-zero spOff {}", bid, st.sp_off);
                    }
                    for c in CalleeReg::ALL {
                        if st.gpr[c.to_idx() as usize] != Some(SymVal::SavedCallee(c)) {
                            bail!(
                                "jump26 in block {}: callee-saved {:?} not restored (got {:?})",
                                bid,
                                c,
                                st.gpr[c.to_idx() as usize]
                            );
                        }
                    }
                    if st.d_saved != 0xff {
                        bail!(
                            "jump26 in block {}: callee-saved d8..d15 not restored (dSaved={:#04x})",
                            bid,
                            st.d_saved
                        );
                    }
                    if *arg_count > 8 || *varg_count > 8 {
                        bail!(
                            "jump26 in block {} out of range (arg_count={}, varg_count={})",
                            bid,
                            arg_count,
                            varg_count
                        );
                    }
                    if !is_standard_ret_regs(&hints.ret_regs) {
                        bail!("jump26 in block {} requires standard ret_regs", bid);
                    }
                    let Some(sig) = cfg.sym_sigs.get(*sym_id) else {
                        bail!("jump26 in block {} missing sym_sigs[{}]", bid, sym_id);
                    };
                    let Some(eff_target) = super::effective_call_target(target, *addend) else {
                        bail!("jump26 in block {}: invalid addend {} for {}", bid, addend, target);
                    };
                    if sig.target != eff_target
                        || sig.arg_count != *arg_count
                        || sig.ret_count != hints.ret_regs.len()
                        || sig.varg_count != *varg_count
                        || sig.vret_count != hints.ret_vregs.len()
                    {
                        bail!(
                            "jump26 in block {}: sym_sigs[{}] = ({}, {}, {}, {}, {}) mismatches ({}, {}, {}, {}, {})",
                            bid,
                            sym_id,
                            sig.target,
                            sig.arg_count,
                            sig.ret_count,
                            sig.varg_count,
                            sig.vret_count,
                            eff_target,
                            arg_count,
                            hints.ret_regs.len(),
                            varg_count,
                            hints.ret_vregs.len()
                        );
                    }
                    let mut arg_ids =
                        Vec::with_capacity(*arg_count + *varg_count + usize::from(is_sret));
                    if is_sret {
                        arg_ids.push(st.read_reg64(&hints.layout, Reg::Gpr(8))?);
                    }
                    for i in 0..*arg_count {
                        arg_ids.push(st.read_reg64_or_undef(&hints.layout, Reg::Gpr(i as u8))?);
                    }
                    for i in 0..*varg_count {
                        arg_ids.push(st.read_vreg_or_undef(i as u8)?);
                    }
                    let db_args = arg_ids
                        .into_iter()
                        .map(|id| to_db(st.next_id, id))
                        .collect();
                    Term::TailCall {
                        sym_id: *sym_id,
                        args: db_args,
                    }
                }
                RelocExpect::SelfTailCall {
                    sym_id,
                    arg_count,
                    is_sret,
                    varg_count,
                } => {
                    let Instr::B(_) = mi.inst else {
                        bail!(
                            "selfTailCall in block {} on non-B instruction {:?}",
                            bid,
                            mi.inst
                        );
                    };
                    if st.sp_off != 0 {
                        bail!(
                            "selfTailCall in block {} with non-zero spOff {}",
                            bid,
                            st.sp_off
                        );
                    }
                    for c in CalleeReg::ALL {
                        if st.gpr[c.to_idx() as usize] != Some(SymVal::SavedCallee(c)) {
                            bail!(
                                "selfTailCall in block {}: callee-saved {:?} not restored (got {:?})",
                                bid,
                                c,
                                st.gpr[c.to_idx() as usize]
                            );
                        }
                    }
                    if st.d_saved != 0xff {
                        bail!(
                            "selfTailCall in block {}: callee-saved d8..d15 not restored (dSaved={:#04x})",
                            bid,
                            st.d_saved
                        );
                    }
                    if *arg_count > 8 || *varg_count > 8 {
                        bail!(
                            "selfTailCall in block {} out of range (arg_count={}, varg_count={})",
                            bid,
                            arg_count,
                            varg_count
                        );
                    }
                    if !is_standard_ret_regs(&hints.ret_regs) {
                        bail!("selfTailCall in block {} requires standard ret_regs", bid);
                    }
                    let Some(sig) = cfg.sym_sigs.get(*sym_id) else {
                        bail!("selfTailCall in block {} missing sym_sigs[{}]", bid, sym_id);
                    };
                    if sig.arg_count != *arg_count
                        || sig.ret_count != hints.ret_regs.len()
                        || sig.varg_count != *varg_count
                        || sig.vret_count != hints.ret_vregs.len()
                    {
                        bail!(
                            "selfTailCall in block {}: sym_sigs[{}] = ({}, {}, {}, {}) mismatches ({}, {}, {}, {})",
                            bid,
                            sym_id,
                            sig.arg_count,
                            sig.ret_count,
                            sig.varg_count,
                            sig.vret_count,
                            arg_count,
                            hints.ret_regs.len(),
                            varg_count,
                            hints.ret_vregs.len()
                        );
                    }
                    let mut arg_ids =
                        Vec::with_capacity(*arg_count + *varg_count + usize::from(*is_sret));
                    if *is_sret {
                        arg_ids.push(st.read_reg64(&hints.layout, Reg::Gpr(8))?);
                    }
                    for i in 0..*arg_count {
                        arg_ids.push(st.read_reg64_or_undef(&hints.layout, Reg::Gpr(i as u8))?);
                    }
                    for i in 0..*varg_count {
                        arg_ids.push(st.read_vreg_or_undef(i as u8)?);
                    }
                    let db_args = arg_ids
                        .into_iter()
                        .map(|id| to_db(st.next_id, id))
                        .collect();
                    Term::TailCall {
                        sym_id: *sym_id,
                        args: db_args,
                    }
                }
                RelocExpect::TailBr {
                    arg_count,
                    varg_count,
                } => {
                    let Instr::Br(rn) = mi.inst else {
                        bail!(
                            "tailBr reloc in block {} on non-BR instruction {:?}",
                            bid,
                            mi.inst
                        );
                    };
                    if st.sp_off != 0 {
                        bail!("tailBr in block {} with non-zero spOff {}", bid, st.sp_off);
                    }
                    for c in CalleeReg::ALL {
                        if st.gpr[c.to_idx() as usize] != Some(SymVal::SavedCallee(c)) {
                            bail!(
                                "tailBr in block {}: callee-saved {:?} not restored (got {:?})",
                                bid,
                                c,
                                st.gpr[c.to_idx() as usize]
                            );
                        }
                    }
                    if st.d_saved != 0xff {
                        bail!(
                            "tailBr in block {}: callee-saved d8..d15 not restored (dSaved={:#04x})",
                            bid,
                            st.d_saved
                        );
                    }
                    if *varg_count > 8 {
                        bail!("tailBr in block {} varg_count {} > 8", bid, varg_count);
                    }
                    let target_id = st.read_reg64(&hints.layout, rn)?;
                    let mut arg_ids = Vec::with_capacity(*arg_count + *varg_count);
                    for i in 0..*arg_count {
                        arg_ids.push(st.read_reg64_or_undef(&hints.layout, Reg::Gpr(i as u8))?);
                    }
                    for i in 0..*varg_count {
                        arg_ids.push(st.read_vreg_or_undef(i as u8)?);
                    }
                    let db_target = to_db(st.next_id, target_id);
                    let db_args = arg_ids
                        .into_iter()
                        .map(|id| to_db(st.next_id, id))
                        .collect();
                    Term::TailCallIndirect {
                        target: db_target,
                        args: db_args,
                        varg_count: *varg_count,
                        vret_count: hints.ret_vregs.len(),
                    }
                }
                RelocExpect::JumpTable { cases } => {
                    let Instr::Br(rn) = mi.inst else {
                        bail!(
                            "jumpTable reloc in block {} on non-BR instruction {:?}",
                            bid,
                            mi.inst
                        );
                    };
                    let Some(SymVal::CodeTarget {
                        anchor_off,
                        off_id,
                        shift,
                    }) = st.read_reg_sym(rn)
                    else {
                        bail!(
                            "jumpTable in block {}: {:?} does not hold CodeTarget (got {:?})",
                            bid,
                            rn,
                            st.read_reg_sym(rn)
                        );
                    };
                    let mut raw_arms: Vec<(u64, usize, Vec<usize>, usize)> =
                        Vec::with_capacity(cases.len());
                    for &(k, tgt_off) in cases {
                        let shifted = if shift < 64 { k.wrapping_shl(shift as u32) } else { 0 };
                        let computed = (anchor_off as u64).wrapping_add(shifted);
                        if computed != tgt_off as u64 {
                            bail!(
                                "jumpTable in block {}: anchor +{:#x} + ({:#x} << {}) = {:#x} != +{:#x}",
                                bid,
                                anchor_off,
                                k,
                                shift,
                                computed,
                                tgt_off
                            );
                        }
                        let t_bid = find_fn_block_by_off(cfg, tgt_off)?;
                        let args = st.lift_jump_args(hints, t_bid)?;
                        let n_i = st.next_id;
                        raw_arms.push((k, t_bid, args, n_i));
                    }
                    let n_final = st.next_id;
                    let arms = raw_arms
                        .into_iter()
                        .map(|(k, t_bid, args, n_i)| {
                            let adj = args.into_iter().map(|d| d + (n_final - n_i)).collect();
                            (k, t_bid, adj)
                        })
                        .collect();
                    Term::Switch {
                        scrut: to_db(n_final, off_id),
                        cases: arms,
                    }
                }
                RelocExpect::Call26 {
                    sym_id,
                    arg_count,
                    ret_count,
                    varg_count,
                    ..
                }
                | RelocExpect::Call26Sret {
                    sym_id,
                    arg_count,
                    ret_count,
                    varg_count,
                    ..
                } => {
                    let is_sret = matches!(mi.reloc, RelocExpect::Call26Sret { .. });
                    if st.sp_off != -(hints.layout.frame_size as i64) {
                        bail!(
                            "callNoRet in block {} requires full frame allocated (spOff {} != -{})",
                            bid,
                            st.sp_off,
                            hints.layout.frame_size
                        );
                    }
                    if *arg_count > 8 || *ret_count > 2 || *varg_count > 8 {
                        bail!(
                            "callNoRet in block {} out of AAPCS64 range (args={}, rets={}, vargs={})",
                            bid,
                            arg_count,
                            ret_count,
                            varg_count
                        );
                    }
                    let mut arg_ids =
                        Vec::with_capacity(*arg_count + *varg_count + usize::from(is_sret));
                    if is_sret {
                        arg_ids.push(st.read_reg64(&hints.layout, Reg::Gpr(8))?);
                    }
                    for i in 0..*arg_count {
                        arg_ids.push(st.read_reg64_or_undef(&hints.layout, Reg::Gpr(i as u8))?);
                    }
                    for i in 0..*varg_count {
                        arg_ids.push(st.read_vreg_or_undef(i as u8)?);
                    }
                    let db_args = arg_ids
                        .into_iter()
                        .map(|id| to_db(st.next_id, id))
                        .collect();
                    Term::CallNoRet {
                        sym: *sym_id,
                        args: db_args,
                    }
                }
                RelocExpect::None => match mi.inst {
                    Instr::Ret(Reg::Gpr(30)) => {
                        if st.sp_off != 0 {
                            bail!("ret in block {} with non-zero spOff {}", bid, st.sp_off);
                        }
                        for c in CalleeReg::ALL {
                            if st.gpr[c.to_idx() as usize] != Some(SymVal::SavedCallee(c)) {
                                bail!(
                                    "ret in block {}: callee-saved {:?} not restored (got {:?})",
                                    bid,
                                    c,
                                    st.gpr[c.to_idx() as usize]
                                );
                            }
                        }
                        if st.d_saved != 0xff {
                            bail!(
                                "ret in block {}: callee-saved d8..d15 not restored (dSaved={:#04x})",
                                bid,
                                st.d_saved
                            );
                        }
                        let mut ret_ids =
                            Vec::with_capacity(hints.ret_regs.len() + hints.ret_vregs.len());
                        for &(r, _) in &hints.ret_regs {
                            ret_ids.push(st.read_reg64(&hints.layout, r)?);
                        }
                        for &v in &hints.ret_vregs {
                            ret_ids.push(st.read_vreg(v)?);
                        }
                        let d_rets = ret_ids
                            .into_iter()
                            .map(|id| to_db(st.next_id, id))
                            .collect();
                        Term::Ret(d_rets)
                    }
                    Instr::B(imm) => {
                        let tgt = find_fn_block_by_off(cfg, branch_target(term_off, imm))?;
                        let args = st.lift_jump_args(hints, tgt)?;
                        Term::Jump { target: tgt, args }
                    }
                    Instr::BCond(cond, imm) => {
                        let Some(fid) = st.flags else {
                            bail!("bCond without live flags in block {}", bid);
                        };
                        let t_bid = find_fn_block_by_off(cfg, branch_target(term_off, imm))?;
                        let f_bid = find_fn_block_by_off(cfg, term_off + 4)?;
                        let t_args = st.lift_jump_args(hints, t_bid)?;
                        let n1 = st.next_id;
                        let f_args = st.lift_jump_args(hints, f_bid)?;
                        let n2 = st.next_id;
                        let t_args_adj = t_args.into_iter().map(|d| d + (n2 - n1)).collect();
                        Term::CondBr {
                            cond: Cond::Flags(cond, to_db(n2, fid)),
                            t_bid,
                            t_args: t_args_adj,
                            f_bid,
                            f_args,
                        }
                    }
                    Instr::Cbz { w, is_nz, rt, imm } => {
                        let v_id = st.read_reg_w(&hints.layout, w, rt)?;
                        let t_bid = find_fn_block_by_off(cfg, branch_target(term_off, imm))?;
                        let f_bid = find_fn_block_by_off(cfg, term_off + 4)?;
                        let t_args = st.lift_jump_args(hints, t_bid)?;
                        let n1 = st.next_id;
                        let f_args = st.lift_jump_args(hints, f_bid)?;
                        let n2 = st.next_id;
                        let t_args_adj = t_args.into_iter().map(|d| d + (n2 - n1)).collect();
                        let dv = to_db(n2, v_id);
                        let cond = match (w, is_nz) {
                            (RegWidth::W64, false) => Cond::EqZero64(dv),
                            (RegWidth::W64, true) => Cond::NeZero64(dv),
                            (RegWidth::W32, false) => Cond::EqZero32(dv),
                            (RegWidth::W32, true) => Cond::NeZero32(dv),
                        };
                        Term::CondBr {
                            cond,
                            t_bid,
                            t_args: t_args_adj,
                            f_bid,
                            f_args,
                        }
                    }
                    Instr::Tbz {
                        w: _,
                        is_nz,
                        rt,
                        bit,
                        imm,
                    } => {
                        let v_id = st.read_reg64(&hints.layout, rt)?;
                        let t_bid = find_fn_block_by_off(cfg, branch_target(term_off, imm))?;
                        let f_bid = find_fn_block_by_off(cfg, term_off + 4)?;
                        let t_args = st.lift_jump_args(hints, t_bid)?;
                        let n1 = st.next_id;
                        let f_args = st.lift_jump_args(hints, f_bid)?;
                        let n2 = st.next_id;
                        let t_args_adj = t_args.into_iter().map(|d| d + (n2 - n1)).collect();
                        let dv = to_db(n2, v_id);
                        let cond = if is_nz {
                            Cond::BitOne64(dv, bit)
                        } else {
                            Cond::BitZero64(dv, bit)
                        };
                        Term::CondBr {
                            cond,
                            t_bid,
                            t_args: t_args_adj,
                            f_bid,
                            f_args,
                        }
                    }
                    other => bail!("unsupported terminator {:?}", other),
                },
                other => bail!("unsupported terminator reloc {:?} in block {}", other, bid),
            },
        };
        blocks.push(BasicBlock {
            id: bid,
            params,
            ops: st.ops,
            term,
        });
    }

    let entry_bin = &hints.block_ins[cfg.entry];
    Ok(IrFn {
        entry: cfg.entry,
        params: entry_bin
            .ssa_locs
            .iter()
            .map(|&(_, ty)| match ty {
                IrTy::I32 => ParamTy::I32,
                IrTy::I64 => ParamTy::I64,
                IrTy::V128 => ParamTy::V128,
            })
            .collect(),
        ret_tys: hints
            .ret_regs
            .iter()
            .map(|&(_, ty)| match ty {
                IrTy::I32 => ParamTy::I32,
                IrTy::I64 => ParamTy::I64,
                IrTy::V128 => ParamTy::V128,
            })
            .chain(hints.ret_vregs.iter().map(|_| ParamTy::V128))
            .collect(),
        allocas: hints.layout.alloca_sizes(),
        blocks,
    })
}
