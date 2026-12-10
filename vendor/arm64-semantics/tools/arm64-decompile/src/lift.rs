// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Bit-exact Rust mirror of `ProofLib/VDec/Lift/LeafLift.lean` (`liftLeaf`).
//!
//! Running the exact same lifting pass in Rust lets `arm64-decompile` emit the readable
//! `IRFn` directly alongside `MachCFG` and `LeafHints`, certified by `decide +kernel` in Lean.

use crate::cfg::{BlockInHint, IrTy, LeafHints, MachBlock, MachCfg};
use crate::decode::{
    AddrMode, AtomicOp, CondCode, CondSelectOp, Instr, LogicalOp, MemWidth, MoveWideOp, Reg,
    RegWidth, ShiftType,
};
use anyhow::{Result, bail};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PureOp {
    Const32(u32),
    Const64(u64),
    Const128(u128),
    AllocaAddr(usize, i64),
    SymAddr(usize, i64),
    Add32,
    Add64,
    Sub32,
    Sub64,
    Adc32,
    Adc64,
    Sbc32,
    Sbc64,
    Mul32,
    Mul64,
    Madd32,
    Madd64,
    Msub32,
    Msub64,
    Umaddl,
    Umsubl,
    Smaddl,
    Smsubl,
    Umulh,
    Smulh,
    Udiv32,
    Udiv64,
    Sdiv32,
    Sdiv64,
    AddFlags32,
    AddFlags64,
    SubFlags32,
    SubFlags64,
    AdcFlags32,
    AdcFlags64,
    SbcFlags32,
    SbcFlags64,
    And32,
    And64,
    Or32,
    Or64,
    Xor32,
    Xor64,
    Bic32,
    Bic64,
    Orn32,
    Orn64,
    Eon32,
    Eon64,
    Not32,
    Not64,
    AndFlags32,
    AndFlags64,
    Shl32,
    Shl64,
    Lsr32,
    Lsr64,
    Asr32,
    Asr64,
    Ror32,
    Ror64,
    Shl32Imm(u8),
    Shl64Imm(u8),
    Lsr32Imm(u8),
    Lsr64Imm(u8),
    Asr32Imm(u8),
    Asr64Imm(u8),
    Ubfm32(u8, u8),
    Ubfm64(u8, u8),
    Sbfm32(u8, u8),
    Sbfm64(u8, u8),
    Bfm32(u8, u8),
    Bfm64(u8, u8),
    Extr32(u8),
    Extr64(u8),
    Rbit32,
    Rbit64,
    Rev32,
    Rev64,
    Rev16_32,
    Rev16_64,
    Rev32_64,
    Clz32,
    Clz64,
    Cls32,
    Cls64,
    Zext32to64,
    Sext32to64,
    Trunc64to32,
    Zext8to32,
    Zext16to32,
    Sext8to32,
    Sext16to32,
    Zext8to64,
    Zext16to64,
    Sext8to64,
    Sext16to64,
    Csel32(CondCode),
    Csel64(CondCode),
    Csinc32(CondCode),
    Csinc64(CondCode),
    Csinv32(CondCode),
    Csinv64(CondCode),
    Csneg32(CondCode),
    Csneg64(CondCode),
    Ccmp32(CondCode, u8),
    Ccmp64(CondCode, u8),
    Ccmn32(CondCode, u8),
    Ccmn64(CondCode, u8),
    Dup8b,
    Cmeq8b,
    CmltZero8b,
    Umaxv8b,
    Fmov64FromD,
    Fmov32FromS,
    FmovDFrom64,
    FmovSFrom32,
    Fmov64FromHiD,
    FmovHiDFrom64,
    SimdThreeSame {
        q: bool,
        u: bool,
        size: u8,
        opc: u8,
    },
    SimdTwoRegMisc {
        q: bool,
        u: bool,
        size: u8,
        opc: u8,
    },
    SimdImmShift {
        q: bool,
        op: bool,
        immh: u8,
        immb: u8,
        opc: u8,
    },
    SimdModImmRmw {
        q: bool,
        op: bool,
        immb: u8,
        opc: u8,
        rn: u8,
    },
    SimdInsDup {
        q: bool,
        op: bool,
        imm5: u8,
        imm4: u8,
    },
    SimdAcrossLanes {
        q: bool,
        u: bool,
        size: u8,
        opc: u8,
    },
    SimdPermute {
        q: bool,
        size: u8,
        opc: u8,
    },
    SimdExt {
        q: bool,
        imm4: u8,
    },
    SimdTbl {
        q: bool,
        len: u8,
        is_tbx: bool,
    },
    SimdThreeDiff {
        q: bool,
        u: bool,
        size: u8,
        opc: u8,
    },
    SimdDupScalar {
        imm5: u8,
    },
    SimdAddpScalar,
    SimdShlScalar {
        shift: u8,
    },
    SimdPmull {
        q: bool,
        is64: bool,
    },
    SimdReplicate {
        q: bool,
        w: MemWidth,
    },
    SimdSetLane {
        esize: usize,
        idx: usize,
    },
    SimdGetLane {
        esize: usize,
        idx: usize,
    },
    SimdDeinterleave {
        q: bool,
        size: u8,
        selem: usize,
        s_idx: usize,
    },
    SimdInterleave {
        q: bool,
        size: u8,
        selem: usize,
        k: usize,
    },
    SimdLd4rLane {
        q: bool,
        size: u8,
        s: usize,
    },
    SimdPackSingle {
        w: MemWidth,
        idx: usize,
    },
    SimdSetLaneFromChunk {
        w: MemWidth,
        idx: usize,
        s: usize,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Op {
    Pure(PureOp, Vec<usize>),
    Undef64,
    Load {
        width: MemWidth,
        signed: bool,
        out64: bool,
        addr: usize,
    },
    LoadD {
        addr: usize,
    },
    LoadQ {
        addr: usize,
    },
    LoadPair64 {
        addr: usize,
    },
    LoadPairQ {
        addr: usize,
    },
    LoadVecN {
        q: bool,
        n: usize,
        addr: usize,
    },
    Store {
        width: MemWidth,
        addr: usize,
        val: usize,
    },
    StoreD {
        addr: usize,
        val: usize,
    },
    StoreQ {
        addr: usize,
        val: usize,
    },
    StorePair64 {
        addr: usize,
        val1: usize,
        val2: usize,
    },
    StorePairQ {
        addr: usize,
        val1: usize,
        val2: usize,
    },
    StoreVecN {
        q: bool,
        addr: usize,
        vals: Vec<usize>,
    },
    LoadAtomic {
        width: MemWidth,
        out64: bool,
        addr: usize,
    },
    StoreAtomic {
        width: MemWidth,
        addr: usize,
        val: usize,
    },
    AtomicRmw {
        op: AtomicOp,
        width: MemWidth,
        out64: bool,
        addr: usize,
        val: usize,
    },
    Cas {
        width: MemWidth,
        out64: bool,
        addr: usize,
        cmp: usize,
        new_val: usize,
    },
    Stxr {
        width: MemWidth,
        addr: usize,
        val: usize,
    },
    Call {
        sym: usize,
        args: Vec<usize>,
        ret_count: usize,
        vret_count: usize,
    },
    CallIndirect {
        target: usize,
        args: Vec<usize>,
        ret_count: usize,
        is_sret: bool,
        varg_count: usize,
        vret_count: usize,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Cond {
    Flags(CondCode, usize),
    EqZero32(usize),
    NeZero32(usize),
    EqZero64(usize),
    NeZero64(usize),
    BitZero64(usize, u8),
    BitOne64(usize, u8),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Term {
    Jump {
        target: usize,
        args: Vec<usize>,
    },
    CondBr {
        cond: Cond,
        t_bid: usize,
        t_args: Vec<usize>,
        f_bid: usize,
        f_args: Vec<usize>,
    },
    Ret(Vec<usize>),
    TailCall {
        sym_id: usize,
        args: Vec<usize>,
    },
    CallNoRet {
        sym: usize,
        args: Vec<usize>,
    },
    TailCallIndirect {
        target: usize,
        args: Vec<usize>,
        varg_count: usize,
        vret_count: usize,
    },
    Switch {
        scrut: usize,
        cases: Vec<(u64, usize, Vec<usize>)>,
    },
    Unreachable,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ParamTy {
    I32,
    I64,
    V128,
    Flags,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BasicBlock {
    pub id: usize,
    pub params: Vec<ParamTy>,
    pub ops: Vec<Op>,
    pub term: Term,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IrFn {
    pub entry: usize,
    pub params: Vec<ParamTy>,
    pub ret_tys: Vec<ParamTy>,
    pub allocas: Vec<usize>,
    pub blocks: Vec<BasicBlock>,
}

struct LiftState {
    gpr: [Option<(usize, IrTy)>; 32],
    flags: Option<usize>,
    next_id: usize,
    rev_ops: Vec<Op>,
}

fn to_db(next_id: usize, id: usize) -> usize {
    next_id - 1 - id
}

fn ty_of_width(w: RegWidth) -> IrTy {
    match w {
        RegWidth::W32 => IrTy::I32,
        RegWidth::W64 => IrTy::I64,
    }
}

impl LiftState {
    fn push_op(&mut self, op: Op) -> usize {
        let id = self.next_id;
        self.next_id += 1;
        self.rev_ops.push(op);
        id
    }

    fn push_effect(&mut self, op: Op) {
        self.rev_ops.push(op);
    }

    fn emit0(&mut self, op: PureOp) -> usize {
        self.push_op(Op::Pure(op, vec![]))
    }

    fn emit1(&mut self, op: PureOp, a: usize) -> usize {
        let da = to_db(self.next_id, a);
        self.push_op(Op::Pure(op, vec![da]))
    }

    fn emit2(&mut self, op: PureOp, a: usize, b: usize) -> usize {
        let da = to_db(self.next_id, a);
        let db = to_db(self.next_id, b);
        self.push_op(Op::Pure(op, vec![da, db]))
    }

    fn emit3(&mut self, op: PureOp, a: usize, b: usize, c: usize) -> usize {
        let da = to_db(self.next_id, a);
        let db = to_db(self.next_id, b);
        let dc = to_db(self.next_id, c);
        self.push_op(Op::Pure(op, vec![da, db, dc]))
    }

    fn write_reg(&mut self, rd: Reg, id: usize, ty: IrTy) -> Result<()> {
        match rd {
            Reg::Xzr => Ok(()),
            Reg::Sp => bail!("frameless leaf cannot write SP"),
            Reg::Gpr(idx) => {
                if idx <= 18 {
                    self.gpr[idx as usize] = Some((id, ty));
                    Ok(())
                } else {
                    bail!("frameless leaf cannot write callee-saved register x{}", idx)
                }
            }
        }
    }

    fn read_reg64(&mut self, r: Reg) -> Result<usize> {
        match r {
            Reg::Xzr => Ok(self.push_op(Op::Pure(PureOp::Const64(0), vec![]))),
            Reg::Sp => bail!("frameless leaf cannot read SP"),
            Reg::Gpr(idx) if idx < 31 => match self.gpr[idx as usize] {
                Some((id, IrTy::I64)) => Ok(id),
                Some((id, IrTy::I32)) => {
                    let d = to_db(self.next_id, id);
                    Ok(self.push_op(Op::Pure(PureOp::Zext32to64, vec![d])))
                }
                Some((_, IrTy::V128)) => bail!("unexpected v128 in GPR x{}", idx),
                None => bail!("register x{} is not live/defined", idx),
            },
            Reg::Gpr(idx) => bail!("invalid GPR index {}", idx),
        }
    }

    fn read_reg32(&mut self, r: Reg) -> Result<usize> {
        match r {
            Reg::Xzr => Ok(self.push_op(Op::Pure(PureOp::Const32(0), vec![]))),
            Reg::Sp => bail!("frameless leaf cannot read SP"),
            Reg::Gpr(idx) if idx < 31 => match self.gpr[idx as usize] {
                Some((id, IrTy::I32)) => Ok(id),
                Some((id, IrTy::I64)) => {
                    let d = to_db(self.next_id, id);
                    Ok(self.push_op(Op::Pure(PureOp::Trunc64to32, vec![d])))
                }
                Some((_, IrTy::V128)) => bail!("unexpected v128 in GPR w{}", idx),
                None => bail!("register w{} is not live/defined", idx),
            },
            Reg::Gpr(idx) => bail!("invalid GPR index {}", idx),
        }
    }

    fn read_reg_w(&mut self, w: RegWidth, r: Reg) -> Result<usize> {
        match w {
            RegWidth::W64 => self.read_reg64(r),
            RegWidth::W32 => self.read_reg32(r),
        }
    }

    fn lift_shift_imm(&mut self, w: RegWidth, sh: ShiftType, amt: u8, v: usize) -> Result<usize> {
        if amt == 0 {
            return Ok(v);
        }
        let op = match (w, sh) {
            (RegWidth::W64, ShiftType::LSL) => PureOp::Shl64Imm(amt),
            (RegWidth::W64, ShiftType::LSR) => PureOp::Lsr64Imm(amt),
            (RegWidth::W64, ShiftType::ASR) => PureOp::Asr64Imm(amt),
            (RegWidth::W32, ShiftType::LSL) => PureOp::Shl32Imm(amt),
            (RegWidth::W32, ShiftType::LSR) => PureOp::Lsr32Imm(amt),
            (RegWidth::W32, ShiftType::ASR) => PureOp::Asr32Imm(amt),
            (_, ShiftType::ROR) => bail!("ROR shift unsupported in leaf lifter"),
        };
        Ok(self.emit1(op, v))
    }

    fn lift_addr_mode(&mut self, addr: AddrMode) -> Result<(usize, Option<(Reg, usize)>)> {
        match addr {
            AddrMode::Offset(rn, imm) | AddrMode::UnscaledOffset(rn, imm) => {
                let base = self.read_reg64(rn)?;
                if imm == 0 {
                    Ok((base, None))
                } else {
                    let imm_id = self.emit0(PureOp::Const64(imm));
                    let addr_id = self.emit2(PureOp::Add64, base, imm_id);
                    Ok((addr_id, None))
                }
            }
            AddrMode::PreIndex(rn, imm) => {
                let base = self.read_reg64(rn)?;
                let imm_id = self.emit0(PureOp::Const64(imm));
                let addr_id = self.emit2(PureOp::Add64, base, imm_id);
                Ok((addr_id, Some((rn, addr_id))))
            }
            AddrMode::PostIndex(rn, imm) => {
                let base = self.read_reg64(rn)?;
                let imm_id = self.emit0(PureOp::Const64(imm));
                let wb_id = self.emit2(PureOp::Add64, base, imm_id);
                Ok((base, Some((rn, wb_id))))
            }
            AddrMode::RegOffset(_, _, _, _) => {
                bail!("RegOffset unsupported in leaf lifter (use --mode fn)")
            }
        }
    }

    fn lift_inst(&mut self, inst: Instr) -> Result<()> {
        match inst {
            Instr::Nop | Instr::Hint { .. } | Instr::Barrier { .. } => Ok(()),
            Instr::AddSubImm {
                w,
                op,
                rd,
                rn,
                imm12,
                shift12,
            } => {
                let is_sub = op.is_sub();
                let set_flags = op.sets_flags();
                let imm_val = (imm12 as u64) << (if shift12 { 12 } else { 0 });
                let vn = self.read_reg_w(w, rn)?;
                let vi = match w {
                    RegWidth::W64 => self.emit0(PureOp::Const64(imm_val)),
                    RegWidth::W32 => self.emit0(PureOp::Const32(imm_val as u32)),
                };
                let res_op = match (w, is_sub) {
                    (RegWidth::W64, false) => PureOp::Add64,
                    (RegWidth::W64, true) => PureOp::Sub64,
                    (RegWidth::W32, false) => PureOp::Add32,
                    (RegWidth::W32, true) => PureOp::Sub32,
                };
                let vres = self.emit2(res_op, vn, vi);
                if set_flags {
                    let fl_op = match (w, is_sub) {
                        (RegWidth::W64, false) => PureOp::AddFlags64,
                        (RegWidth::W64, true) => PureOp::SubFlags64,
                        (RegWidth::W32, false) => PureOp::AddFlags32,
                        (RegWidth::W32, true) => PureOp::SubFlags32,
                    };
                    let vfl = self.emit2(fl_op, vn, vi);
                    self.flags = Some(vfl);
                }
                self.write_reg(rd, vres, ty_of_width(w))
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
                let is_sub = op.is_sub();
                let set_flags = op.sets_flags();
                let vn = self.read_reg_w(w, rn)?;
                let vm0 = self.read_reg_w(w, rm)?;
                let vm = self.lift_shift_imm(w, sh, amt, vm0)?;
                let res_op = match (w, is_sub) {
                    (RegWidth::W64, false) => PureOp::Add64,
                    (RegWidth::W64, true) => PureOp::Sub64,
                    (RegWidth::W32, false) => PureOp::Add32,
                    (RegWidth::W32, true) => PureOp::Sub32,
                };
                let vres = self.emit2(res_op, vn, vm);
                if set_flags {
                    let fl_op = match (w, is_sub) {
                        (RegWidth::W64, false) => PureOp::AddFlags64,
                        (RegWidth::W64, true) => PureOp::SubFlags64,
                        (RegWidth::W32, false) => PureOp::AddFlags32,
                        (RegWidth::W32, true) => PureOp::SubFlags32,
                    };
                    let vfl = self.emit2(fl_op, vn, vm);
                    self.flags = Some(vfl);
                }
                self.write_reg(rd, vres, ty_of_width(w))
            }
            Instr::LogicalImm { w, op, rd, rn, mask } => {
                let vn = self.read_reg_w(w, rn)?;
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
                self.write_reg(rd, vres, ty_of_width(w))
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
                let vn = self.read_reg_w(w, rn)?;
                let vm0 = self.read_reg_w(w, rm)?;
                let vm = self.lift_shift_imm(w, sh, amt, vm0)?;
                let res_op = match (w, op) {
                    (RegWidth::W64, LogicalOp::AND | LogicalOp::ANDS) => PureOp::And64,
                    (RegWidth::W64, LogicalOp::ORR) => PureOp::Or64,
                    (RegWidth::W64, LogicalOp::EOR) => PureOp::Xor64,
                    (RegWidth::W64, LogicalOp::BIC) => PureOp::Bic64,
                    (RegWidth::W32, LogicalOp::AND | LogicalOp::ANDS) => PureOp::And32,
                    (RegWidth::W32, LogicalOp::ORR) => PureOp::Or32,
                    (RegWidth::W32, LogicalOp::EOR) => PureOp::Xor32,
                    (RegWidth::W32, LogicalOp::BIC) => PureOp::Bic32,
                    _ => bail!("unsupported logicalShift op {:?}", op),
                };
                let vres = self.emit2(res_op, vn, vm);
                if matches!(op, LogicalOp::ANDS) {
                    let fl_op = match w {
                        RegWidth::W64 => PureOp::AndFlags64,
                        RegWidth::W32 => PureOp::AndFlags32,
                    };
                    let vfl = self.emit2(fl_op, vn, vm);
                    self.flags = Some(vfl);
                }
                self.write_reg(rd, vres, ty_of_width(w))
            }
            Instr::MoveWide {
                w,
                op: MoveWideOp::MOVZ,
                rd,
                imm16,
                hw,
            } => {
                let val64 = (imm16 as u64) << hw;
                let vres = match w {
                    RegWidth::W64 => self.emit0(PureOp::Const64(val64)),
                    RegWidth::W32 => self.emit0(PureOp::Const32(val64 as u32)),
                };
                self.write_reg(rd, vres, ty_of_width(w))
            }
            Instr::CondSelect {
                w,
                op,
                rd,
                rn,
                rm,
                cond,
            } => {
                let Some(fid) = self.flags else {
                    bail!("condSelect without live flags");
                };
                let vn = self.read_reg_w(w, rn)?;
                let vm = self.read_reg_w(w, rm)?;
                let pop = match (w, op) {
                    (RegWidth::W64, CondSelectOp::CSEL) => PureOp::Csel64(cond),
                    (RegWidth::W32, CondSelectOp::CSEL) => PureOp::Csel32(cond),
                    (RegWidth::W64, CondSelectOp::CSINC) => PureOp::Csinc64(cond),
                    (RegWidth::W32, CondSelectOp::CSINC) => PureOp::Csinc32(cond),
                    (RegWidth::W64, CondSelectOp::CSINV) => PureOp::Csinv64(cond),
                    (RegWidth::W64, CondSelectOp::CSNEG) => PureOp::Csneg64(cond),
                    _ => bail!("unsupported condSelect ({:?}, {:?})", w, op),
                };
                let vres = self.emit3(pop, vn, vm, fid);
                self.write_reg(rd, vres, ty_of_width(w))
            }
            Instr::Ldr {
                rw,
                mw,
                signed,
                rt,
                addr,
            } => {
                let (addr_id, wb) = self.lift_addr_mode(addr)?;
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
                        bail!("load writeback overlap rt == rn");
                    }
                    self.write_reg(rn, wb_id, IrTy::I64)?;
                }
                self.write_reg(rt, val_id, ty_of_width(rw))
            }
            Instr::Str { mw, rt, addr } => {
                let (addr_id, wb) = self.lift_addr_mode(addr)?;
                let val_id = match mw {
                    MemWidth::X64 => self.read_reg64(rt)?,
                    _ => self.read_reg32(rt)?,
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
                        bail!("store writeback overlap rt == rn");
                    }
                    self.write_reg(rn, wb_id, IrTy::I64)?;
                }
                Ok(())
            }
            other => bail!("unsupported straight-line leaf instruction {:?}", other),
        }
    }

    fn read_reg_list(&mut self, regs: &[(Reg, IrTy)]) -> Result<Vec<usize>> {
        let mut ids = Vec::with_capacity(regs.len());
        for &(r, ty) in regs {
            let id = match ty {
                IrTy::I64 => self.read_reg64(r)?,
                IrTy::I32 => self.read_reg32(r)?,
                IrTy::V128 => bail!("v128 unsupported in leaf lifter"),
            };
            ids.push(id);
        }
        Ok(ids)
    }

    fn lift_jump_args(&mut self, hints: &LeafHints, bid: usize) -> Result<Vec<usize>> {
        let bin = hints
            .block_ins
            .get(bid)
            .ok_or_else(|| anyhow::anyhow!("missing BlockInHint for block {}", bid))?;
        let mut ids = self.read_reg_list(&bin.regs)?;
        if bin.has_flags {
            let Some(fid) = self.flags else {
                bail!("block {} requires live flags, none defined", bid);
            };
            ids.push(fid);
        }
        Ok(ids.into_iter().map(|id| to_db(self.next_id, id)).collect())
    }
}

fn find_block_by_off(cfg: &MachCfg, off: usize) -> Result<usize> {
    cfg.blocks
        .iter()
        .position(|b| b.start_off == off)
        .ok_or_else(|| anyhow::anyhow!("no block starting at offset +{:#x}", off))
}

fn init_block_state(bin: &BlockInHint) -> Result<(LiftState, Vec<ParamTy>)> {
    let mut gpr = [None; 32];
    let mut params = Vec::new();
    for (id, &(r, ty)) in bin.regs.iter().enumerate() {
        let Reg::Gpr(idx) = r else {
            bail!("non-GPR in BlockInHint: {:?}", r);
        };
        if idx >= 31 || gpr[idx as usize].is_some() {
            bail!("invalid/duplicate GPR x{} in BlockInHint", idx);
        }
        gpr[idx as usize] = Some((id, ty));
        params.push(match ty {
            IrTy::I32 => ParamTy::I32,
            IrTy::I64 => ParamTy::I64,
            IrTy::V128 => ParamTy::V128,
        });
    }
    let n = bin.regs.len();
    let (flags, next_id) = if bin.has_flags {
        params.push(ParamTy::Flags);
        (Some(n), n + 1)
    } else {
        (None, n)
    };
    Ok((
        LiftState {
            gpr,
            flags,
            next_id,
            rev_ops: Vec::new(),
        },
        params,
    ))
}

fn lift_block(cfg: &MachCfg, hints: &LeafHints, bid: usize, mb: &MachBlock) -> Result<BasicBlock> {
    let bin = hints
        .block_ins
        .get(bid)
        .ok_or_else(|| anyhow::anyhow!("missing BlockInHint for block {}", bid))?;
    let (mut st, params) = init_block_state(bin)?;
    for &inst in &mb.insts {
        st.lift_inst(inst)?;
    }
    let term_off = mb.start_off + 4 * mb.insts.len();
    let term = match mb.term {
        Instr::Ret(Reg::Gpr(30)) => {
            let ret_ids = st.read_reg_list(&hints.ret_regs)?;
            let d_rets = ret_ids.into_iter().map(|id| to_db(st.next_id, id)).collect();
            Term::Ret(d_rets)
        }
        Instr::B(imm) => {
            let tgt = find_block_by_off(cfg, (term_off as u64).wrapping_add(imm) as usize)?;
            let args = st.lift_jump_args(hints, tgt)?;
            Term::Jump { target: tgt, args }
        }
        Instr::BCond(cond, imm) => {
            let Some(fid) = st.flags else {
                bail!("bCond without live flags in block {}", bid);
            };
            let t_bid = find_block_by_off(cfg, (term_off as u64).wrapping_add(imm) as usize)?;
            let f_bid = find_block_by_off(cfg, term_off + 4)?;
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
            let v_id = st.read_reg_w(w, rt)?;
            let t_bid = find_block_by_off(cfg, (term_off as u64).wrapping_add(imm) as usize)?;
            let f_bid = find_block_by_off(cfg, term_off + 4)?;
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
            let v_id = st.read_reg64(rt)?;
            let t_bid = find_block_by_off(cfg, (term_off as u64).wrapping_add(imm) as usize)?;
            let f_bid = find_block_by_off(cfg, term_off + 4)?;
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
    };
    let ops = st.rev_ops;
    Ok(BasicBlock {
        id: bid,
        params,
        ops,
        term,
    })
}

/// Lift an entire `MachCfg` + `LeafHints` into `IrFn` (matching `VDec.Lift.liftLeaf`).
pub fn lift_leaf(cfg: &MachCfg, hints: &LeafHints) -> Result<IrFn> {
    if hints.block_ins.len() != cfg.blocks.len() {
        bail!("hints.block_ins.len() != cfg.blocks.len()");
    }
    let entry_bin = &hints.block_ins[cfg.entry];
    let entry_mb = &cfg.blocks[cfg.entry];
    if entry_mb.start_off != 0 || entry_bin.has_flags {
        bail!("entry block must start at offset 0 with hasFlags = false");
    }
    let mut blocks = Vec::with_capacity(cfg.blocks.len());
    for (bid, mb) in cfg.blocks.iter().enumerate() {
        blocks.push(lift_block(cfg, hints, bid, mb)?);
    }
    Ok(IrFn {
        entry: cfg.entry,
        params: entry_bin
            .regs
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
            .collect(),
        allocas: Vec::new(),
        blocks,
    })
}
