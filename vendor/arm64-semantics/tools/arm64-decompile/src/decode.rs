// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Bit-exact Rust mirror of `Arm64/Trusted/ISA/Decode.lean` for the supported leaf subset.

use anyhow::{Result, bail};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum RegWidth {
    W32,
    W64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum MemWidth {
    B8,
    H16,
    W32,
    X64,
}

impl MemWidth {
    pub fn bytes(self) -> usize {
        match self {
            MemWidth::B8 => 1,
            MemWidth::H16 => 2,
            MemWidth::W32 => 4,
            MemWidth::X64 => 8,
        }
    }

    pub fn from_bits(b: u8) -> Self {
        match b & 3 {
            0 => MemWidth::B8,
            1 => MemWidth::H16,
            2 => MemWidth::W32,
            _ => MemWidth::X64,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CondCode {
    EQ,
    NE,
    CS,
    CC,
    MI,
    PL,
    VS,
    VC,
    HI,
    LS,
    GE,
    LT,
    GT,
    LE,
    AL,
    NV,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ShiftType {
    LSL,
    LSR,
    ASR,
    ROR,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AddSubOp {
    ADD,
    ADDS,
    SUB,
    SUBS,
}

impl AddSubOp {
    pub fn sets_flags(self) -> bool {
        matches!(self, AddSubOp::ADDS | AddSubOp::SUBS)
    }
    pub fn is_sub(self) -> bool {
        matches!(self, AddSubOp::SUB | AddSubOp::SUBS)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum LogicalOp {
    AND,
    ORR,
    EOR,
    ANDS,
    BIC,
    ORN,
    EON,
    BICS,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum MoveWideOp {
    MOVN,
    MOVZ,
    MOVK,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CondSelectOp {
    CSEL,
    CSINC,
    CSINV,
    CSNEG,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ExtendType {
    UXTB,
    UXTH,
    UXTW,
    UXTX,
    SXTB,
    SXTH,
    SXTW,
    SXTX,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum DataProc1Op {
    RBIT,
    REV16,
    REV32,
    REV,
    CLZ,
    CLS,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum DataProc2Op {
    UDIV,
    SDIV,
    LSLV,
    LSRV,
    ASRV,
    RORV,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum DataProc3Op {
    MADD,
    MSUB,
    SMADDL,
    SMSUBL,
    UMADDL,
    UMSUBL,
    SMULH,
    UMULH,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BitfieldOp {
    SBFM,
    BFM,
    UBFM,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AtomicOp {
    ADD,
    CLR,
    EOR,
    SET,
    SMAX,
    SMIN,
    UMAX,
    UMIN,
    SWP,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SimdMemSize {
    B8,
    H16,
    S32,
    D64,
    Q128,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Reg {
    Gpr(u8),
    Sp,
    Xzr,
}

impl Reg {
    pub fn from_zr(bits: u32) -> Self {
        let b = (bits & 0x1f) as u8;
        if b == 31 { Reg::Xzr } else { Reg::Gpr(b) }
    }
    pub fn from_sp(bits: u32) -> Self {
        let b = (bits & 0x1f) as u8;
        if b == 31 { Reg::Sp } else { Reg::Gpr(b) }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AddrMode {
    Offset(Reg, u64),
    UnscaledOffset(Reg, u64),
    PreIndex(Reg, u64),
    PostIndex(Reg, u64),
    RegOffset(Reg, Reg, ExtendType, u8),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Instr {
    Nop,
    Adr {
        is_page: bool,
        rd: Reg,
        imm: i64,
    },
    AddSubImm {
        w: RegWidth,
        op: AddSubOp,
        rd: Reg,
        rn: Reg,
        imm12: u16,
        shift12: bool,
    },
    AddSubShift {
        w: RegWidth,
        op: AddSubOp,
        rd: Reg,
        rn: Reg,
        rm: Reg,
        sh: ShiftType,
        amt: u8,
    },
    AddSubExt {
        w: RegWidth,
        op: AddSubOp,
        set_flags: bool,
        rd: Reg,
        rn: Reg,
        rm: Reg,
        ext: ExtendType,
        shift: u8,
    },
    AddSubCarry {
        w: RegWidth,
        op: AddSubOp,
        rd: Reg,
        rn: Reg,
        rm: Reg,
    },
    LogicalImm {
        w: RegWidth,
        op: LogicalOp,
        rd: Reg,
        rn: Reg,
        mask: u64,
    },
    LogicalShift {
        w: RegWidth,
        op: LogicalOp,
        rd: Reg,
        rn: Reg,
        rm: Reg,
        sh: ShiftType,
        amt: u8,
    },
    MoveWide {
        w: RegWidth,
        op: MoveWideOp,
        rd: Reg,
        imm16: u16,
        hw: u8,
    },
    CondSelect {
        w: RegWidth,
        op: CondSelectOp,
        rd: Reg,
        rn: Reg,
        rm: Reg,
        cond: CondCode,
    },
    CondCompareReg {
        w: RegWidth,
        is_sub: bool,
        rn: Reg,
        rm: Reg,
        nzcv: u8,
        cond: CondCode,
    },
    CondCompareImm {
        w: RegWidth,
        is_sub: bool,
        rn: Reg,
        imm5: u8,
        nzcv: u8,
        cond: CondCode,
    },
    Ldr {
        rw: RegWidth,
        mw: MemWidth,
        signed: bool,
        rt: Reg,
        addr: AddrMode,
    },
    Str {
        mw: MemWidth,
        rt: Reg,
        addr: AddrMode,
    },
    Stp {
        w: RegWidth,
        rt1: Reg,
        rt2: Reg,
        addr: AddrMode,
    },
    Ldp {
        w: RegWidth,
        signed: bool,
        rt1: Reg,
        rt2: Reg,
        addr: AddrMode,
    },
    DataProc1 {
        w: RegWidth,
        op: DataProc1Op,
        rd: Reg,
        rn: Reg,
    },
    DataProc2 {
        w: RegWidth,
        op: DataProc2Op,
        rd: Reg,
        rn: Reg,
        rm: Reg,
    },
    DataProc3 {
        w: RegWidth,
        op: DataProc3Op,
        rd: Reg,
        rn: Reg,
        rm: Reg,
        ra: Reg,
    },
    Bitfield {
        w: RegWidth,
        op: BitfieldOp,
        rd: Reg,
        rn: Reg,
        immr: u8,
        imms: u8,
    },
    Extr {
        w: RegWidth,
        rd: Reg,
        rn: Reg,
        rm: Reg,
        lsb: u8,
    },
    LdrSimd {
        sz: SimdMemSize,
        vt: u8,
        addr: AddrMode,
    },
    StrSimd {
        sz: SimdMemSize,
        vt: u8,
        addr: AddrMode,
    },
    LdpSimd {
        sz: SimdMemSize,
        vt1: u8,
        vt2: u8,
        addr: AddrMode,
    },
    StpSimd {
        sz: SimdMemSize,
        vt1: u8,
        vt2: u8,
        addr: AddrMode,
    },
    St1SinglePost {
        q: bool,
        rm: u8,
        opcode: u8,
        s_bit: bool,
        size: u8,
        rn: Reg,
        vt: u8,
    },
    SimdLdSt1Single {
        is_load: bool,
        q: bool,
        post_idx: bool,
        rm: u8,
        opcode: u8,
        s_bit: bool,
        size: u8,
        rn: Reg,
        vt: u8,
    },
    SimdLdStSingle {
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
    },
    SimdLdSt1Multi {
        is_load: bool,
        q: bool,
        size: u8,
        nregs: usize,
        rn: Reg,
        post_idx: bool,
        rm: u8,
        vt: u8,
    },
    SimdLdStMulti {
        is_load: bool,
        q: bool,
        size: u8,
        selem: usize,
        rn: Reg,
        post_idx: bool,
        rm: u8,
        vt: u8,
    },
    SimdLd1r {
        q: bool,
        size: u8,
        rn: Reg,
        post_idx: bool,
        rm: u8,
        vt: u8,
    },
    SimdLd4r {
        q: bool,
        size: u8,
        rn: Reg,
        post_idx: bool,
        rm: u8,
        vt: u8,
    },
    Prfm {
        prfop: u8,
        addr: AddrMode,
    },
    PrfmLit {
        prfop: u8,
        offset: u64,
    },
    FmovGprVec {
        sf: bool,
        ftype: u8,
        rmode: u8,
        opcode: u8,
        rn: u8,
        rd: u8,
    },
    SimdImmShift {
        q: bool,
        op: bool,
        immh: u8,
        immb: u8,
        opcode: u8,
        rn: u8,
        rd: u8,
    },
    SimdInsDup {
        q: bool,
        op: bool,
        imm5: u8,
        imm4: u8,
        rn: u8,
        rd: u8,
    },
    SimdThreeSame {
        q: bool,
        u: bool,
        size: u8,
        rm: u8,
        opcode: u8,
        rn: u8,
        rd: u8,
    },
    SimdTwoRegMisc {
        q: bool,
        u: bool,
        size: u8,
        opcode: u8,
        rn: u8,
        rd: u8,
    },
    SimdAcrossLanes {
        q: bool,
        u: bool,
        size: u8,
        opcode: u8,
        rn: u8,
        rd: u8,
    },
    SimdPermute {
        q: bool,
        size: u8,
        rm: u8,
        opcode: u8,
        rn: u8,
        rd: u8,
    },
    SimdExt {
        q: bool,
        rm: u8,
        imm4: u8,
        rn: u8,
        rd: u8,
    },
    SimdTbl {
        q: bool,
        rm: u8,
        len: u8,
        is_tbx: bool,
        rn: u8,
        rd: u8,
    },
    SimdAddpScalar {
        rn: u8,
        rd: u8,
    },
    SimdDupScalar {
        imm5: u8,
        rn: u8,
        rd: u8,
    },
    SimdShlScalar {
        shift: u8,
        rn: u8,
        rd: u8,
    },
    SimdPmull {
        q: bool,
        is64: bool,
        rm: u8,
        rn: u8,
        rd: u8,
    },
    SimdThreeDiff {
        q: bool,
        u: bool,
        size: u8,
        rm: u8,
        opcode: u8,
        rn: u8,
        rd: u8,
    },
    Hint {
        imm: u8,
    },
    Barrier {
        crm: u8,
        op2: u8,
    },
    LdarStlr {
        sz: MemWidth,
        is_load: bool,
        rn: Reg,
        rt: Reg,
    },
    Ldapr {
        sz: MemWidth,
        rn: Reg,
        rt: Reg,
    },
    Ldxr {
        sz: MemWidth,
        acq: bool,
        rn: Reg,
        rt: Reg,
    },
    Stxr {
        sz: MemWidth,
        rel: bool,
        rs: Reg,
        rn: Reg,
        rt: Reg,
    },
    AtomicRmw {
        op: AtomicOp,
        sz: MemWidth,
        acq: bool,
        rel: bool,
        rs: Reg,
        rn: Reg,
        rt: Reg,
    },
    Cas {
        sz: MemWidth,
        acq: bool,
        rel: bool,
        rs: Reg,
        rn: Reg,
        rt: Reg,
    },
    Ret(Reg),
    Br(Reg),
    Blr(Reg),
    B(u64),
    Bl(u64),
    BCond(CondCode, u64),
    Cbz {
        w: RegWidth,
        is_nz: bool,
        rt: Reg,
        imm: u64,
    },
    Tbz {
        w: RegWidth,
        is_nz: bool,
        rt: Reg,
        bit: u8,
        imm: u64,
    },
}

impl Instr {
    pub fn is_terminator(&self) -> bool {
        matches!(
            self,
            Instr::Ret(_)
                | Instr::Br(_)
                | Instr::B(_)
                | Instr::BCond(_, _)
                | Instr::Cbz { .. }
                | Instr::Tbz { .. }
        )
    }
}

fn bit(w: u32, pos: u32) -> bool {
    ((w >> pos) & 1) != 0
}

fn bits(w: u32, lsb: u32, len: u32) -> u32 {
    (w >> lsb) & ((1u32 << len) - 1)
}

fn sign_extend(val: u64, width: u32) -> u64 {
    let shift = 64 - width;
    (((val << shift) as i64) >> shift) as u64
}

fn decode_cond(b: u32) -> CondCode {
    match b & 0xf {
        0x0 => CondCode::EQ,
        0x1 => CondCode::NE,
        0x2 => CondCode::CS,
        0x3 => CondCode::CC,
        0x4 => CondCode::MI,
        0x5 => CondCode::PL,
        0x6 => CondCode::VS,
        0x7 => CondCode::VC,
        0x8 => CondCode::HI,
        0x9 => CondCode::LS,
        0xa => CondCode::GE,
        0xb => CondCode::LT,
        0xc => CondCode::GT,
        0xd => CondCode::LE,
        0xe => CondCode::AL,
        _ => CondCode::NV,
    }
}

fn decode_shift(b: u32) -> ShiftType {
    match b & 0x3 {
        0 => ShiftType::LSL,
        1 => ShiftType::LSR,
        2 => ShiftType::ASR,
        _ => ShiftType::ROR,
    }
}

fn decode_add_sub_op(is_sub: bool, set_flags: bool) -> AddSubOp {
    match (is_sub, set_flags) {
        (false, false) => AddSubOp::ADD,
        (false, true) => AddSubOp::ADDS,
        (true, false) => AddSubOp::SUB,
        (true, true) => AddSubOp::SUBS,
    }
}

fn decode_logical_op(opc: u32, n: bool) -> LogicalOp {
    match (opc & 3, n) {
        (0, false) => LogicalOp::AND,
        (1, false) => LogicalOp::ORR,
        (2, false) => LogicalOp::EOR,
        (3, false) => LogicalOp::ANDS,
        (0, true) => LogicalOp::BIC,
        (1, true) => LogicalOp::ORN,
        (2, true) => LogicalOp::EON,
        _ => LogicalOp::BICS,
    }
}

fn decode_cond_select_op(op_bit: bool, o2_bit: bool) -> CondSelectOp {
    match (op_bit, o2_bit) {
        (false, false) => CondSelectOp::CSEL,
        (false, true) => CondSelectOp::CSINC,
        (true, false) => CondSelectOp::CSINV,
        (true, true) => CondSelectOp::CSNEG,
    }
}

fn decode_extend(b: u32) -> ExtendType {
    match b & 7 {
        0 => ExtendType::UXTB,
        1 => ExtendType::UXTH,
        2 => ExtendType::UXTW,
        3 => ExtendType::UXTX,
        4 => ExtendType::SXTB,
        5 => ExtendType::SXTH,
        6 => ExtendType::SXTW,
        _ => ExtendType::SXTX,
    }
}

fn decode_mem_width(b: u32) -> MemWidth {
    match b & 3 {
        0 => MemWidth::B8,
        1 => MemWidth::H16,
        2 => MemWidth::W32,
        _ => MemWidth::X64,
    }
}

fn decode_atomic_op(opc: u32) -> AtomicOp {
    match opc & 7 {
        0 => AtomicOp::ADD,
        1 => AtomicOp::CLR,
        2 => AtomicOp::EOR,
        3 => AtomicOp::SET,
        4 => AtomicOp::SMAX,
        5 => AtomicOp::SMIN,
        6 => AtomicOp::UMAX,
        _ => AtomicOp::UMIN,
    }
}

fn decode_simd_load_store_type(size_bits: u32, opc: u32) -> Option<(bool, SimdMemSize, u32)> {
    match (size_bits, opc) {
        (0, 0) => Some((false, SimdMemSize::B8, 0)),
        (0, 1) => Some((true, SimdMemSize::B8, 0)),
        (1, 0) => Some((false, SimdMemSize::H16, 1)),
        (1, 1) => Some((true, SimdMemSize::H16, 1)),
        (2, 0) => Some((false, SimdMemSize::S32, 2)),
        (2, 1) => Some((true, SimdMemSize::S32, 2)),
        (3, 0) => Some((false, SimdMemSize::D64, 3)),
        (3, 1) => Some((true, SimdMemSize::D64, 3)),
        (0, 2) => Some((false, SimdMemSize::Q128, 4)),
        (0, 3) => Some((true, SimdMemSize::Q128, 4)),
        _ => None,
    }
}

fn decode_bitmasks(imm_n: bool, imms: u32, immr: u32) -> Option<u64> {
    let levels: u32 = if imm_n {
        63
    } else if (imms & (1 << 5)) == 0 {
        31
    } else if (imms & (1 << 4)) == 0 {
        15
    } else if (imms & (1 << 3)) == 0 {
        7
    } else if (imms & (1 << 2)) == 0 {
        3
    } else if (imms & (1 << 1)) == 0 {
        1
    } else {
        0
    };
    let s = imms & levels;
    if s == levels || (immr & (!levels & 0x3f)) != 0 {
        return None;
    }
    let r = immr & levels;
    let elem_ones: u64 = (2u64.wrapping_shl(s)).wrapping_sub(1);
    let elem_mask: u64 = (2u64.wrapping_shl(levels)).wrapping_sub(1);
    let elem_rot: u64 = if r == 0 {
        elem_ones
    } else {
        let shl_amt = (levels - r + 1) & 0x3f;
        ((elem_ones.wrapping_shr(r)) | (elem_ones.wrapping_shl(shl_amt))) & elem_mask
    };
    let r2 = if levels <= 1 { elem_rot | (elem_rot << 2) } else { elem_rot };
    let r4 = if levels <= 3 { r2 | (r2 << 4) } else { r2 };
    let r8 = if levels <= 7 { r4 | (r4 << 8) } else { r4 };
    let r16 = if levels <= 15 { r8 | (r8 << 16) } else { r8 };
    let r32 = if levels <= 31 { r16 | (r16 << 32) } else { r16 };
    Some(r32)
}

fn mk_load_store(size_bits: u32, opc: u32, rt: Reg, addr: AddrMode) -> Option<Instr> {
    match (size_bits, opc) {
        (0, 0) => Some(Instr::Str { mw: MemWidth::B8, rt, addr }),
        (0, 1) => Some(Instr::Ldr { rw: RegWidth::W32, mw: MemWidth::B8, signed: false, rt, addr }),
        (0, 2) => Some(Instr::Ldr { rw: RegWidth::W64, mw: MemWidth::B8, signed: true, rt, addr }),
        (0, 3) => Some(Instr::Ldr { rw: RegWidth::W32, mw: MemWidth::B8, signed: true, rt, addr }),
        (1, 0) => Some(Instr::Str { mw: MemWidth::H16, rt, addr }),
        (1, 1) => Some(Instr::Ldr { rw: RegWidth::W32, mw: MemWidth::H16, signed: false, rt, addr }),
        (1, 2) => Some(Instr::Ldr { rw: RegWidth::W64, mw: MemWidth::H16, signed: true, rt, addr }),
        (1, 3) => Some(Instr::Ldr { rw: RegWidth::W32, mw: MemWidth::H16, signed: true, rt, addr }),
        (2, 0) => Some(Instr::Str { mw: MemWidth::W32, rt, addr }),
        (2, 1) => Some(Instr::Ldr { rw: RegWidth::W32, mw: MemWidth::W32, signed: false, rt, addr }),
        (2, 2) => Some(Instr::Ldr { rw: RegWidth::W64, mw: MemWidth::W32, signed: true, rt, addr }),
        (3, 0) => Some(Instr::Str { mw: MemWidth::X64, rt, addr }),
        (3, 1) => Some(Instr::Ldr { rw: RegWidth::W64, mw: MemWidth::X64, signed: false, rt, addr }),
        _ => None,
    }
}

/// Decode one 32-bit little-endian AArch64 word into our leaf `Instr` AST.
pub fn decode_leaf_word(w: u32, off: usize) -> Result<Instr> {
    let sf = bit(w, 31);
    let width = if sf { RegWidth::W64 } else { RegWidth::W32 };

    // 1. NOP
    if w == 0xd503_201f {
        return Ok(Instr::Nop);
    }
    // 2b. Non-NOP HINT #imm (YIELD/WFE/WFI/SEV/SEVL/BTI/PAC hints)
    if (w & 0xffff_f01f) == 0xd503_201f {
        return Ok(Instr::Hint {
            imm: bits(w, 5, 7) as u8,
        });
    }
    // 3. PC-rel. addressing: ADR / ADRP (bits[28:24] == 10000)
    if (w & 0x1f00_0000) == 0x1000_0000 {
        let is_page = bit(w, 31);
        let immlo = bits(w, 29, 2) as u64;
        let immhi = bits(w, 5, 19) as u64;
        let imm21 = (immhi << 2) | immlo;
        let offset = if is_page {
            sign_extend(imm21, 21).wrapping_shl(12)
        } else {
            sign_extend(imm21, 21)
        };
        let rd = Reg::from_zr(bits(w, 0, 5));
        return Ok(Instr::Adr {
            is_page,
            rd,
            imm: offset as i64,
        });
    }
    // 4. Add/sub imm
    if (w & 0x1f80_0000) == 0x1100_0000 {
        let op = decode_add_sub_op(bit(w, 30), bit(w, 29));
        let shift12 = bit(w, 22);
        let imm12 = bits(w, 10, 12) as u16;
        let rn = Reg::from_sp(bits(w, 5, 5));
        let rd_bits = bits(w, 0, 5);
        let rd = if op.sets_flags() {
            Reg::from_zr(rd_bits)
        } else {
            Reg::from_sp(rd_bits)
        };
        return Ok(Instr::AddSubImm { w: width, op, rd, rn, imm12, shift12 });
    }
    // 5. Logical imm
    if (w & 0x1f80_0000) == 0x1200_0000 {
        let opc = bits(w, 29, 2);
        let imm_n = bit(w, 22);
        let immr = bits(w, 16, 6);
        let imms = bits(w, 10, 6);
        let rn = Reg::from_zr(bits(w, 5, 5));
        let rd_bits = bits(w, 0, 5);
        if !sf && imm_n {
            bail!("invalid 32-bit logicalImm N=1 at +{:#x}: {:#010x}", off, w);
        }
        let Some(mask) = decode_bitmasks(imm_n, imms, immr) else {
            bail!("invalid logicalImm bitmask at +{:#x}: {:#010x}", off, w);
        };
        let op = decode_logical_op(opc, false);
        let rd = if opc == 3 {
            Reg::from_zr(rd_bits)
        } else {
            Reg::from_sp(rd_bits)
        };
        return Ok(Instr::LogicalImm { w: width, op, rd, rn, mask });
    }
    // 6. Move wide
    if (w & 0x1f80_0000) == 0x1280_0000 {
        let opc = bits(w, 29, 2);
        let hw_bits = bits(w, 21, 2);
        let imm16 = bits(w, 5, 16) as u16;
        let rd = Reg::from_zr(bits(w, 0, 5));
        if !sf && hw_bits >= 2 {
            bail!("invalid 32-bit moveWide hw at +{:#x}: {:#010x}", off, w);
        }
        let op = match opc {
            0 => MoveWideOp::MOVN,
            2 => MoveWideOp::MOVZ,
            3 => MoveWideOp::MOVK,
            _ => bail!("invalid moveWide opc at +{:#x}: {:#010x}", off, w),
        };
        return Ok(Instr::MoveWide {
            w: width,
            op,
            rd,
            imm16,
            hw: (hw_bits * 16) as u8,
        });
    }
    // 7. Bitfield: SBFM / BFM / UBFM
    if (w & 0x1f80_0000) == 0x1300_0000 {
        let opc = bits(w, 29, 2);
        let n_bit = bit(w, 22);
        let immr = bits(w, 16, 6) as u8;
        let imms = bits(w, 10, 6) as u8;
        let rn = Reg::from_zr(bits(w, 5, 5));
        let rd = Reg::from_zr(bits(w, 0, 5));
        if n_bit == sf && (sf || (immr < 32 && imms < 32)) {
            let op = match opc {
                0 => Some(BitfieldOp::SBFM),
                1 => Some(BitfieldOp::BFM),
                2 => Some(BitfieldOp::UBFM),
                _ => None,
            };
            if let Some(op) = op {
                return Ok(Instr::Bitfield { w: width, op, rd, rn, immr, imms });
            }
        }
    }
    // 8. Extract: EXTR / ROR (bits[30:23] == 00100111 and bit[21] == 0)
    if (w & 0x7f80_0000) == 0x1380_0000 {
        let n_bit = bit(w, 22);
        let o0 = bit(w, 21);
        let rm = Reg::from_zr(bits(w, 16, 5));
        let lsb = bits(w, 10, 6) as u8;
        let rn = Reg::from_zr(bits(w, 5, 5));
        let rd = Reg::from_zr(bits(w, 0, 5));
        if sf == n_bit && !o0 && (sf || lsb < 32) {
            return Ok(Instr::Extr { w: width, rd, rn, rm, lsb });
        }
    }
    // 9. B / BL
    if (w & 0x7c00_0000) == 0x1400_0000 {
        let imm26 = bits(w, 0, 26) as u64;
        let offset = sign_extend(imm26, 26).wrapping_shl(2);
        if bit(w, 31) {
            return Ok(Instr::Bl(offset));
        } else {
            return Ok(Instr::B(offset));
        }
    }
    // 10. CBZ / CBNZ
    if (w & 0x7e00_0000) == 0x3400_0000 {
        let is_nz = bit(w, 24);
        let imm19 = bits(w, 5, 19) as u64;
        let imm = sign_extend(imm19, 19).wrapping_shl(2);
        let rt = Reg::from_zr(bits(w, 0, 5));
        return Ok(Instr::Cbz { w: width, is_nz, rt, imm });
    }
    // 11. TBZ / TBNZ
    if (w & 0x7e00_0000) == 0x3600_0000 {
        let b5 = bit(w, 31);
        let is_nz = bit(w, 24);
        let b40 = bits(w, 19, 5) as u8;
        let bit_pos = if b5 { 32 + b40 } else { b40 };
        let imm14 = bits(w, 5, 14) as u64;
        let imm = sign_extend(imm14, 14).wrapping_shl(2);
        let tbz_w = if b5 { RegWidth::W64 } else { RegWidth::W32 };
        let rt = Reg::from_zr(bits(w, 0, 5));
        return Ok(Instr::Tbz { w: tbz_w, is_nz, rt, bit: bit_pos, imm });
    }
    // 12. B.cond
    if (w & 0xff00_0010) == 0x5400_0000 {
        let imm19 = bits(w, 5, 19) as u64;
        let imm = sign_extend(imm19, 19).wrapping_shl(2);
        let cond = decode_cond(bits(w, 0, 4));
        return Ok(Instr::BCond(cond, imm));
    }
    // 13. Unconditional branch (register): BR / BLR / RET
    if (w & 0xff9f_fc1f) == 0xd61f_0000 {
        let rn = Reg::from_zr(bits(w, 5, 5));
        match bits(w, 21, 2) {
            0 => return Ok(Instr::Br(rn)),
            1 => return Ok(Instr::Blr(rn)),
            2 => return Ok(Instr::Ret(rn)),
            _ => {}
        }
    }
    // 14. Logical shifted register
    if (w & 0x1f00_0000) == 0x0a00_0000 {
        let opc = bits(w, 29, 2);
        let sh = decode_shift(bits(w, 22, 2));
        let n = bit(w, 21);
        let rm = Reg::from_zr(bits(w, 16, 5));
        let amt = bits(w, 10, 6) as u8;
        let rn = Reg::from_zr(bits(w, 5, 5));
        let rd = Reg::from_zr(bits(w, 0, 5));
        if !sf && amt >= 32 {
            bail!("invalid 32-bit logicalShift amt at +{:#x}: {:#010x}", off, w);
        }
        return Ok(Instr::LogicalShift {
            w: width,
            op: decode_logical_op(opc, n),
            rd,
            rn,
            rm,
            sh,
            amt,
        });
    }
    // 15. Add/sub shifted register
    if (w & 0x1f20_0000) == 0x0b00_0000 {
        let op = decode_add_sub_op(bit(w, 30), bit(w, 29));
        let sh_bits = bits(w, 22, 2);
        if sh_bits == 3 {
            bail!("reserved ROR in addSubShift at +{:#x}: {:#010x}", off, w);
        }
        let sh = decode_shift(sh_bits);
        let rm = Reg::from_zr(bits(w, 16, 5));
        let amt = bits(w, 10, 6) as u8;
        let rn = Reg::from_zr(bits(w, 5, 5));
        let rd = Reg::from_zr(bits(w, 0, 5));
        if !sf && amt >= 32 {
            bail!("invalid 32-bit addSubShift amt at +{:#x}: {:#010x}", off, w);
        }
        return Ok(Instr::AddSubShift { w: width, op, rd, rn, rm, sh, amt });
    }
    // 16. Add/sub extended register (bits[28:21] == 01011001, bits[23:22] == 00)
    if (w & 0x1fe0_0000) == 0x0b20_0000 {
        let set_flags = bit(w, 29);
        let op = decode_add_sub_op(bit(w, 30), set_flags);
        let rm = Reg::from_zr(bits(w, 16, 5));
        let ext = decode_extend(bits(w, 13, 3));
        let shift = bits(w, 10, 3) as u8;
        let rn = Reg::from_sp(bits(w, 5, 5));
        let rd_bits = bits(w, 0, 5);
        if shift > 4 {
            bail!(
                "invalid addSubExt shift {} at +{:#x}: {:#010x}",
                shift,
                off,
                w
            );
        }
        let rd = if set_flags {
            Reg::from_zr(rd_bits)
        } else {
            Reg::from_sp(rd_bits)
        };
        return Ok(Instr::AddSubExt {
            w: width,
            op,
            set_flags,
            rd,
            rn,
            rm,
            ext,
            shift,
        });
    }
    // 17. Add/subtract (with carry): ADC / ADCS / SBC / SBCS / NGC / NGCS
    if (w & 0x1fe0_fc00) == 0x1a00_0000 {
        let op = decode_add_sub_op(bit(w, 30), bit(w, 29));
        let rm = Reg::from_zr(bits(w, 16, 5));
        let rn = Reg::from_zr(bits(w, 5, 5));
        let rd = Reg::from_zr(bits(w, 0, 5));
        return Ok(Instr::AddSubCarry {
            w: width,
            op,
            rd,
            rn,
            rm,
        });
    }
    // 18. Conditional compare (register / immediate): CCMP / CCMN
    if (w & 0x3fe0_0410) == 0x3a40_0000 {
        let is_sub = bit(w, 30);
        let is_imm = bit(w, 11);
        let rm_or_imm = bits(w, 16, 5);
        let cond = decode_cond(bits(w, 12, 4));
        let rn = Reg::from_zr(bits(w, 5, 5));
        let nzcv = bits(w, 0, 4) as u8;
        if is_imm {
            return Ok(Instr::CondCompareImm {
                w: width,
                is_sub,
                rn,
                imm5: rm_or_imm as u8,
                nzcv,
                cond,
            });
        } else {
            return Ok(Instr::CondCompareReg {
                w: width,
                is_sub,
                rn,
                rm: Reg::from_zr(rm_or_imm),
                nzcv,
                cond,
            });
        }
    }
    // 19. Conditional select
    if (w & 0x3fe0_0800) == 0x1a80_0000 {
        let op = decode_cond_select_op(bit(w, 30), bit(w, 10));
        let rm = Reg::from_zr(bits(w, 16, 5));
        let cond = decode_cond(bits(w, 12, 4));
        let rn = Reg::from_zr(bits(w, 5, 5));
        let rd = Reg::from_zr(bits(w, 0, 5));
        return Ok(Instr::CondSelect { w: width, op, rd, rn, rm, cond });
    }
    // 20. Data processing (1 source): RBIT / REV16 / REV32 / REV / CLZ / CLS
    if (w & 0x7fff_0000) == 0x5ac0_0000 {
        let opcode = bits(w, 10, 6);
        let rn = Reg::from_zr(bits(w, 5, 5));
        let rd = Reg::from_zr(bits(w, 0, 5));
        let decoded_dp1 = match opcode {
            0 => Some((width, DataProc1Op::RBIT)),
            1 => Some((width, DataProc1Op::REV16)),
            2 => {
                if sf {
                    Some((RegWidth::W64, DataProc1Op::REV32))
                } else {
                    Some((RegWidth::W32, DataProc1Op::REV))
                }
            }
            3 => {
                if sf {
                    Some((RegWidth::W64, DataProc1Op::REV))
                } else {
                    None
                }
            }
            4 => Some((width, DataProc1Op::CLZ)),
            5 => Some((width, DataProc1Op::CLS)),
            _ => None,
        };
        if let Some((w_op, op)) = decoded_dp1 {
            return Ok(Instr::DataProc1 { w: w_op, op, rd, rn });
        }
    }
    // 21. Data processing (2 source): UDIV / SDIV / LSLV / LSRV / ASRV / RORV
    if (w & 0x7fe0_0000) == 0x1ac0_0000 {
        let rm = Reg::from_zr(bits(w, 16, 5));
        let opcode = bits(w, 10, 6);
        let rn = Reg::from_zr(bits(w, 5, 5));
        let rd = Reg::from_zr(bits(w, 0, 5));
        let op = match opcode {
            2 => Some(DataProc2Op::UDIV),
            3 => Some(DataProc2Op::SDIV),
            8 => Some(DataProc2Op::LSLV),
            9 => Some(DataProc2Op::LSRV),
            10 => Some(DataProc2Op::ASRV),
            11 => Some(DataProc2Op::RORV),
            _ => None,
        };
        if let Some(op) = op {
            return Ok(Instr::DataProc2 {
                w: width,
                op,
                rd,
                rn,
                rm,
            });
        }
    }
    // 22. Data processing (3 source): MADD / MSUB / SMADDL / SMSUBL / SMULH / UMADDL / UMSUBL / UMULH
    if (w & 0x7f00_0000) == 0x1b00_0000 {
        let op31 = bits(w, 21, 3);
        let o0 = bit(w, 15);
        let rm = Reg::from_zr(bits(w, 16, 5));
        let ra_bits = bits(w, 10, 5);
        let ra = Reg::from_zr(ra_bits);
        let rn = Reg::from_zr(bits(w, 5, 5));
        let rd = Reg::from_zr(bits(w, 0, 5));
        match (sf, op31, o0) {
            (_, 0, false) => {
                return Ok(Instr::DataProc3 { w: width, op: DataProc3Op::MADD, rd, rn, rm, ra });
            }
            (_, 0, true) => {
                return Ok(Instr::DataProc3 { w: width, op: DataProc3Op::MSUB, rd, rn, rm, ra });
            }
            (true, 1, false) => {
                return Ok(Instr::DataProc3 { w: RegWidth::W64, op: DataProc3Op::SMADDL, rd, rn, rm, ra });
            }
            (true, 1, true) => {
                return Ok(Instr::DataProc3 { w: RegWidth::W64, op: DataProc3Op::SMSUBL, rd, rn, rm, ra });
            }
            (true, 2, false) if ra_bits == 0b11111 => {
                return Ok(Instr::DataProc3 {
                    w: RegWidth::W64,
                    op: DataProc3Op::SMULH,
                    rd,
                    rn,
                    rm,
                    ra: Reg::Xzr,
                });
            }
            (true, 5, false) => {
                return Ok(Instr::DataProc3 { w: RegWidth::W64, op: DataProc3Op::UMADDL, rd, rn, rm, ra });
            }
            (true, 5, true) => {
                return Ok(Instr::DataProc3 { w: RegWidth::W64, op: DataProc3Op::UMSUBL, rd, rn, rm, ra });
            }
            (true, 6, false) if ra_bits == 0b11111 => {
                return Ok(Instr::DataProc3 {
                    w: RegWidth::W64,
                    op: DataProc3Op::UMULH,
                    rd,
                    rn,
                    rm,
                    ra: Reg::Xzr,
                });
            }
            _ => {}
        }
    }
    // 23. Load/store register pair: LDP / LDPSW / STP (bits[29:25] == 10100)
    if (w & 0x3e00_0000) == 0x2800_0000 {
        let opc = bits(w, 30, 2);
        let mode_bits = bits(w, 23, 2);
        let is_load = bit(w, 22);
        let imm7 = bits(w, 15, 7) as u64;
        let rt2_bits = bits(w, 10, 5);
        let rn_bits = bits(w, 5, 5);
        let rt1_bits = bits(w, 0, 5);
        let scale = if opc == 2 { 3 } else { 2 };
        let offset = sign_extend(imm7, 7).wrapping_shl(scale);
        let rn = Reg::from_sp(rn_bits);
        let rt1 = Reg::from_zr(rt1_bits);
        let rt2 = Reg::from_zr(rt2_bits);
        let addr = match mode_bits {
            1 => Some(AddrMode::PostIndex(rn, offset)),
            2 => Some(AddrMode::Offset(rn, offset)),
            3 => Some(AddrMode::PreIndex(rn, offset)),
            _ => None,
        };
        let wb_overlap =
            (mode_bits == 1 || mode_bits == 3) && rn_bits != 31 && (rt1_bits == rn_bits || rt2_bits == rn_bits);
        let load_pair_overlap = is_load && rt1_bits == rt2_bits;
        if let Some(addr) = addr {
            if !wb_overlap && !load_pair_overlap {
                match (opc, is_load) {
                    (0, true) => return Ok(Instr::Ldp { w: RegWidth::W32, signed: false, rt1, rt2, addr }),
                    (0, false) => return Ok(Instr::Stp { w: RegWidth::W32, rt1, rt2, addr }),
                    (1, true) => return Ok(Instr::Ldp { w: RegWidth::W64, signed: true, rt1, rt2, addr }),
                    (2, true) => return Ok(Instr::Ldp { w: RegWidth::W64, signed: false, rt1, rt2, addr }),
                    (2, false) => return Ok(Instr::Stp { w: RegWidth::W64, rt1, rt2, addr }),
                    _ => {}
                }
            }
        }
    }
    // 23b. Prefetch memory (unsigned immediate) `PRFM <prfop>, [Xn|SP, #pimm]`
    if (w & 0xffc0_0000) == 0xf980_0000 {
        let imm12 = bits(w, 10, 12) as u64;
        let offset = imm12 << 3;
        let rn = Reg::from_sp(bits(w, 5, 5));
        let prfop = bits(w, 0, 5) as u8;
        return Ok(Instr::Prfm {
            prfop,
            addr: AddrMode::Offset(rn, offset),
        });
    }
    // 23c. Prefetch memory (unscaled `PRFUM` and register offset `PRFM`)
    if (w & 0xffe0_0c00) == 0xf880_0000 {
        let imm9 = bits(w, 12, 9) as u64;
        let rn = Reg::from_sp(bits(w, 5, 5));
        let prfop = bits(w, 0, 5) as u8;
        return Ok(Instr::Prfm {
            prfop,
            addr: AddrMode::UnscaledOffset(rn, sign_extend(imm9, 9)),
        });
    }
    if (w & 0xffe0_0c00) == 0xf8a0_0800 {
        let ext_bits = bits(w, 13, 3);
        if (ext_bits & 2) != 0 {
            let rm = Reg::from_zr(bits(w, 16, 5));
            let ext = decode_extend(ext_bits);
            let amount = if bit(w, 12) { 3 } else { 0 };
            let rn = Reg::from_sp(bits(w, 5, 5));
            let prfop = bits(w, 0, 5) as u8;
            return Ok(Instr::Prfm {
                prfop,
                addr: AddrMode::RegOffset(rn, rm, ext, amount),
            });
        }
    }
    // 23d. LSE Atomic RMW (`LD<op>*`, `ST<op>*`, `SWP*`) and `LDAPR{B,H}`
    if (w & 0x3f20_0c00) == 0x3820_0000 {
        let sz = decode_mem_width(bits(w, 30, 2));
        let acq = bit(w, 23);
        let rel = bit(w, 22);
        let rs_bits = bits(w, 16, 5);
        let o3 = bit(w, 15);
        let opc = bits(w, 12, 3);
        let rn = Reg::from_sp(bits(w, 5, 5));
        let rt = Reg::from_zr(bits(w, 0, 5));
        if !o3 {
            return Ok(Instr::AtomicRmw {
                op: decode_atomic_op(opc),
                sz,
                acq,
                rel,
                rs: Reg::from_zr(rs_bits),
                rn,
                rt,
            });
        } else if opc == 0 {
            return Ok(Instr::AtomicRmw {
                op: AtomicOp::SWP,
                sz,
                acq,
                rel,
                rs: Reg::from_zr(rs_bits),
                rn,
                rt,
            });
        } else if opc == 4 && acq && !rel && rs_bits == 31 {
            return Ok(Instr::Ldapr { sz, rn, rt });
        }
        bail!("unsupported LSE atomic encoding at +{:#x}: {:#010x}", off, w);
    }
    // 24. Load/store unsigned immediate
    if (w & 0x3f00_0000) == 0x3900_0000 {
        let size_bits = bits(w, 30, 2);
        let opc = bits(w, 22, 2);
        let imm12 = bits(w, 10, 12) as u64;
        let rn = Reg::from_sp(bits(w, 5, 5));
        let rt = Reg::from_zr(bits(w, 0, 5));
        let offset = imm12 << size_bits;
        if let Some(inst) = mk_load_store(size_bits, opc, rt, AddrMode::Offset(rn, offset)) {
            return Ok(inst);
        }
    }
    // 25. Load/store unscaled / pre-index / post-index / register offset
    if (w & 0x3f00_0000) == 0x3800_0000 {
        let size_bits = bits(w, 30, 2);
        let opc = bits(w, 22, 2);
        let rn_bits = bits(w, 5, 5);
        let rt_bits = bits(w, 0, 5);
        let rn = Reg::from_sp(rn_bits);
        let rt = Reg::from_zr(rt_bits);
        if !bit(w, 21) {
            let imm9 = bits(w, 12, 9) as u64;
            let offset = sign_extend(imm9, 9);
            let mode2 = bits(w, 10, 2);
            let wb_overlap = (mode2 == 1 || mode2 == 3) && rn_bits != 31 && rt_bits == rn_bits;
            if !wb_overlap {
                let addr = match mode2 {
                    0 => Some(AddrMode::UnscaledOffset(rn, offset)),
                    1 => Some(AddrMode::PostIndex(rn, offset)),
                    3 => Some(AddrMode::PreIndex(rn, offset)),
                    _ => None,
                };
                if let Some(a) = addr {
                    if let Some(inst) = mk_load_store(size_bits, opc, rt, a) {
                        return Ok(inst);
                    }
                }
            }
        } else if bits(w, 10, 2) == 2 {
            let rm = Reg::from_zr(bits(w, 16, 5));
            let ext_bits = bits(w, 13, 3);
            let s_bit = bit(w, 12);
            if (ext_bits & 2) != 0 && !(size_bits == 0 && s_bit) {
                let amount = if s_bit { size_bits as u8 } else { 0 };
                let a = AddrMode::RegOffset(rn, rm, decode_extend(ext_bits), amount);
                if let Some(inst) = mk_load_store(size_bits, opc, rt, a) {
                    return Ok(inst);
                }
            }
        }
    }
    // 25b. Prefetch memory (literal): PRFM (bits[29:24] == 011000, opc == 11)
    if (w & 0x3f00_0000) == 0x1800_0000 && bits(w, 30, 2) == 3 {
        let imm19 = bits(w, 5, 19) as u64;
        let offset = sign_extend(imm19, 19).wrapping_shl(2);
        let prfop = bits(w, 0, 5) as u8;
        return Ok(Instr::PrfmLit { prfop, offset });
    }
    // 26a. Load-Acquire / Store-Release register (`LDAR*`, `STLR*`)
    if (w & 0x3fbf_fc00) == 0x089f_fc00 {
        let sz = decode_mem_width(bits(w, 30, 2));
        let is_load = bit(w, 22);
        let rn = Reg::from_sp(bits(w, 5, 5));
        let rt = Reg::from_zr(bits(w, 0, 5));
        return Ok(Instr::LdarStlr { sz, is_load, rn, rt });
    }
    // 26b. Load-Exclusive register (`LDXR*`, `LDAXR*`)
    if (w & 0x3fff_7c00) == 0x085f_7c00 {
        let sz = decode_mem_width(bits(w, 30, 2));
        let acq = bit(w, 15);
        let rn = Reg::from_sp(bits(w, 5, 5));
        let rt = Reg::from_zr(bits(w, 0, 5));
        return Ok(Instr::Ldxr { sz, acq, rn, rt });
    }
    // 26c. Store-Exclusive register (`STXR*`, `STLXR*`)
    if (w & 0x3fe0_7c00) == 0x0800_7c00 {
        let rs_bits = bits(w, 16, 5);
        let rn_bits = bits(w, 5, 5);
        let rt_bits = bits(w, 0, 5);
        if rs_bits == rt_bits || (rs_bits == rn_bits && rn_bits != 31) {
            bail!(
                "CONSTRAINED UNPREDICTABLE STXR overlap at +{:#x}: {:#010x}",
                off,
                w
            );
        }
        let sz = decode_mem_width(bits(w, 30, 2));
        let rel = bit(w, 15);
        let rs = Reg::from_zr(rs_bits);
        let rn = Reg::from_sp(rn_bits);
        let rt = Reg::from_zr(rt_bits);
        return Ok(Instr::Stxr { sz, rel, rs, rn, rt });
    }
    // 26f. Compare-and-swap (`CAS{A}{L}{B,H}`)
    if (w & 0x3fa0_7c00) == 0x08a0_7c00 {
        let sz = decode_mem_width(bits(w, 30, 2));
        let acq = bit(w, 22);
        let rel = bit(w, 15);
        let rs = Reg::from_zr(bits(w, 16, 5));
        let rn = Reg::from_sp(bits(w, 5, 5));
        let rt = Reg::from_zr(bits(w, 0, 5));
        return Ok(Instr::Cas {
            sz,
            acq,
            rel,
            rs,
            rn,
            rt,
        });
    }
    // 28. Memory Barrier (`DMB`, `DSB`, `ISB`, `CLREX`)
    if (w & 0xffff_f01f) == 0xd503_301f {
        let crm = bits(w, 8, 4) as u8;
        let op2 = bits(w, 5, 3) as u8;
        if matches!(op2, 2 | 4 | 5 | 6) {
            return Ok(Instr::Barrier { crm, op2 });
        }
    }
    // 29. SIMD/FP Load/Store Pair (`LDP`, `STP` S/D/Q)
    if (w & 0x3e00_0000) == 0x2c00_0000 {
        let opc = bits(w, 30, 2);
        let mode_bits = bits(w, 23, 2);
        let is_load = bit(w, 22);
        let sz_scale = match opc {
            0 => Some((SimdMemSize::S32, 2u32)),
            1 => Some((SimdMemSize::D64, 3u32)),
            2 => Some((SimdMemSize::Q128, 4u32)),
            _ => None,
        };
        if let Some((sz, scale)) = sz_scale {
            let imm7 = bits(w, 15, 7) as u64;
            let offset = sign_extend(imm7, 7).wrapping_shl(scale);
            let vt2 = bits(w, 10, 5) as u8;
            let rn = Reg::from_sp(bits(w, 5, 5));
            let vt1 = bits(w, 0, 5) as u8;
            let addr = match mode_bits {
                1 => Some(AddrMode::PostIndex(rn, offset)),
                2 => Some(AddrMode::Offset(rn, offset)),
                3 => Some(AddrMode::PreIndex(rn, offset)),
                _ => None,
            };
            if let Some(addr) = addr {
                if is_load {
                    if vt1 != vt2 {
                        return Ok(Instr::LdpSimd { sz, vt1, vt2, addr });
                    }
                } else {
                    return Ok(Instr::StpSimd { sz, vt1, vt2, addr });
                }
            }
        }
    }
    // 30. SIMD/FP load/store unsigned immediate
    if (w & 0x3f00_0000) == 0x3d00_0000 {
        let size_bits = bits(w, 30, 2);
        let opc = bits(w, 22, 2);
        let imm12 = bits(w, 10, 12) as u64;
        let rn = Reg::from_sp(bits(w, 5, 5));
        let vt = bits(w, 0, 5) as u8;
        if let Some((is_load, sz, scale)) = decode_simd_load_store_type(size_bits, opc) {
            let addr = AddrMode::Offset(rn, imm12 << scale);
            return Ok(if is_load {
                Instr::LdrSimd { sz, vt, addr }
            } else {
                Instr::StrSimd { sz, vt, addr }
            });
        }
    }
    // 31. SIMD/FP load/store unscaled / pre-index / post-index / register offset
    if (w & 0x3f00_0000) == 0x3c00_0000 {
        let size_bits = bits(w, 30, 2);
        let opc = bits(w, 22, 2);
        let rn = Reg::from_sp(bits(w, 5, 5));
        let vt = bits(w, 0, 5) as u8;
        if let Some((is_load, sz, scale)) = decode_simd_load_store_type(size_bits, opc) {
            let addr = if !bit(w, 21) {
                let imm9 = bits(w, 12, 9) as u64;
                let offset = sign_extend(imm9, 9);
                match bits(w, 10, 2) {
                    0 => Some(AddrMode::UnscaledOffset(rn, offset)),
                    1 => Some(AddrMode::PostIndex(rn, offset)),
                    3 => Some(AddrMode::PreIndex(rn, offset)),
                    _ => None,
                }
            } else if bits(w, 10, 2) == 2 {
                let rm = Reg::from_zr(bits(w, 16, 5));
                let ext_bits = bits(w, 13, 3);
                let s_bit = bit(w, 12);
                if (ext_bits & 2) != 0 && !(scale == 0 && s_bit) {
                    let amount = if s_bit { scale as u8 } else { 0 };
                    Some(AddrMode::RegOffset(rn, rm, decode_extend(ext_bits), amount))
                } else {
                    None
                }
            } else {
                None
            };
            if let Some(addr) = addr {
                return Ok(if is_load {
                    Instr::LdrSimd { sz, vt, addr }
                } else {
                    Instr::StrSimd { sz, vt, addr }
                });
            }
        }
    }
    // 31b. SIMD `LD1`-`LD4` / `ST1`-`ST4` (multiple structures, no-offset / post-index)
    if (w & 0xbfbf_0000) == 0x0c00_0000 || (w & 0xbfa0_0000) == 0x0c80_0000 {
        let is_load = bit(w, 22);
        let q = bit(w, 30);
        let size = bits(w, 10, 2) as u8;
        let rn = Reg::from_sp(bits(w, 5, 5));
        let post_idx = bit(w, 23);
        let rm = bits(w, 16, 5) as u8;
        let vt = bits(w, 0, 5) as u8;
        match bits(w, 12, 4) {
            7 => {
                return Ok(Instr::SimdLdSt1Multi {
                    is_load,
                    q,
                    size,
                    nregs: 1,
                    rn,
                    post_idx,
                    rm,
                    vt,
                });
            }
            10 => {
                return Ok(Instr::SimdLdSt1Multi {
                    is_load,
                    q,
                    size,
                    nregs: 2,
                    rn,
                    post_idx,
                    rm,
                    vt,
                });
            }
            6 => {
                return Ok(Instr::SimdLdSt1Multi {
                    is_load,
                    q,
                    size,
                    nregs: 3,
                    rn,
                    post_idx,
                    rm,
                    vt,
                });
            }
            2 => {
                return Ok(Instr::SimdLdSt1Multi {
                    is_load,
                    q,
                    size,
                    nregs: 4,
                    rn,
                    post_idx,
                    rm,
                    vt,
                });
            }
            8 if !(size == 3 && !q) => {
                return Ok(Instr::SimdLdStMulti {
                    is_load,
                    q,
                    size,
                    selem: 2,
                    rn,
                    post_idx,
                    rm,
                    vt,
                });
            }
            4 if !(size == 3 && !q) => {
                return Ok(Instr::SimdLdStMulti {
                    is_load,
                    q,
                    size,
                    selem: 3,
                    rn,
                    post_idx,
                    rm,
                    vt,
                });
            }
            0 if !(size == 3 && !q) => {
                return Ok(Instr::SimdLdStMulti {
                    is_load,
                    q,
                    size,
                    selem: 4,
                    rn,
                    post_idx,
                    rm,
                    vt,
                });
            }
            _ => bail!("unsupported SIMD multi-structure load/store at +{:#x}: {:#010x}", off, w),
        }
    }
    // 31c. SIMD `LD1R` (replicate single element to all lanes)
    if (w & 0xbfff_f000) == 0x0d40_c000 || (w & 0xbfe0_f000) == 0x0dc0_c000 {
        return Ok(Instr::SimdLd1r {
            q: bit(w, 30),
            size: bits(w, 10, 2) as u8,
            rn: Reg::from_sp(bits(w, 5, 5)),
            post_idx: bit(w, 23),
            rm: bits(w, 16, 5) as u8,
            vt: bits(w, 0, 5) as u8,
        });
    }
    // 31d. SIMD `LD4R` (replicate four consecutive elements across four registers)
    if (w & 0xbfff_f000) == 0x0d60_e000 || (w & 0xbfe0_f000) == 0x0de0_e000 {
        return Ok(Instr::SimdLd4r {
            q: bit(w, 30),
            size: bits(w, 10, 2) as u8,
            rn: Reg::from_sp(bits(w, 5, 5)),
            post_idx: bit(w, 23),
            rm: bits(w, 16, 5) as u8,
            vt: bits(w, 0, 5) as u8,
        });
    }
    // 32. SIMD `LD1`–`LD4` / `ST1`–`ST4` single structure (no-offset or post-indexed)
    if (w & 0xbf9f_0000) == 0x0d00_0000 || (w & 0xbf80_0000) == 0x0d80_0000 {
        let q = bit(w, 30);
        let post_idx = bit(w, 23);
        let is_load = bit(w, 22);
        let r_bit = bit(w, 21);
        let rm = bits(w, 16, 5) as u8;
        let opcode = bits(w, 13, 3) as u8;
        let scale = (opcode >> 1) & 3;
        let s_bit = bit(w, 12);
        let size = bits(w, 10, 2) as u8;
        let rn = Reg::from_sp(bits(w, 5, 5));
        let vt = bits(w, 0, 5) as u8;
        if valid_simd_ld_st_single(scale, s_bit, size) {
            let selem = (if (opcode & 1) != 0 { 2 } else { 0 }) + (if r_bit { 1 } else { 0 }) + 1;
            if selem == 1 {
                if !is_load && post_idx {
                    return Ok(Instr::St1SinglePost {
                        q,
                        rm,
                        opcode,
                        s_bit,
                        size,
                        rn,
                        vt,
                    });
                }
                return Ok(Instr::SimdLdSt1Single {
                    is_load,
                    q,
                    post_idx,
                    rm,
                    opcode,
                    s_bit,
                    size,
                    rn,
                    vt,
                });
            }
            return Ok(Instr::SimdLdStSingle {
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
            });
        }
        bail!("unsupported SIMD single-structure load/store at +{:#x}: {:#010x}", off, w);
    }
    // 34. Floating-point / GPR transfer (FMOV x, d / w, s / d, x)
    if (w & 0x7f20_fc00) == 0x1e20_0000 {
        return Ok(Instr::FmovGprVec {
            sf,
            ftype: bits(w, 22, 2) as u8,
            rmode: bits(w, 19, 2) as u8,
            opcode: bits(w, 16, 3) as u8,
            rn: bits(w, 5, 5) as u8,
            rd: bits(w, 0, 5) as u8,
        });
    }
    // 35. AdvSIMD modified immediate / shift by immediate
    if (w & 0x9f80_0400) == 0x0f00_0400 {
        return Ok(Instr::SimdImmShift {
            q: bit(w, 30),
            op: bit(w, 29),
            immh: bits(w, 19, 4) as u8,
            immb: bits(w, 16, 3) as u8,
            opcode: bits(w, 11, 5) as u8,
            rn: bits(w, 5, 5) as u8,
            rd: bits(w, 0, 5) as u8,
        });
    }
    // 35b. AdvSIMD table lookup `TBL` / `TBX`
    if (w & 0xbfe0_8c00) == 0x0e00_0000 {
        return Ok(Instr::SimdTbl {
            q: bit(w, 30),
            rm: bits(w, 16, 5) as u8,
            len: bits(w, 13, 2) as u8,
            is_tbx: bit(w, 12),
            rn: bits(w, 5, 5) as u8,
            rd: bits(w, 0, 5) as u8,
        });
    }
    // 35c. AdvSIMD scalar pairwise `ADDP Dd, Vn.2D`
    if (w & 0xffff_fc00) == 0x5ef1_b800 {
        return Ok(Instr::SimdAddpScalar {
            rn: bits(w, 5, 5) as u8,
            rd: bits(w, 0, 5) as u8,
        });
    }
    // 35d. AdvSIMD scalar duplicate element `DUP <V><d>, <Vn>.<T>[<index>]`
    if (w & 0xffe0_fc00) == 0x5e00_0400 {
        let imm5 = bits(w, 16, 5) as u8;
        if (imm5 & 0xf) != 0 {
            return Ok(Instr::SimdDupScalar {
                imm5,
                rn: bits(w, 5, 5) as u8,
                rd: bits(w, 0, 5) as u8,
            });
        }
        bail!("invalid simdDupScalar imm5=0 at +{:#x}: {:#010x}", off, w);
    }
    // 35e. AdvSIMD scalar shift left by immediate `SHL Dd, Dn, #shift`
    if (w & 0xffc0_fc00) == 0x5f40_5400 {
        return Ok(Instr::SimdShlScalar {
            shift: bits(w, 16, 6) as u8,
            rn: bits(w, 5, 5) as u8,
            rd: bits(w, 0, 5) as u8,
        });
    }
    // 36. AdvSIMD copy / DUP / INS / UMOV / SMOV
    if (w & 0x9fe0_8400) == 0x0e00_0400 {
        return Ok(Instr::SimdInsDup {
            q: bit(w, 30),
            op: bit(w, 29),
            imm5: bits(w, 16, 5) as u8,
            imm4: bits(w, 11, 4) as u8,
            rn: bits(w, 5, 5) as u8,
            rd: bits(w, 0, 5) as u8,
        });
    }
    // 37. AdvSIMD three same
    if (w & 0x9f20_0400) == 0x0e20_0400 {
        return Ok(Instr::SimdThreeSame {
            q: bit(w, 30),
            u: bit(w, 29),
            size: bits(w, 22, 2) as u8,
            rm: bits(w, 16, 5) as u8,
            opcode: bits(w, 11, 5) as u8,
            rn: bits(w, 5, 5) as u8,
            rd: bits(w, 0, 5) as u8,
        });
    }
    // 38. AdvSIMD two-reg misc
    if (w & 0x9f3e_0c00) == 0x0e20_0800 {
        return Ok(Instr::SimdTwoRegMisc {
            q: bit(w, 30),
            u: bit(w, 29),
            size: bits(w, 22, 2) as u8,
            opcode: bits(w, 12, 5) as u8,
            rn: bits(w, 5, 5) as u8,
            rd: bits(w, 0, 5) as u8,
        });
    }
    // 39. AdvSIMD across lanes
    if (w & 0x9f3e_0c00) == 0x0e30_0800 {
        return Ok(Instr::SimdAcrossLanes {
            q: bit(w, 30),
            u: bit(w, 29),
            size: bits(w, 22, 2) as u8,
            opcode: bits(w, 12, 5) as u8,
            rn: bits(w, 5, 5) as u8,
            rd: bits(w, 0, 5) as u8,
        });
    }
    // 40. AdvSIMD permute (`UZP1`, `TRN1`, `ZIP1`, `UZP2`, `TRN2`, `ZIP2`)
    if (w & 0xbf20_8c00) == 0x0e00_0800 {
        return Ok(Instr::SimdPermute {
            q: bit(w, 30),
            size: bits(w, 22, 2) as u8,
            rm: bits(w, 16, 5) as u8,
            opcode: bits(w, 12, 3) as u8,
            rn: bits(w, 5, 5) as u8,
            rd: bits(w, 0, 5) as u8,
        });
    }
    // 41. AdvSIMD extract (`EXT`)
    if (w & 0xbfe0_8400) == 0x2e00_0000 {
        return Ok(Instr::SimdExt {
            q: bit(w, 30),
            rm: bits(w, 16, 5) as u8,
            imm4: bits(w, 11, 4) as u8,
            rn: bits(w, 5, 5) as u8,
            rd: bits(w, 0, 5) as u8,
        });
    }
    // 41b. AdvSIMD polynomial multiply long (`PMULL` / `PMULL2`)
    if (w & 0xbf20_fc00) == 0x0e20_e000 {
        let size = bits(w, 22, 2) as u8;
        if size == 0 || size == 3 {
            return Ok(Instr::SimdPmull {
                q: bit(w, 30),
                is64: size == 3,
                rm: bits(w, 16, 5) as u8,
                rn: bits(w, 5, 5) as u8,
                rd: bits(w, 0, 5) as u8,
            });
        }
        bail!("invalid simdPmull size={} at +{:#x}: {:#010x}", size, off, w);
    }
    // 41b2. AdvSIMD three different
    if (w & 0x9f20_0c00) == 0x0e20_0000 {
        let size = bits(w, 22, 2) as u8;
        let opcode = bits(w, 12, 4) as u8;
        if valid_simd_three_diff(size, opcode) {
            return Ok(Instr::SimdThreeDiff {
                q: bit(w, 30),
                u: bit(w, 29),
                size,
                rm: bits(w, 16, 5) as u8,
                opcode,
                rn: bits(w, 5, 5) as u8,
                rd: bits(w, 0, 5) as u8,
            });
        }
        bail!(
            "unsupported simdThreeDiff size={} opcode={} at +{:#x}: {:#010x}",
            size,
            opcode,
            off,
            w
        );
    }

    bail!("unsupported leaf instruction at +{:#x}: {:#010x}", off, w)
}

pub fn valid_simd_ld_st_single(scale: u8, s_bit: bool, size: u8) -> bool {
    scale == 0b00
        || (scale == 0b01 && (size & 1) == 0)
        || (scale == 0b10 && (size == 0b00 || (size == 0b01 && !s_bit)))
}

pub fn valid_simd_ld_st1_single(opcode: u8, s_bit: bool, size: u8) -> bool {
    opcode == 0b000
        || (opcode == 0b010 && (size & 1) == 0)
        || (opcode == 0b100 && (size == 0b00 || (size == 0b01 && !s_bit)))
}

pub fn valid_simd_three_diff(size: u8, opcode: u8) -> bool {
    size != 3 && (opcode <= 8 || opcode == 10 || opcode == 12)
}
