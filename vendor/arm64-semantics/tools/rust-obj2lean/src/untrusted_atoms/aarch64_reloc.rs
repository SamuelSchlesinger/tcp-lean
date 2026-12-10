// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Pure AArch64 instruction word encoders, decoders, and relocation range predicates
//! (`[OUTSIDE TCB]`).
//!
//! Mirrors the word-patching and range-checking definitions in `Arm64/Trusted/Object/Reloc.lean`
//! and `ProofLib/Core/ObjUnit.lean` (`AtomSep.ObjLink`).

use crate::trusted_common::RelocKind;

/// AArch64 `NOP` instruction encoding (`0xd503201f`).
pub const NOP: u32 = 0xd503_201f;

/// First instruction of an `ld.lld` `__AArch64AbsLongThunk_<sym>` veneer: `ldr x16, #8`.
pub const ABS_LONG_THUNK_LDR_X16: u32 = 0x5800_0050;

/// Second instruction of an `ld.lld` `__AArch64AbsLongThunk_<sym>` veneer: `br x16`.
pub const ABS_LONG_THUNK_BR_X16: u32 = 0xd61f_0200;

pub fn is_adrp(w: u32) -> bool {
    w & 0x9f00_0000 == 0x9000_0000
}

pub fn is_adr(w: u32) -> bool {
    w & 0x9f00_0000 == 0x1000_0000
}

pub fn is_add_imm64(w: u32) -> bool {
    w & 0xffc0_0000 == 0x9100_0000
}

pub fn is_ldr64_unsigned(w: u32) -> bool {
    w & 0xffc0_0000 == 0xf940_0000
}

pub fn is_uncond_branch_or_call(w: u32) -> bool {
    let op = w & 0xfc00_0000;
    op == 0x1400_0000 || op == 0x9400_0000
}

pub fn is_uncond_b(w: u32) -> bool {
    w & 0xfc00_0000 == 0x1400_0000
}

pub fn adr_template(rd: u32) -> u32 {
    0x1000_0000 | (rd & 0x1f)
}

pub fn page_of(x: u64) -> u64 {
    x & !0xfff
}

pub fn word_of_bytes_le(bytes: &[u8], off: usize) -> u32 {
    let mut b = [0u8; 4];
    for (i, slot) in b.iter_mut().enumerate() {
        *slot = bytes.get(off + i).copied().unwrap_or(0);
    }
    u32::from_le_bytes(b)
}

pub fn u64_of_bytes_le(bytes: &[u8], off: usize) -> u64 {
    let mut b = [0u8; 8];
    for (i, slot) in b.iter_mut().enumerate() {
        *slot = bytes.get(off + i).copied().unwrap_or(0);
    }
    u64::from_le_bytes(b)
}

/// 16-byte `ld.lld` `__AArch64AbsLongThunk` byte sequence targeting `target`.
pub fn abs_long_thunk_bytes(target: u64) -> [u8; 16] {
    let mut out = [0u8; 16];
    out[0..4].copy_from_slice(&ABS_LONG_THUNK_LDR_X16.to_le_bytes());
    out[4..8].copy_from_slice(&ABS_LONG_THUNK_BR_X16.to_le_bytes());
    out[8..16].copy_from_slice(&target.to_le_bytes());
    out
}

pub fn branch_word(w: u32, place: u64, target: u64) -> u32 {
    (w & 0xfc00_0000) | ((target.wrapping_sub(place) >> 2) as u32 & 0x03ff_ffff)
}

pub fn adrp_word(w: u32, place: u64, target: u64) -> u32 {
    let pg = page_of(target).wrapping_sub(page_of(place));
    (w & 0x9f00_001f) | ((((pg >> 12) as u32) & 0x3) << 29) | ((((pg >> 14) as u32) & 0x7ffff) << 5)
}

pub fn adr_word(w: u32, place: u64, target: u64) -> u32 {
    let d = target.wrapping_sub(place);
    (w & 0x9f00_001f) | (((d as u32) & 0x3) << 29) | ((((d >> 2) as u32) & 0x7ffff) << 5)
}

pub fn lo12_word(scale: u32, w: u32, target: u64) -> u32 {
    (w & 0xffc0_03ff) | (((((target & 0xfff) >> scale) as u32) & 0xfff) << 10)
}

pub fn ldr_to_add_word(w: u32) -> u32 {
    (w & 0x0000_03ff) | 0x9100_0000
}

pub fn tlsie_movz_word(w: u32, tpoff: u64) -> u32 {
    let hi16 = ((tpoff >> 16) as u32) & 0xffff;
    0xd2a0_0000 | (hi16 << 5) | (w & 0x1f)
}

pub fn tlsie_movk_word(w: u32, tpoff: u64) -> u32 {
    let lo16 = (tpoff as u32) & 0xffff;
    0xf280_0000 | (lo16 << 5) | (w & 0x1f)
}

pub fn imm19_word(w: u32, place: u64, target: u64) -> u32 {
    let d = target.wrapping_sub(place);
    (w & 0xff00_001f) | ((((d >> 2) as u32) & 0x7ffff) << 5)
}

pub fn tstbr14_word(w: u32, place: u64, target: u64) -> u32 {
    let d = target.wrapping_sub(place);
    (w & 0xfff8_001f) | ((((d >> 2) as u32) & 0x3fff) << 5)
}

pub fn tlsdesc_adr_page21_word(target: u64) -> u32 {
    0xd2a0_0000 | ((((target >> 16) as u32) & 0xffff) << 5)
}

pub fn tlsdesc_ld64_lo12_word(target: u64) -> u32 {
    0xf280_0000 | (((target as u32) & 0xffff) << 5)
}

pub fn tprel_hi12_word(w: u32, target: u64) -> u32 {
    (w & 0xffc0_03ff) | ((((target >> 12) as u32) & 0xfff) << 10)
}

pub fn movw_signed_word(shift: u32, w: u32, target: u64) -> u32 {
    if (target as i64) >= 0 {
        let imm16 = ((target >> shift) as u32) & 0xffff;
        (w & 0x7fe0_001f) | 0xd280_0000 | (imm16 << 5)
    } else {
        let inv = !target;
        let imm16 = ((inv >> shift) as u32) & 0xffff;
        (w & 0x3fe0_001f) | 0x9280_0000 | (imm16 << 5)
    }
}

pub fn movw_nc_word(shift: u32, w: u32, target: u64) -> u32 {
    (w & 0xffe0_001f) | ((((target >> shift) as u32) & 0xffff) << 5)
}

/// Patch 32-bit instruction word `w` at `place` for relocation `kind` targeting `target`
/// (`Arm64.Obj.patchRelocWord`).
pub fn patch_reloc_word(kind: RelocKind, w: u32, place: u64, target: u64) -> u32 {
    use RelocKind::*;
    match kind {
        Call26 | Jump26 => branch_word(w, place, target),
        AdrpHi21 | AdrpHi21Nc | AdrGotPage | TlsieAdrGottprelPage21 => adrp_word(w, place, target),
        AddLo12 | Ldst8Lo12 | TlsleAddTprelLo12 | TlsleAddTprelLo12Nc | TlsleLdst8TprelLo12Nc => {
            lo12_word(0, w, target)
        }
        Ldst16Lo12 | TlsleLdst16TprelLo12Nc => lo12_word(1, w, target),
        Ldst32Lo12 | TlsleLdst32TprelLo12Nc => lo12_word(2, w, target),
        Ldst64Lo12 | Ld64GotLo12Nc | TlsieLd64GottprelLo12Nc | TlsleLdst64TprelLo12Nc => {
            lo12_word(3, w, target)
        }
        Ldst128Lo12 | TlsleLdst128TprelLo12Nc => lo12_word(4, w, target),
        Condbr19 | LdPrelLo19 => imm19_word(w, place, target),
        Tstbr14 => tstbr14_word(w, place, target),
        AdrPrelLo21 => adr_word(w, place, target),
        Prel32 => target.wrapping_sub(place) as u32,
        TlsdescAdrPage21 => tlsdesc_adr_page21_word(target),
        TlsdescLd64Lo12 => tlsdesc_ld64_lo12_word(target),
        TlsdescAddLo12 | TlsdescCall => NOP,
        TlsleAddTprelHi12 => tprel_hi12_word(w, target),
        TlsleMovwTprelG1 => movw_signed_word(16, w, target),
        TlsleMovwTprelG1Nc => movw_nc_word(16, w, target),
        TlsleMovwTprelG0 => movw_signed_word(0, w, target),
        TlsleMovwTprelG0Nc => movw_nc_word(0, w, target),
        Abs64 | Abs32 => w,
    }
}

fn in_signed(d: u64, lo: i64, hi: i64) -> bool {
    let d = d as i64;
    lo <= d && d < hi
}

pub fn branch_in_range(place: u64, target: u64) -> bool {
    let d = target.wrapping_sub(place);
    d % 4 == 0 && in_signed(d, -(1 << 27), 1 << 27)
}

pub fn adrp_in_range(place: u64, target: u64) -> bool {
    in_signed(
        page_of(target).wrapping_sub(page_of(place)),
        -(1 << 32),
        1 << 32,
    )
}

pub fn adr_in_range(place: u64, target: u64) -> bool {
    in_signed(target.wrapping_sub(place), -(1 << 20), 1 << 20)
}

pub fn imm19_in_range(place: u64, target: u64) -> bool {
    let d = target.wrapping_sub(place);
    d % 4 == 0 && in_signed(d, -(1 << 20), 1 << 20)
}

pub fn tstbr14_in_range(place: u64, target: u64) -> bool {
    let d = target.wrapping_sub(place);
    d % 4 == 0 && in_signed(d, -(1 << 15), 1 << 15)
}

pub fn prel32_in_range(place: u64, target: u64) -> bool {
    in_signed(target.wrapping_sub(place), -(1 << 31), 1 << 31)
}

pub fn lo12_aligned(scale: u32, target: u64) -> bool {
    target & ((1u64 << scale) - 1) == 0
}

pub fn tls_ie_in_range(target: u64) -> bool {
    target < (1u64 << 32)
}

/// Range check for relocation `kind` at `place` targeting `target` (`Arm64.Obj.CodeRelocInRange`).
pub fn code_reloc_in_range(kind: RelocKind, place: u64, target: u64) -> bool {
    use RelocKind::*;
    match kind {
        Call26 | Jump26 => branch_in_range(place, target),
        AdrpHi21 | AdrGotPage | TlsieAdrGottprelPage21 => adrp_in_range(place, target),
        AdrpHi21Nc | AddLo12 | Ldst8Lo12 | TlsleAddTprelLo12Nc | TlsleLdst8TprelLo12Nc
        | TlsleMovwTprelG1Nc | TlsleMovwTprelG0Nc => true,
        Ldst16Lo12 | TlsleLdst16TprelLo12Nc => lo12_aligned(1, target),
        Ldst32Lo12 | TlsleLdst32TprelLo12Nc => lo12_aligned(2, target),
        Ldst64Lo12 | Ld64GotLo12Nc | TlsieLd64GottprelLo12Nc | TlsleLdst64TprelLo12Nc => {
            lo12_aligned(3, target)
        }
        Ldst128Lo12 | TlsleLdst128TprelLo12Nc => lo12_aligned(4, target),
        Condbr19 | LdPrelLo19 => imm19_in_range(place, target),
        Tstbr14 => tstbr14_in_range(place, target),
        AdrPrelLo21 => adr_in_range(place, target),
        Prel32 => prel32_in_range(place, target),
        TlsdescAdrPage21 | TlsdescLd64Lo12 | TlsdescAddLo12 | TlsdescCall => {
            in_signed(target, 0, 1 << 32)
        }
        TlsleAddTprelHi12 => in_signed(target, 0, 1 << 24),
        TlsleAddTprelLo12 => in_signed(target, 0, 1 << 12),
        TlsleMovwTprelG1 => in_signed(target, -(1 << 32), 1 << 32),
        TlsleMovwTprelG0 => in_signed(target, -(1 << 16), 1 << 16),
        Abs64 | Abs32 => false,
    }
}

/// Decode the target address of a `B` or `BL` word `w` executed at `pc`.
pub fn decode_branch26_target(pc: u64, w: u32) -> Option<u64> {
    if !is_uncond_branch_or_call(w) {
        return None;
    }
    let imm26 = (w & 0x03ff_ffff) as i64;
    let signed = ((imm26 << 38) >> 38) * 4;
    Some(pc.wrapping_add(signed as u64))
}

/// Decode the 4 KiB page target of an `ADRP` word `w` executed at `pc`.
pub fn decode_adrp_page(pc: u64, w: u32) -> Option<u64> {
    if !is_adrp(w) {
        return None;
    }
    let immlo = ((w >> 29) & 0x3) as i64;
    let immhi = ((w >> 5) & 0x7ffff) as i64;
    let imm21 = (immhi << 2) | immlo;
    let signed_pages = (imm21 << 43) >> 43;
    Some(page_of(pc).wrapping_add((signed_pages << 12) as u64))
}

/// Decode the byte target of an `ADR` word `w` executed at `pc`.
pub fn decode_adr_target(pc: u64, w: u32) -> Option<u64> {
    if !is_adr(w) {
        return None;
    }
    let immlo = ((w >> 29) & 0x3) as i64;
    let immhi = ((w >> 5) & 0x7ffff) as i64;
    let imm21 = (immhi << 2) | immlo;
    let signed = (imm21 << 43) >> 43;
    Some(pc.wrapping_add(signed as u64))
}

/// Extract the unshifted 12-bit unsigned immediate (`bits [21:10]`) scaled by `scale`.
pub fn decode_lo12_scaled(w: u32, scale: u32) -> u64 {
    (((w >> 10) & 0xfff) as u64) << scale
}
