/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Pure.Bytes
public import ProofLib.BV.Flags
import ProofLib.Pure.Bytes

/-!
# Narrow `LowIR` Bit-Vector & Flag Normal Forms (`VDec.IR.BV`)
Focused width-cast, mask, and AArch64 flag normal-form lemmas plus the narrow `ir_bv` tactic.
-/

public section
set_option autoImplicit false
namespace VDec.IR
open Arm64 AtomSep

protected theorem truncate32_zeroExtend64 (x : BitVec 32) : (x.zeroExtend 64).truncate 32 = x :=
  BitVec.eq_of_toNat_eq (by
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide : 2 ^ 32 < 2 ^ 64)), Nat.mod_eq_of_lt x.isLt])

theorem zeroExtend64_truncate32_of_lt {x : BitVec 64} (h : x.toNat < 2 ^ 32) :
    (x.truncate 32).zeroExtend 64 = x :=
  BitVec.eq_of_toNat_eq (by
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt x.isLt])

theorem truncate32_ofNat64 (n : Nat) : (BitVec.ofNat 64 n).truncate 32 = BitVec.ofNat 32 n :=
  BitVec.eq_of_toNat_eq (by
    simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    exact Nat.mod_mod_of_dvd n (by decide))

theorem zeroExtend64_ofNat32 {n : Nat} (h : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).zeroExtend 64 = BitVec.ofNat 64 n :=
  BitVec.eq_of_toNat_eq (by
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h,
      Nat.mod_eq_of_lt (Nat.lt_trans h (by decide : 2 ^ 32 < 2 ^ 64))])

theorem zeroExtend32_ofNat8 {n : Nat} (h : n < 2 ^ 8) :
    (BitVec.ofNat 8 n).zeroExtend 32 = BitVec.ofNat 32 n :=
  BitVec.eq_of_toNat_eq (by
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h,
      Nat.mod_eq_of_lt (Nat.lt_trans h (by decide : 2 ^ 8 < 2 ^ 32))])

theorem truncate8_zeroExtend32 (x : BitVec 8) : (x.zeroExtend 32).truncate 8 = x :=
  BitVec.eq_of_toNat_eq (by
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide : 2 ^ 8 < 2 ^ 32)), Nat.mod_eq_of_lt x.isLt])

theorem truncate16_zeroExtend32 (x : BitVec 16) : (x.zeroExtend 32).truncate 16 = x :=
  BitVec.eq_of_toNat_eq (by
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide : 2 ^ 16 < 2 ^ 32)), Nat.mod_eq_of_lt x.isLt])

theorem and_mask_of_lt {w : Nat} {x : BitVec w} {k : Nat} (hk : k < w) (hx : x.toNat < 2 ^ k) :
    x &&& BitVec.ofNat w (2 ^ k - 1) = x := by
  have _ := hk; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and,
    Nat.testBit_two_pow_sub_one]
  by_cases hik : i < k
  · simp only [decide_eq_true hik, Bool.and_true]
  · have hx0 : x.getLsbD i = false := by
      rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))]; rfl
    simp only [hx0, Bool.false_and]

theorem toNat_zeroExtend_eq {w1 w2 : Nat} (hle : w1 ≤ w2) (x : BitVec w1) :
    (x.zeroExtend w2).toNat = x.toNat := by
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hle))

theorem toNat_truncate_of_lt {w1 w2 : Nat} {x : BitVec w1} (h : x.toNat < 2 ^ w2) :
    (x.truncate w2).toNat = x.toNat := by
  simp only [BitVec.truncate, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt h

theorem conditionHolds_CC_subPState_toNat {w : Nat} (a b : BitVec w) :
    ConditionHolds .CC (subPState a b) = decide (a.toNat < b.toNat) := by
  simp only [conditionHolds_CC_subPState, BitVec.lt_def]
theorem conditionHolds_CS_subPState_toNat {w : Nat} (a b : BitVec w) :
    ConditionHolds .CS (subPState a b) = decide (b.toNat ≤ a.toNat) := by
  simp only [conditionHolds_CS_subPState, BitVec.le_def]
theorem conditionHolds_HI_subPState_toNat {w : Nat} (a b : BitVec w) :
    ConditionHolds .HI (subPState a b) = decide (b.toNat < a.toNat) := by
  simp only [conditionHolds_HI_subPState, BitVec.lt_def]
theorem conditionHolds_LS_subPState_toNat {w : Nat} (a b : BitVec w) :
    ConditionHolds .LS (subPState a b) = decide (a.toNat ≤ b.toNat) := by
  simp only [conditionHolds_LS_subPState, BitVec.le_def]
theorem conditionHolds_EQ_logicalPState_decide {w : Nat} (r : BitVec w) :
    ConditionHolds .EQ (logicalPState r) = decide (r = 0#w) := by
  rw [conditionHolds_EQ_logicalPState, Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]
theorem conditionHolds_NE_logicalPState_decide {w : Nat} (r : BitVec w) :
    ConditionHolds .NE (logicalPState r) = decide (r ≠ 0#w) := by
  rw [conditionHolds_NE_logicalPState, Bool.eq_iff_iff]; simp only [bne_iff_ne, decide_eq_true_eq]
theorem subPState_c_eq_decide {w : Nat} (a b : BitVec w) :
    (subPState a b).c = decide (b.toNat ≤ a.toNat) := conditionHolds_CS_subPState_toNat a b

/-- Signed `LE` on `subPState (a.zeroExtend 32) b` for an 8-bit `a` and non-negative 32-bit `b`
    reduces directly to `decide (a.toNat ≤ b.toNat)`. -/
theorem conditionHolds_LE_subPState_zeroExtend32_u8 (a : BitVec 8) (b : BitVec 32)
    (hb : b.toNat < 2 ^ 31 := by decide) :
    ConditionHolds .LE (subPState (a.zeroExtend 32) b) = decide (a.toNat ≤ b.toNat) := by
  rw [conditionHolds_LE_subPState, BitVec.sle_eq_decide]
  have ha : (a.zeroExtend 32).toNat = a.toNat := toNat_zeroExtend_eq (by decide) a
  have ha_int : (a.zeroExtend 32).toInt = Int.ofNat a.toNat := by
    rw [BitVec.toInt_eq_toNat_cond, ha, ite_eq_left (by have := a.isLt; omega)]; rfl
  have hb_int : b.toInt = Int.ofNat b.toNat := by
    rw [BitVec.toInt_eq_toNat_cond, ite_eq_left (by omega)]; rfl
  rw [ha_int, hb_int]; simp

/-- Signed `LE` on `subPState b (a.zeroExtend 32)` for non-negative 32-bit `b` and 8-bit `a`. -/
theorem conditionHolds_LE_subPState_u8_right (b : BitVec 32) (a : BitVec 8)
    (hb : b.toNat < 2 ^ 31 := by decide) :
    ConditionHolds .LE (subPState b (a.zeroExtend 32)) = decide (b.toNat ≤ a.toNat) := by
  rw [conditionHolds_LE_subPState, BitVec.sle_eq_decide]
  have ha : (a.zeroExtend 32).toNat = a.toNat := toNat_zeroExtend_eq (by decide) a
  have ha_int : (a.zeroExtend 32).toInt = Int.ofNat a.toNat := by
    rw [BitVec.toInt_eq_toNat_cond, ha, ite_eq_left (by have := a.isLt; omega)]; rfl
  have hb_int : b.toInt = Int.ofNat b.toNat := by
    rw [BitVec.toInt_eq_toNat_cond, ite_eq_left (by omega)]; rfl
  rw [ha_int, hb_int]; simp

/-- Signed `LE` on `subPState` of two 8-bit values zero-extended to 32 bits. -/
theorem conditionHolds_LE_subPState_zeroExtend32_u8_u8 (a b : BitVec 8) :
    ConditionHolds .LE (subPState (a.zeroExtend 32) (b.zeroExtend 32)) =
      decide (a.toNat ≤ b.toNat) := by
  have hb : (b.zeroExtend 32).toNat < 2 ^ 31 := by
    rw [toNat_zeroExtend_eq (by decide) b]; have := b.isLt; omega
  rw [conditionHolds_LE_subPState_zeroExtend32_u8 a (b.zeroExtend 32) hb,
    toNat_zeroExtend_eq (by decide) b]

/-- 64-bit `SBFM` (`SXTW`, `immr = 0, imms = 31`) reduces to `(src.truncate 32).signExtend 64`. -/
theorem evalBitfield_w64_sbfm_sxtw (dst src : BitVec 64) :
    Arm64.evalBitfield .W64 .SBFM dst src 0 31 = (src.truncate 32).signExtend 64 := by
  unfold Arm64.evalBitfield
  simp only [show (31 : Nat) % 64 = 31 from rfl, show (31 : Nat) + 1 ≠ 64 by decide,
    Nat.zero_mod, Nat.sub_zero, Nat.zero_le,
    show (Arm64.BitfieldOp.SBFM == Arm64.BitfieldOp.UBFM) = false from rfl,
    show (Arm64.BitfieldOp.SBFM == Arm64.BitfieldOp.SBFM) = true from rfl,
    Bool.false_and, Bool.true_and, Bool.false_eq_true, beq_iff_eq, ↓reduceIte,
    BitVec.ushiftRight_zero]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
    BitVec.getLsbD_signExtend, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.msb_eq_getLsbD_last]
  have hmask : (Nat.shiftLeft 1 (31 + 1) - 1).testBit i = decide (i < 32) := by
    have hEq : Nat.shiftLeft 1 (31 + 1) - 1 = 2 ^ 32 - 1 := by decide
    rw [hEq, Nat.testBit_two_pow_sub_one]
  rw [hmask]
  by_cases hlt : i < 32
  · simp [hlt]
  · cases hsign : src.getLsbD 31
    · simp [hlt]
    · have hff : (18446744073709551615#64).getLsbD i = true := by
        have hEq : (18446744073709551615#64 : BitVec 64) = BitVec.allOnes 64 := rfl
        rw [hEq, BitVec.getLsbD_allOnes]
        exact decide_eq_true hi
      simp [hlt, hff]

/-! ## Byte-Level Roundtrip, Extract, Bitfield, Sub-Word Shift, & `fmovHiD` Lemmas -/

private theorem leBytes16_getElem (v : BitVec 16) {i : Nat} (hi : i < 2) :
    (leBytes16 v)[i]'(by simp [leBytes16]; omega) = v.extractLsb' (8 * i) 8 := by
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl

private theorem leBytes32_getElem (v : BitVec 32) {i : Nat} (hi : i < 4) :
    (leBytes32 v)[i]'(by simp [leBytes32]; omega) = v.extractLsb' (8 * i) 8 := by
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

private theorem leBytes64_getElem (v : BitVec 64) {i : Nat} (hi : i < 8) :
    (leBytes64 v)[i]'(by simp [leBytes64]; omega) = v.extractLsb' (8 * i) 8 := by
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl

/-- Re-encoding the low 16 bytes of `bs` decoded via `word128OfBytesLE` recovers `bs.take 16`. -/
theorem leBytes128_word128OfBytesLE_take16 (bs : List (BitVec 8)) (hlen : 16 ≤ bs.length) :
    leBytes128 (word128OfBytesLE (bs.take 16) 0) = bs.take 16 := by
  have h16 : 0 + 16 ≤ (bs.take 16).length := by simp; omega
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE h16, List.drop_zero, List.take_take]
  simp

/-- Re-encoding the high 16 bytes of a 32-byte list `bs` decoded via `word128OfBytesLE` recovers
    `bs.drop 16`. -/
theorem leBytes128_word128OfBytesLE_drop16 (bs : List (BitVec 8)) (hlen : bs.length = 32) :
    leBytes128 (word128OfBytesLE (bs.drop 16) 0) = bs.drop 16 := by
  have h16 : 0 + 16 ≤ (bs.drop 16).length := by simp [hlen]
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE h16, List.drop_zero,
    List.take_of_length_le (by simp [hlen])]

/-- Re-encoding a 32-byte list split into two 128-bit little-endian halves recovers `bs`. -/
theorem leBytes128_word128OfBytesLE_pair (bs : List (BitVec 8)) (hlen : bs.length = 32) :
    leBytes128 (word128OfBytesLE (bs.take 16) 0) ++ leBytes128 (word128OfBytesLE (bs.drop 16) 0) =
      bs := by
  rw [leBytes128_word128OfBytesLE_take16 bs (by omega),
    leBytes128_word128OfBytesLE_drop16 bs hlen, List.take_append_drop]

/-- Byte-aligned 64-bit `EXTR` (`((hi ++ lo) >>> (8 * k)).truncate 64`) shifts the concatenated
    16-byte little-endian stream `leBytes64 lo ++ leBytes64 hi` by `k` bytes. -/
theorem leBytes64_extr64_byte (hi lo : BitVec 64) {k : Nat} (hk : k < 8) :
    leBytes64 (((hi ++ lo) >>> (8 * k)).truncate 64) =
      ((leBytes64 lo ++ leBytes64 hi).drop k).take 8 := by
  apply List.ext_getElem
  · simp [leBytes64]; omega
  · intro i h1 h2
    have hi8 : i < 8 := by simpa [leBytes64] using h1
    rw [leBytes64_getElem _ hi8, List.getElem_take, List.getElem_drop]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, hj, decide_true, Bool.true_and,
      show 8 * i + j < 64 by omega]
    by_cases hki : k + i < 8
    · rw [List.getElem_append_left (by simp [leBytes64]; omega), leBytes64_getElem lo hki]
      have hidx : 8 * k + (8 * i + j) = 8 * (k + i) + j := by omega
      have hlt64 : 8 * (k + i) + j < 64 := by omega
      rw [hidx]; simp [hlt64, hj]
    · rw [List.getElem_append_right (by simp [leBytes64]; omega)]
      have hsub8 : k + i - (leBytes64 lo).length < 8 := by simp [leBytes64]; omega
      rw [leBytes64_getElem hi hsub8]
      have hge64 : ¬ (8 * k + (8 * i + j) < 64) := by omega
      have hidx : 8 * k + (8 * i + j) - 64 = 8 * (k + i - (leBytes64 lo).length) + j := by
        simp [leBytes64]; omega
      simp [hge64, hidx, hj]

/-- Byte-aligned 64-bit `EXTR` over two adjacent little-endian 64-bit loads from `bs` at `off`
    and `off + 8` equals a single 64-bit little-endian load at `off + k`. -/
theorem extr64_byte_word64OfBytesLE (bs : List (BitVec 8)) {off k : Nat} (hk : k < 8)
    (hbnd : off + 16 ≤ bs.length) :
    ((word64OfBytesLE bs (off + 8) ++ word64OfBytesLE bs off) >>> (8 * k)).truncate 64 =
      word64OfBytesLE bs (off + k) := by
  have hbytes :
      leBytes64 (((word64OfBytesLE bs (off + 8) ++ word64OfBytesLE bs off) >>> (8 * k)).truncate 64) =
        leBytes64 (word64OfBytesLE bs (off + k)) := by
    rw [leBytes64_extr64_byte _ _ hk,
      AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]
    have h16 : (bs.drop off).take 8 ++ (bs.drop (off + 8)).take 8 = (bs.drop off).take 16 := by
      have h := List.take_add (l := bs.drop off) (i := 8) (j := 8)
      rw [List.drop_drop] at h
      exact h.symm
    rw [h16, List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
  have hdec := congrArg (fun l => word64OfBytesLE l 0) hbytes
  simpa only [AtomSep.Pure.word64OfBytesLE_leBytes64] using hdec

private theorem shiftLeft_one_eq_two_pow (k : Nat) : Nat.shiftLeft 1 k = 2 ^ k := by
  change 1 <<< k = 2 ^ k
  rw [Nat.shiftLeft_eq, Nat.one_mul]

private theorem bfm32_beq_ubfm : (Arm64.BitfieldOp.BFM == Arm64.BitfieldOp.UBFM) = false := rfl
private theorem bfm32_beq_sbfm : (Arm64.BitfieldOp.BFM == Arm64.BitfieldOp.SBFM) = false := rfl

private theorem evalBitfield_w32_bfm_ge_trunc32 (dst src : BitVec 32) {immr imms : Nat}
    (h : imms % 32 ≥ immr % 32) :
    (Arm64.evalBitfield .W32 .BFM (dst.zeroExtend 64) (src.zeroExtend 64) immr imms).truncate 32 =
      (dst &&& ~~~(BitVec.ofNat 32 (2 ^ (imms % 32 - immr % 32 + 1) - 1))) |||
        ((src >>> (immr % 32)) &&&
          BitVec.ofNat 32 (2 ^ (imms % 32 - immr % 32 + 1) - 1)) := by
  unfold Arm64.evalBitfield
  simp only [bfm32_beq_ubfm, bfm32_beq_sbfm, Bool.false_and, Bool.false_eq_true, ↓reduceIte, h,
    shiftLeft_one_eq_two_pow, VDec.IR.truncate32_zeroExtend64]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat,
    Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.true_and, show i < 64 by omega]
  by_cases hsh : immr % 32 + i < 32
  · simp [hsh, show immr % 32 + i < 64 by omega]
  · have : imms % 32 < 32 := Nat.mod_lt _ (by decide)
    simp [show ¬(i < imms % 32 - immr % 32 + 1) by omega]

private theorem evalBitfield_w32_bfm_lt_trunc32 (dst src : BitVec 32) {immr imms : Nat}
    (h : imms % 32 < immr % 32) :
    (Arm64.evalBitfield .W32 .BFM (dst.zeroExtend 64) (src.zeroExtend 64) immr imms).truncate 32 =
      (dst &&& ~~~(BitVec.ofNat 32 (2 ^ (imms % 32 + 1) - 1) <<< (32 - immr % 32))) |||
        ((src &&& BitVec.ofNat 32 (2 ^ (imms % 32 + 1) - 1)) <<< (32 - immr % 32)) := by
  unfold Arm64.evalBitfield
  have hnot : ¬ (imms % 32 ≥ immr % 32) := by omega
  simp only [bfm32_beq_ubfm, bfm32_beq_sbfm, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hnot,
    shiftLeft_one_eq_two_pow, VDec.IR.truncate32_zeroExtend64]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
    Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.true_and, show i < 64 by omega]
  by_cases hpos : 32 - immr % 32 ≤ i
  · simp [show ¬(i < 32 - immr % 32) by omega,
      show i - (32 - immr % 32) < 32 by omega, show i - (32 - immr % 32) < 64 by omega]
  · simp [show i < 32 - immr % 32 by omega]

/-- Byte-aligned 32-bit `BFM` extract (`BFXIL`): extracts `w` bytes starting at byte offset `pos`
    from `src` and writes them into the low `w` bytes of `dst`. -/
theorem leBytes32_bfm32_byte_extract (dst src : BitVec 32) {immr imms pos w : Nat}
    (hw : 1 ≤ w) (hbnd : pos + w ≤ 4)
    (himmr : immr % 32 = 8 * pos) (himms : imms % 32 = 8 * (pos + w) - 1) :
    leBytes32 ((Arm64.evalBitfield .W32 .BFM (dst.zeroExtend 64) (src.zeroExtend 64) immr imms).truncate 32) =
      ((leBytes32 src).drop pos).take w ++ (leBytes32 dst).drop w := by
  have hge : imms % 32 ≥ immr % 32 := by omega
  rw [evalBitfield_w32_bfm_ge_trunc32 dst src hge, himmr, himms]
  have hwidth : 8 * (pos + w) - 1 - 8 * pos + 1 = 8 * w := by omega
  rw [hwidth]
  apply List.ext_getElem
  · simp [leBytes32]; omega
  · intro b hb1 hb2
    have hb4 : b < 4 := by simpa [leBytes32] using hb1
    rw [leBytes32_getElem _ hb4]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_not, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat,
      Nat.testBit_two_pow_sub_one, hj, decide_true, Bool.true_and, show 8 * b + j < 32 by omega]
    by_cases hbw : b < w
    · have hlenL : (((leBytes32 src).drop pos).take w).length = w := by simp [leBytes32]; omega
      rw [List.getElem_append_left (by omega), List.getElem_take, List.getElem_drop,
        leBytes32_getElem src (by omega)]
      have hlt : 8 * b + j < 8 * w := by omega
      have hidx : 8 * pos + (8 * b + j) = 8 * (pos + b) + j := by omega
      simp [hlt, hidx, hj]
    · have hlenL : (((leBytes32 src).drop pos).take w).length = w := by simp [leBytes32]; omega
      rw [List.getElem_append_right (by omega), List.getElem_drop]
      have hb' : w + (b - (((leBytes32 src).drop pos).take w).length) = b := by omega
      rw [leBytes32_getElem dst (by omega), hb']
      have hge8 : ¬ (8 * b + j < 8 * w) := by omega
      simp [hge8, hj]

/-- Byte-aligned 32-bit `BFM` insert (`BFI` / `BFXIL` at byte `pos`): replaces bytes
    `[pos, pos + w)` of `dst` with the low `w` bytes of `src`. -/
theorem leBytes32_bfm32_byte_insert (dst src : BitVec 32) {immr imms pos w : Nat}
    (hw : 1 ≤ w) (hbnd : pos + w ≤ 4)
    (himmr : immr % 32 = (32 - 8 * pos) % 32) (himms : imms % 32 = 8 * w - 1) :
    leBytes32 ((Arm64.evalBitfield .W32 .BFM (dst.zeroExtend 64) (src.zeroExtend 64) immr imms).truncate 32) =
      (leBytes32 dst).take pos ++ (leBytes32 src).take w ++ (leBytes32 dst).drop (pos + w) := by
  by_cases hpos0 : pos = 0
  · subst hpos0
    have h := leBytes32_bfm32_byte_extract dst src hw hbnd (by simpa using himmr) (by simpa using himms)
    simpa using h
  · have hpos1 : 1 ≤ pos := by omega
    have himmr' : immr % 32 = 32 - 8 * pos := by
      rw [himmr]; exact Nat.mod_eq_of_lt (by omega)
    have hlt : imms % 32 < immr % 32 := by omega
    rw [evalBitfield_w32_bfm_lt_trunc32 dst src hlt, himmr', himms]
    have hsh : 32 - (32 - 8 * pos) = 8 * pos := by omega
    have hw' : 8 * w - 1 + 1 = 8 * w := by omega
    rw [hsh, hw']
    apply List.ext_getElem
    · simp [leBytes32]; omega
    · intro b hb1 hb2
      have hb4 : b < 4 := by simpa [leBytes32] using hb1
      rw [leBytes32_getElem _ hb4]
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
        BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
        Nat.testBit_two_pow_sub_one, hj, decide_true, Bool.true_and, show 8 * b + j < 32 by omega]
      have hlen1 : ((leBytes32 dst).take pos).length = pos := by simp [leBytes32]; omega
      have hlen2 : ((leBytes32 src).take w).length = w := by simp [leBytes32]; omega
      by_cases hltP : b < pos
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega),
          List.getElem_take, leBytes32_getElem dst hb4]
        have hlt8 : 8 * b + j < 8 * pos := by omega
        simp [hlt8, hj]
      · by_cases hltPW : b < pos + w
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega),
            List.getElem_take, leBytes32_getElem src (by omega), hlen1]
          have hge8 : ¬ (8 * b + j < 8 * pos) := by omega
          have hidx : 8 * b + j - 8 * pos = 8 * (b - pos) + j := by omega
          have hsub32 : 8 * (b - pos) + j < 32 := by omega
          have hsubW : 8 * (b - pos) + j < 8 * w := by omega
          rw [hidx]
          simp [hge8, hsub32, hsubW, hj]
        · rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
          have hbEq : pos + w + (b - ((leBytes32 dst).take pos ++ (leBytes32 src).take w).length) = b := by
            simp [hlen1, hlen2]; omega
          rw [leBytes32_getElem dst (by omega), hbEq]
          have hge8 : ¬ (8 * b + j < 8 * pos) := by omega
          have hgeW : ¬ (8 * b + j - 8 * pos < 8 * w) := by omega
          simp [hge8, hgeW, hj]

/-- Byte-aligned 16-bit sub-word extraction from a 32-bit word (`((v >>> (8 * k)).truncate 16)`). -/
theorem leBytes16_truncate_shift32 (v : BitVec 32) {k : Nat} (hk : k + 2 ≤ 4) :
    leBytes16 ((v >>> (8 * k)).truncate 16) = ((leBytes32 v).drop k).take 2 := by
  apply List.ext_getElem
  · simp [leBytes16, leBytes32]; omega
  · intro i h1 h2
    have hi2 : i < 2 := by simpa [leBytes16] using h1
    rw [leBytes16_getElem _ hi2, List.getElem_take, List.getElem_drop,
      leBytes32_getElem v (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    have hidx : 8 * k + (8 * i + j) = 8 * (k + i) + j := by omega
    simp [BitVec.truncate_eq_setWidth, hj, show 8 * i + j < 16 by omega, hidx]

/-- Byte-aligned 16-bit sub-word extraction from a 64-bit word (`((v >>> (8 * k)).truncate 16)`). -/
theorem leBytes16_truncate_shift64 (v : BitVec 64) {k : Nat} (hk : k + 2 ≤ 8) :
    leBytes16 ((v >>> (8 * k)).truncate 16) = ((leBytes64 v).drop k).take 2 := by
  apply List.ext_getElem
  · simp [leBytes16, leBytes64]; omega
  · intro i h1 h2
    have hi2 : i < 2 := by simpa [leBytes16] using h1
    rw [leBytes16_getElem _ hi2, List.getElem_take, List.getElem_drop,
      leBytes64_getElem v (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    have hidx : 8 * k + (8 * i + j) = 8 * (k + i) + j := by omega
    simp [BitVec.truncate_eq_setWidth, hj, show 8 * i + j < 16 by omega, hidx]

/-- Byte-aligned 32-bit sub-word extraction from a 64-bit word (`((v >>> (8 * k)).truncate 32)`). -/
theorem leBytes32_truncate_shift64 (v : BitVec 64) {k : Nat} (hk : k + 4 ≤ 8) :
    leBytes32 ((v >>> (8 * k)).truncate 32) = ((leBytes64 v).drop k).take 4 := by
  apply List.ext_getElem
  · simp [leBytes32, leBytes64]; omega
  · intro i h1 h2
    have hi4 : i < 4 := by simpa [leBytes32] using h1
    rw [leBytes32_getElem _ hi4, List.getElem_take, List.getElem_drop,
      leBytes64_getElem v (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    have hidx : 8 * k + (8 * i + j) = 8 * (k + i) + j := by omega
    simp [BitVec.truncate_eq_setWidth, hj, show 8 * i + j < 32 by omega, hidx]

/-- Packed 16-bit sub-word copy from a 32-bit little-endian word load at byte shift `k`. -/
theorem leBytes16_truncate_shift_word32OfBytesLE (bs : List (BitVec 8)) {off k : Nat}
    (hk : k + 2 ≤ 4) (hbnd : off + 4 ≤ bs.length) :
    leBytes16 ((word32OfBytesLE bs off >>> (8 * k)).truncate 16) = (bs.drop (off + k)).take 2 := by
  rw [leBytes16_truncate_shift32 _ hk, AtomSep.Pure.leBytes32_word32OfBytesLE hbnd,
    List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]

/-- Packed 16-bit sub-word copy from a 32-bit little-endian word load at shift `0`. -/
theorem leBytes16_truncate_word32OfBytesLE (bs : List (BitVec 8)) {off : Nat}
    (hbnd : off + 4 ≤ bs.length) :
    leBytes16 ((word32OfBytesLE bs off).truncate 16) = (bs.drop off).take 2 := by
  simpa using leBytes16_truncate_shift_word32OfBytesLE bs (off := off) (k := 0) (by decide) hbnd

/-- Packed 16-bit sub-word copy from a 64-bit little-endian word load at byte shift `k`. -/
theorem leBytes16_truncate_shift_word64OfBytesLE (bs : List (BitVec 8)) {off k : Nat}
    (hk : k + 2 ≤ 8) (hbnd : off + 8 ≤ bs.length) :
    leBytes16 ((word64OfBytesLE bs off >>> (8 * k)).truncate 16) = (bs.drop (off + k)).take 2 := by
  rw [leBytes16_truncate_shift64 _ hk, AtomSep.Pure.leBytes64_word64OfBytesLE hbnd,
    List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]

/-- Packed 16-bit sub-word copy from a 64-bit little-endian word load at shift `0`. -/
theorem leBytes16_truncate_word64OfBytesLE (bs : List (BitVec 8)) {off : Nat}
    (hbnd : off + 8 ≤ bs.length) :
    leBytes16 ((word64OfBytesLE bs off).truncate 16) = (bs.drop off).take 2 := by
  simpa using leBytes16_truncate_shift_word64OfBytesLE bs (off := off) (k := 0) (by decide) hbnd

/-- Packed 32-bit sub-word copy from a 64-bit little-endian word load at byte shift `k`. -/
theorem leBytes32_truncate_shift_word64OfBytesLE (bs : List (BitVec 8)) {off k : Nat}
    (hk : k + 4 ≤ 8) (hbnd : off + 8 ≤ bs.length) :
    leBytes32 ((word64OfBytesLE bs off >>> (8 * k)).truncate 32) = (bs.drop (off + k)).take 4 := by
  rw [leBytes32_truncate_shift64 _ hk, AtomSep.Pure.leBytes64_word64OfBytesLE hbnd,
    List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]

/-- Packed 32-bit sub-word copy from a 64-bit little-endian word load at shift `0`. -/
theorem leBytes32_truncate_word64OfBytesLE (bs : List (BitVec 8)) {off : Nat}
    (hbnd : off + 8 ≤ bs.length) :
    leBytes32 ((word64OfBytesLE bs off).truncate 32) = (bs.drop off).take 4 := by
  simpa using leBytes32_truncate_shift_word64OfBytesLE bs (off := off) (k := 0) (by decide) hbnd

/-- Updating the high 64-bit lane (`fmovHiDFrom64`) preserves the low 64 bits. -/
theorem truncate64_fmovHiD (v : BitVec 128) (hi : BitVec 64) :
    ((v &&& 0xffffffffffffffff#128) ||| (hi.zeroExtend 128 <<< 64)).truncate 64 = v.truncate 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi64
  have hmask : (0xffffffffffffffff#128 : BitVec 128).getLsbD i = true := by
    have hEq : (0xffffffffffffffff#128 : BitVec 128) = BitVec.ofNat 128 (2 ^ 64 - 1) := rfl
    rw [hEq, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    simp [hi64, show i < 128 by omega]
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, hi64, decide_true, Bool.true_and,
    hmask, Bool.and_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false]

/-- Updating the high 64-bit lane (`fmovHiDFrom64`) preserves the low 32 bits. -/
theorem truncate32_fmovHiD (v : BitVec 128) (hi : BitVec 64) :
    ((v &&& 0xffffffffffffffff#128) ||| (hi.zeroExtend 128 <<< 64)).truncate 32 = v.truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi32
  have hmask : (0xffffffffffffffff#128 : BitVec 128).getLsbD i = true := by
    have hEq : (0xffffffffffffffff#128 : BitVec 128) = BitVec.ofNat 128 (2 ^ 64 - 1) := rfl
    rw [hEq, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    simp [show i < 64 by omega, show i < 128 by omega]
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, hi32, show i < 64 by omega, decide_true,
    Bool.true_and, hmask, Bool.and_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false]

/-- Normalize `LowIR` width casts, bitmasks, and flags via a closed `simp only` list. -/
macro "ir_bv" : tactic => `(tactic| simp (discharger := first | assumption | decide) only [
  VDec.IR.truncate32_zeroExtend64, zeroExtend64_truncate32_of_lt, truncate32_ofNat64, zeroExtend64_ofNat32,
  zeroExtend32_ofNat8, truncate8_zeroExtend32, truncate16_zeroExtend32, and_mask_of_lt,
  toNat_zeroExtend_eq, toNat_truncate_of_lt, conditionHolds_CC_subPState_toNat,
  conditionHolds_CS_subPState_toNat, conditionHolds_HI_subPState_toNat,
  conditionHolds_LS_subPState_toNat, conditionHolds_EQ_logicalPState_decide,
  conditionHolds_NE_logicalPState_decide, subPState_c_eq_decide,
  conditionHolds_LE_subPState_zeroExtend32_u8_u8,
  conditionHolds_LE_subPState_zeroExtend32_u8,
  conditionHolds_LE_subPState_u8_right,
  VDec.IR.evalBitfield_w64_sbfm_sxtw,
  VDec.IR.truncate64_fmovHiD, VDec.IR.truncate32_fmovHiD])
/-- Normalize `LowIR` width casts, bitmasks, and flags in hypothesis `h`. -/
macro "ir_bv" "at" h:ident : tactic => `(tactic| simp (discharger := first | assumption | decide) only [
  VDec.IR.truncate32_zeroExtend64, zeroExtend64_truncate32_of_lt, truncate32_ofNat64, zeroExtend64_ofNat32,
  zeroExtend32_ofNat8, truncate8_zeroExtend32, truncate16_zeroExtend32, and_mask_of_lt,
  toNat_zeroExtend_eq, toNat_truncate_of_lt, conditionHolds_CC_subPState_toNat,
  conditionHolds_CS_subPState_toNat, conditionHolds_HI_subPState_toNat,
  conditionHolds_LS_subPState_toNat, conditionHolds_EQ_logicalPState_decide,
  conditionHolds_NE_logicalPState_decide, subPState_c_eq_decide,
  conditionHolds_LE_subPState_zeroExtend32_u8_u8,
  conditionHolds_LE_subPState_zeroExtend32_u8,
  conditionHolds_LE_subPState_u8_right,
  VDec.IR.evalBitfield_w64_sbfm_sxtw,
  VDec.IR.truncate64_fmovHiD, VDec.IR.truncate32_fmovHiD] at $h:ident)
end VDec.IR
