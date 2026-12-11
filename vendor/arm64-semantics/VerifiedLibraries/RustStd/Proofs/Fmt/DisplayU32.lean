/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Fmt.PadIntegral
import VerifiedLibraries.RustStd.Proofs.Pure.Decimal

/-!
# `<u32 as core::fmt::Display>::fmt` (`VerifiedLibraries.RustStd.Proofs.Fmt.DisplayU32`)

Verifies `rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom`
(`@[fn_spec "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt"]`):
loads `*valPtr : u32`, formats its decimal representation into the 10-byte stack scratch buffer
`[sp + 6, sp + 16)` using the 200-byte lookup table `lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom`,
and delegates to `core::fmt::Formatter::pad_integral` on the unpadded non-negative fast path.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-- AAPCS64 contract for `<u32 as core::fmt::Display>::fmt` on an unpadded `Formatter`
    (`SIGN_PLUS` bit 21 = 0, `ALTERNATE` bit 23 = 0, `width = 0#16`). -/
@[expose] def displayU32Spec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (s : σ) : AbiSpec where
  stackNeed := 32 + Nat.max 160 vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧
      rb.x1 = fmtPtr ∧
      valPtr.toNat % 4 = 0 ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      flags &&& 0x200000#32 = 0#32 ∧
      flags &&& 0x800000#32 = 0#32⌝ ∗
    ptsToU32 valPtr vdq v ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsToU32 valPtr vdq v ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜vt.onWrite s (formatDecimalNat v.toNat) s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

#derive_abi_frames displayU32Spec

/-! ## LUT Extraction & Pure Arithmetic Helpers -/

private abbrev dispU32Atom : CodeAtom :=
  rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom

private abbrev decLutAtom : ObjDataAtom :=
  lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom

private theorem lut_atom_bytes_eq : decLutAtom.bytes = Pure.decDigitsLut := by
  decide +kernel

private theorem lut_atom_len : decLutAtom.bytes.length = decLutAtom.size := by
  rw [lut_atom_bytes_eq, Pure.decDigitsLut_length]; rfl

private theorem lut_extract_pair {pl : LinkPlacement} {k : Nat} (hk : k < 100) :
    RODataAtomLoaded decLutAtom pl ⊢
      ptsTo (pl.atomAddr decLutAtom.id + BitVec.ofNat 64 (2 * k)) .discarded
        (Pure.twoDigitsAscii k) := by
  have h := roDataAtomLoaded_extract_slice (atom := decLutAtom) (pl := pl)
    (off := 2 * k) (len := 2) (by change 2 * k + 2 ≤ 200; omega) rfl lut_atom_len
  rw [lut_atom_bytes_eq, Pure.decDigitsLut_pair hk] at h
  exact h

private theorem decDigitsLut_take1_odd {k : Nat} (hk : k < 100) :
    (Pure.decDigitsLut.drop (2 * k + 1)).take 1 = [Pure.digitAscii (k % 10)] := by
  have hlen : 2 * k + 1 < Pure.decDigitsLut.length := by rw [Pure.decDigitsLut_length]; omega
  apply List.ext_getElem
  · simp [Pure.decDigitsLut_length]; omega
  · intro i _ h2
    have hi : i = 0 := by simp at h2; omega
    subst hi
    have hodd := Pure.decDigitsLut_odd hk
    simp only [List.getElem_take, List.getElem_drop, Nat.add_zero, List.getElem_cons_zero]
    simpa [List.getD_eq_getElem?_getD, hlen] using hodd

private theorem lut_extract_odd {pl : LinkPlacement} {k : Nat} (hk : k < 100) :
    RODataAtomLoaded decLutAtom pl ⊢
      ptsTo (pl.atomAddr decLutAtom.id + BitVec.ofNat 64 (2 * k + 1)) .discarded
        [Pure.digitAscii (k % 10)] := by
  have h := roDataAtomLoaded_extract_slice (atom := decLutAtom) (pl := pl)
    (off := 2 * k + 1) (len := 1) (by change 2 * k + 1 + 1 ≤ 200; omega) rfl lut_atom_len
  rw [lut_atom_bytes_eq, decDigitsLut_take1_odd hk] at h
  exact h

private theorem truncate32_ofNat64 (n : Nat) :
    BitVec.truncate 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]

private theorem zext64_ofNat32 {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

/-- 32-bit reciprocal-multiplication identity: `(n * 0xd1b71759) / 2^45 = n / 10000`
    for every `n < 2^32`. -/
private theorem div_10000_magic_u32 {n : Nat} (hn : n < 2 ^ 32) :
    (n * 0xd1b71759) / 2 ^ 45 = n / 10000 := by
  have hq : n / 10000 < 429497 := by omega
  have hr : n % 10000 < 10000 := Nat.mod_lt n (by decide)
  have hdecomp : n = 10000 * (n / 10000) + n % 10000 := (Nat.div_add_mod n 10000).symm
  have hmul : n * 0xd1b71759 =
      (n / 10000) * 2 ^ 45 + (1168 * (n / 10000) + (n % 10000) * 0xd1b71759) := by
    have hconst : 10000 * 0xd1b71759 = 2 ^ 45 + 1168 := by decide
    calc
      n * 0xd1b71759 = (10000 * (n / 10000) + n % 10000) * 0xd1b71759 := by rw [← hdecomp]
      _ = (n / 10000) * (10000 * 0xd1b71759) + (n % 10000) * 0xd1b71759 := by
        rw [Nat.add_mul, Nat.mul_comm 10000, Nat.mul_assoc]
      _ = (n / 10000) * (2 ^ 45 + 1168) + (n % 10000) * 0xd1b71759 := by rw [hconst]
      _ = (n / 10000) * 2 ^ 45 + (1168 * (n / 10000) + (n % 10000) * 0xd1b71759) := by
        rw [Nat.mul_add, Nat.add_assoc, Nat.mul_comm (n / 10000) 1168]
  have hrem_lt : 1168 * (n / 10000) + (n % 10000) * 0xd1b71759 < 2 ^ 45 := by omega
  rw [hmul, Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hrem_lt,
    Nat.zero_add]

private theorem umull_lsr45_div10000 {n : Nat} (hn : n < 2 ^ 32) :
    ((BitVec.ofNat 32 n).zeroExtend 64 * 0xd1b71759#64) >>> 45 =
      BitVec.ofNat 64 (n / 10000) := by
  rw [zext64_ofNat32 hn]
  apply BitVec.eq_of_toNat_eq
  have hp64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  have hm : (0xd1b71759#64 : BitVec 64).toNat = 0xd1b71759 := rfl
  have hprod_lt : n * 0xd1b71759 < 2 ^ 64 := by omega
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_ofNat, hm, BitVec.toNat_ofNat,
    hp64, Nat.mod_eq_of_lt (show n < 18446744073709551616 by omega),
    Nat.mod_eq_of_lt hprod_lt,
    Nat.mod_eq_of_lt (show n / 10000 < 18446744073709551616 by omega),
    Nat.shiftRight_eq_div_pow]
  exact div_10000_magic_u32 hn

private theorem div100_chain_w32 {r : Nat} (hr : r < 10000) :
    (((BitVec.ofNat 32 r >>> 2) &&& 0x3fff#32) * 5243#32) >>> 17 = BitVec.ofNat 32 (r / 100) := by
  have hdiv_toNat : (BitVec.ofNat 32 r >>> 2).toNat = r / 4 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      show (2 ^ 32 : Nat) = 4294967296 by rfl,
      Nat.mod_eq_of_lt (show r < 4294967296 by omega), Nat.shiftRight_eq_div_pow]
  have hsh : ((BitVec.ofNat 32 r >>> 2) &&& 0x3fff#32).toNat = r / 4 := by
    have heq : (BitVec.ofNat 32 r >>> 2) &&& 0x3fff#32 = BitVec.ofNat 32 r >>> 2 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and]
      by_cases hi14 : i < 14
      · have h1 : ∀ j : Fin 14, (0x3fff#32 : BitVec 32).getLsbD j.val = true := by decide
        simp [h1 ⟨i, hi14⟩]
      · have h0 : (BitVec.ofNat 32 r >>> 2).getLsbD i = false := by
          rw [← BitVec.testBit_toNat, hdiv_toNat]
          exact Nat.testBit_lt_two_pow (by
            have : 2 ^ 14 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
            omega)
        simp [h0]
    rw [heq, hdiv_toNat]
  apply BitVec.eq_of_toNat_eq
  have hp32 : (2 ^ 32 : Nat) = 4294967296 := rfl
  have h5243 : (5243#32 : BitVec 32).toNat = 5243 := rfl
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, hsh, h5243, BitVec.toNat_ofNat, hp32,
    Nat.mod_eq_of_lt (show (r / 4) * 5243 < 4294967296 by omega),
    Nat.mod_eq_of_lt (show r / 100 < 4294967296 by omega),
    Nat.shiftRight_eq_div_pow]
  exact Pure.div_100_magic hr

private theorem ubfx_2_14_w32 (w : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 w >>> 2 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 14 - 1)) =
      (w >>> 2) &&& 0x3fff#32 := by
  have hm : ∀ j : Fin 32,
      (BitVec.ofNat 64 (Nat.shiftLeft 1 14 - 1)).getLsbD j.val = (0x3fff#32).getLsbD j.val := by
    decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hmi := hm ⟨i, hi⟩
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, hi, show 2 + i < 64 by omega, decide_true,
    Bool.true_and, hmi]

private theorem lsr17_w32 (w : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 w >>> 17) = w >>> 17 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, hi, show 17 + i < 64 by omega, decide_true, Bool.true_and]

private theorem mod10000_msub_w32 (n : Nat) :
    BitVec.ofNat 32 n - BitVec.ofNat 32 (n / 10000) * 10000#32 = BitVec.ofNat 32 (n % 10000) := by
  have hcast : BitVec.ofNat 32 n =
      BitVec.ofNat 32 (n / 10000) * 10000#32 + BitVec.ofNat 32 (n % 10000) := by
    change BitVec.ofNat 32 n =
      BitVec.ofNat 32 (n / 10000) * BitVec.ofNat 32 10000 + BitVec.ofNat 32 (n % 10000)
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.mul_comm, Nat.div_add_mod]
  rw [hcast, BitVec.add_comm, BitVec.add_sub_cancel]

private theorem mod100_msub_w32 (r : Nat) :
    BitVec.ofNat 32 r - BitVec.ofNat 32 (r / 100) * 100#32 = BitVec.ofNat 32 (r % 100) := by
  have hcast : BitVec.ofNat 32 r =
      BitVec.ofNat 32 (r / 100) * 100#32 + BitVec.ofNat 32 (r % 100) := by
    change BitVec.ofNat 32 r =
      BitVec.ofNat 32 (r / 100) * BitVec.ofNat 32 100 + BitVec.ofNat 32 (r % 100)
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.mul_comm, Nat.div_add_mod]
  rw [hcast, BitVec.add_comm, BitVec.add_sub_cancel]

private theorem leBytes16_word16_twoDigits {k : Nat} (_hk : k < 100) :
    leBytes16 (word16OfBytesLE (Pure.twoDigitsAscii k) 0) = Pure.twoDigitsAscii k := by
  have h := AtomSep.Pure.leBytes16_word16OfBytesLE (xs := Pure.twoDigitsAscii k) (off := 0)
    (by simp)
  rw [List.drop_zero, List.take_of_length_le (by simp)] at h
  exact h

private theorem truncate16_zext64_16 (w : BitVec 16) :
    BitVec.truncate 16 (BitVec.zeroExtend 64 w) = w :=
  BitVec.setWidth_setWidth_of_le w (by decide)

private theorem truncate8_zext64_8 (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b :=
  BitVec.setWidth_setWidth_of_le b (by decide)

private theorem bv64_add_ofNat_step (base : BitVec 64) {a b : Nat} (_hab : a + b < 2 ^ 64) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  have hp64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hp64]; omega

private theorem bv64_sub_ofNat {a b : Nat} (hle : b ≤ a) (_ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  have hp64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  have hle_bv : BitVec.ofNat 64 b ≤ BitVec.ofNat 64 a := by
    rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat, hp64]; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le hle_bv]; simp only [BitVec.toNat_ofNat, hp64]; omega

private theorem bv64_and_ffff_small {k : Nat} (hk : k < 100) :
    BitVec.ofNat 64 k &&& 0xffff#64 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and]
  by_cases hi16 : i < 16
  · have h1 : ∀ j : Fin 16, (0xffff#64 : BitVec 64).getLsbD j.val = true := by decide
    simp [h1 ⟨i, hi16⟩]
  · have h0 : (BitVec.ofNat 64 k).getLsbD i = false := by
      rw [← BitVec.testBit_toNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
      exact Nat.testBit_lt_two_pow (by
        have : 2 ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        omega)
    simp [h0]

private theorem shl1_ofNat64 {k : Nat} (hk : k < 100) :
    BitVec.ofNat 64 k <<< 1 = BitVec.ofNat 64 (2 * k) := by
  apply BitVec.eq_of_toNat_eq
  have hp64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, hp64,
    Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 2 * k < 2 ^ 64 by omega)]
  omega

private theorem uxtw1_ofNat64 {k : Nat} (hk : k < 100) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 k)) <<< 1 =
      BitVec.ofNat 64 (2 * k) := by
  rw [truncate32_ofNat64, zext64_ofNat32 (by omega)]
  exact shl1_ofNat64 hk

private theorem ubfiz_w32_digit {q : Nat} (hq : q < 10) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        ((BitVec.zeroExtend 64 (BitVec.ofNat 32 q) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) <<< 1)) =
      BitVec.ofNat 64 (2 * q) := by
  have hall : (List.range 10).all (fun d =>
      BitVec.zeroExtend 64
        (BitVec.truncate 32
          ((BitVec.zeroExtend 64 (BitVec.ofNat 32 d) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) <<< 1)) ==
        BitVec.ofNat 64 (2 * d)) = true := by decide
  exact beq_iff_eq.mp (List.all_eq_true.mp hall q (List.mem_range.mpr hq))

private theorem ptsTo_merge_suffix (base : BitVec 64) {off : Nat} (bs1 bs2 : List (BitVec 8))
    (hbnd : off + bs1.length + bs2.length ≤ 10) :
    (ptsTo (base + BitVec.ofNat 64 off) .full bs1 ∗
      ptsTo (base + BitVec.ofNat 64 (off + bs1.length)) .full bs2) =
    ptsTo (base + BitVec.ofNat 64 off) .full (bs1 ++ bs2) := by
  rw [ptsTo_append (by omega), bv64_add_ofNat_step base (by omega)]

private theorem ptsToUninit_split_tail (base : BitVec 64) {pos k : Nat}
    (hk : k ≤ pos) (hpos : pos ≤ 10) :
    ptsToUninit base pos =
      (ptsToUninit base (pos - k) ∗ ptsToUninit (base + BitVec.ofNat 64 (pos - k)) k) := by
  have h := ptsToUninit_add (addr := base) (m := pos - k) (n := k) (by omega)
  rwa [show pos - k + k = pos by omega] at h

private theorem ptsToUninit_split_four2 (base : BitVec 64) {pos : Nat}
    (h4 : 4 ≤ pos) (hpos : pos ≤ 10) :
    ptsToUninit base pos =
      (ptsToUninit base (pos - 4) ∗
        ptsToUninit (base + BitVec.ofNat 64 (pos - 4)) 2 ∗
        ptsToUninit (base + BitVec.ofNat 64 (pos - 2)) 2) := by
  rw [ptsToUninit_split_tail base (k := 2) (by omega) hpos,
    ptsToUninit_split_tail base (k := 2) (by omega) (by omega),
    show pos - 2 - 2 = pos - 4 by omega, sepConj_assoc]

/-! ## Saved-Register & Buffer Frame Invariants -/

private structure U32Saved (rb0 rb : MachineRegs) : Prop where
  sp_eq : rb.sp = rb0.sp - 32#64
  x19_eq : rb.x19 = rb0.x19
  x20_eq : rb.x20 = rb0.x20
  x21_eq : rb.x21 = rb0.x21
  x22_eq : rb.x22 = rb0.x22
  x23_eq : rb.x23 = rb0.x23
  x24_eq : rb.x24 = rb0.x24
  x25_eq : rb.x25 = rb0.x25
  x26_eq : rb.x26 = rb0.x26
  x27_eq : rb.x27 = rb0.x27
  x28_eq : rb.x28 = rb0.x28
  v8_eq : rb.simd.v8 = rb0.simd.v8
  v9_eq : rb.simd.v9 = rb0.simd.v9
  v10_eq : rb.simd.v10 = rb0.simd.v10
  v11_eq : rb.simd.v11 = rb0.simd.v11
  v12_eq : rb.simd.v12 = rb0.simd.v12
  v13_eq : rb.simd.v13 = rb0.simd.v13
  v14_eq : rb.simd.v14 = rb0.simd.v14
  v15_eq : rb.simd.v15 = rb0.simd.v15

private abbrev U32Frame {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (s : σ) (rb0 : MachineRegs) (pos : Nat) (suffixBs : List (BitVec 8)) : SepProp :=
  let sp1 := rb0.sp - 32#64
  StackBelow sp1 (Nat.max 160 vt.stackNeed) ∗
  ptsToUninit sp1 6 ∗
  ptsToUninit (sp1 + 6#64) pos ∗
  ptsTo ((sp1 + 6#64) + BitVec.ofNat 64 pos) .full suffixBs ∗
  ptsTo (sp1 + 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsToU32 valPtr vdq v ∗
  ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
  vt.recv dataPtr s false

private abbrev U32Post {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (s : σ) (rb0 : MachineRegs) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb0.x30⌝ ∗
    ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
      regsOwn rb' ∗
      StackBelow rb0.sp (32 + Nat.max 160 vt.stackNeed) ∗
      (displayU32Spec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s).post rb0 rb'

/-! ## Block 1: `pad_integral` Call & Epilogue (`+0xfc .. +0x128`) -/

private theorem display_u32_at_fc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (s : σ) (rb0 rb : MachineRegs) (pos : Nat)
    (hsp : rb0.sp.toNat % 16 = 0) (hsp_bnd : 32 ≤ rb0.sp.toNat)
    (hfmt_al : fmtPtr.toNat % 8 = 0) (hfmt_bnd : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hflag21 : flags &&& 0x200000#32 = 0#32) (hflag23 : flags &&& 0x800000#32 = 0#32)
    (hpos_len : pos + (formatDecimalNat v.toNat).length = 10)
    (hx1 : rb.x1 = fmtPtr)
    (hx10 : rb.x10 = BitVec.ofNat 64 pos)
    (hsaved : U32Saved rb0 rb)
    (hcode_disp : ctx ⊢ CodeAtomLoaded dispU32Atom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_pad : pl.veneerAt dispU32Atom.id 0x11c = none)
    (hven_wp : pl.veneerAt
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    Reaches onExit (pl.atomAddr dispU32Atom.id + 0xfc#64)
      (ctx ∗ regsOwn rb ∗ U32Frame vt valPtr vdq v fmtPtr dataPtr fdq flags prec s rb0 pos
        (formatDecimalNat v.toNat))
      (U32Post vt valPtr vdq v fmtPtr dataPtr fdq flags prec s rb0) := by
  dsimp only [U32Frame, U32Post, displayU32Spec]
  have hsp1_bnd : (rb0.sp - 32#64).toNat + 32 ≤ 2 ^ 64 := by
    have hle : (32#64 : BitVec 64) ≤ rb0.sp := BitVec.le_def.mpr hsp_bnd
    rw [BitVec.toNat_sub_of_le hle]
    have := rb0.sp.isLt
    change rb0.sp.toNat - 32 + 32 ≤ 2 ^ 64; omega
  have hdig_addr : (rb0.sp - 32#64 + 6#64) + BitVec.ofNat 64 pos =
      rb0.sp - 32#64 + BitVec.ofNat 64 (6 + pos) :=
    bv64_add_ofNat_step (rb0.sp - 32#64) (a := 6) (b := pos) (by omega)
  have hdig_bnd : (rb0.sp - 32#64 + BitVec.ofNat 64 (6 + pos)).toNat +
      (formatDecimalNat v.toNat).length ≤ 2 ^ 64 := by
    have hle : (32#64 : BitVec 64) ≤ rb0.sp := BitVec.le_def.mpr hsp_bnd
    have hsp1_eq : (rb0.sp - 32#64).toNat = rb0.sp.toNat - 32 := by
      rw [BitVec.toNat_sub_of_le hle]; rfl
    have hadd : (rb0.sp - 32#64 + BitVec.ofNat 64 (6 + pos)).toNat =
        (rb0.sp - 32#64).toNat + (6 + pos) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show 6 + pos < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (by omega)]
    rw [hadd]; omega
  apply Reaches.dupl_pers (C := ctx)
  sep_apply hcode_disp
  norm_regs
  conv => arg 3; rw [hsaved.sp_eq, hx1, hx10]
  sym_steps to 0x11c
  conv =>
    arg 3
    rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 10#64) = 10#64 from rfl,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl,
      show 10#64 - BitVec.ofNat 64 pos = BitVec.ofNat 64 (formatDecimalNat v.toNat).length by
        rw [show (10#64 : BitVec 64) = BitVec.ofNat 64 10 from rfl,
          bv64_sub_ofNat (by omega) (by decide),
          show 10 - pos = (formatDecimalNat v.toNat).length by omega]]
  have hpts_dig : ptsTo ((rb0.sp - 32#64 + 6#64) + BitVec.ofNat 64 pos) .full
      (formatDecimalNat v.toNat) =
      ptsTo (rb0.sp - 32#64 + BitVec.ofNat 64 (6 + pos)) .full (formatDecimalNat v.toNat) := by
    rw [hdig_addr]
  sep_rw [hpts_dig]
  sym_call (pad_integral_sym_ok onExit pl ctx vt fmtPtr dataPtr fdq flags prec
    (rb0.sp - 32#64 + BitVec.ofNat 64 (6 + pos)) .full (formatDecimalNat v.toNat) s
    hsym_pad hcode_pad hcode_wp hven_wp)
  sep_rw [← hpts_dig]
  sep_apply (ptsTo_uninit_of_full ((rb0.sp - 32#64 + 6#64) + BitVec.ofNat 64 pos)
    (formatDecimalNat v.toNat))
  have hbuf10 : (ptsToUninit (rb0.sp - 32#64 + 6#64) pos ∗
      ptsToUninit ((rb0.sp - 32#64 + 6#64) + BitVec.ofNat 64 pos)
        (formatDecimalNat v.toNat).length) =
      ptsToUninit (rb0.sp - 32#64 + 6#64) 10 := by
    have h := (ptsToUninit_add (addr := rb0.sp - 32#64 + 6#64) (m := pos)
      (n := (formatDecimalNat v.toNat).length) (by omega)).symm
    rwa [hpos_len] at h
  sep_rw [hbuf10]
  sym_steps to 0x128
  stack_frame join (rb0.sp - 32#64)
  sym_stack_free
  rcases hsaved with ⟨_, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28,
    hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩
  rcases hcs with ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, _, _,
    d8, d9, d10, d11, d12, d13, d14, d15⟩
  have h19' := c19.trans h19
  have h20' := c20.trans h20
  have h21' := c21.trans h21
  have h22' := c22.trans h22
  have h23' := c23.trans h23
  have h24' := c24.trans h24
  have h25' := c25.trans h25
  have h26' := c26.trans h26
  have h27' := c27.trans h27
  have h28' := c28.trans h28
  rw [hv8] at d8; rw [hv9] at d9; rw [hv10] at d10; rw [hv11] at d11
  rw [hv12] at d12; rw [hv13] at d13; rw [hv14] at d14; rw [hv15] at d15
  sym_ret

/-! ## Block 2: Final Single-Digit Write (`+0xe4 .. +0xfc`) -/

private theorem display_u32_at_e4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (s : σ) (rb0 rb : MachineRegs) (q pos : Nat) (suffixBs : List (BitVec 8))
    (hsp : rb0.sp.toNat % 16 = 0) (hsp_bnd : 32 ≤ rb0.sp.toNat)
    (hfmt_al : fmtPtr.toNat % 8 = 0) (hfmt_bnd : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hflag21 : flags &&& 0x200000#32 = 0#32) (hflag23 : flags &&& 0x800000#32 = 0#32)
    (hq : q < 10) (hpos_lo : 1 ≤ pos) (hpos_len : pos + suffixBs.length = 10)
    (hfmt : Pure.digitAscii q :: suffixBs = formatDecimalNat v.toNat)
    (hx1 : rb.x1 = fmtPtr)
    (hx8 : rb.x8 = pl.atomAddr decLutAtom.id)
    (hx10 : rb.x10 = BitVec.ofNat 64 pos)
    (hx11 : rb.x11 = BitVec.ofNat 64 q)
    (hsaved : U32Saved rb0 rb)
    (hcode_disp : ctx ⊢ CodeAtomLoaded dispU32Atom pl)
    (hlut : ctx ⊢ RODataAtomLoaded decLutAtom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_pad : pl.veneerAt dispU32Atom.id 0x11c = none)
    (hven_wp : pl.veneerAt
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    Reaches onExit (pl.atomAddr dispU32Atom.id + 0xe4#64)
      (ctx ∗ regsOwn rb ∗ U32Frame vt valPtr vdq v fmtPtr dataPtr fdq flags prec s rb0 pos suffixBs)
      (U32Post vt valPtr vdq v fmtPtr dataPtr fdq flags prec s rb0) := by
  dsimp only [U32Frame]
  apply Reaches.dupl_pers (C := ctx)
  apply Reaches.dupl_pers (C := ctx)
  sep_apply hcode_disp
  have hlut_odd : ctx ⊢
      ptsTo (pl.atomAddr decLutAtom.id + BitVec.ofNat 64 (2 * q + 1)) .discarded
        [Pure.digitAscii q] := by
    have h1 := Entails.trans hlut (lut_extract_odd (pl := pl) (k := q) (by omega))
    rwa [Nat.mod_eq_of_lt hq] at h1
  sep_apply hlut_odd
  sep_rw [ptsToUninit_split_tail (rb0.sp - 32#64 + 6#64) (pos := pos) (k := 1) hpos_lo (by omega)]
  have hslot1 : ptsToUninit ((rb0.sp - 32#64 + 6#64) + BitVec.ofNat 64 (pos - 1)) 1 =
      ptsToUninit (rb0.sp - 32#64 + BitVec.ofNat 64 (6 + (pos - 1))) 1 := by
    rw [bv64_add_ofNat_step (rb0.sp - 32#64) (a := 6) (b := pos - 1) (by omega)]
  sep_rw [hslot1]
  norm_regs
  conv => arg 3; rw [hsaved.sp_eq, hx1, hx8, hx10, hx11]
  sym_steps to 0xf4
  conv =>
    arg 3
    rw [truncate32_ofNat64, ubfiz_w32_digit hq,
      show BitVec.ofNat 64 pos - 1#64 = BitVec.ofNat 64 (pos - 1) from
        bv64_sub_ofNat hpos_lo (by omega)]
  sym_steps to 0xfc
  conv =>
    arg 3
    simp only [truncate8_zext64_8]
    rw [← bv64_add_ofNat_step (rb0.sp - 32#64) (a := 6) (b := pos - 1) (by omega)]
  have hmerge : (ptsTo ((rb0.sp - 32#64 + 6#64) + BitVec.ofNat 64 (pos - 1)) .full
        [Pure.digitAscii q] ∗
      ptsTo ((rb0.sp - 32#64 + 6#64) + BitVec.ofNat 64 pos) .full suffixBs) =
      ptsTo ((rb0.sp - 32#64 + 6#64) + BitVec.ofNat 64 (pos - 1)) .full
        (formatDecimalNat v.toNat) := by
    have hm := ptsTo_merge_suffix (rb0.sp - 32#64 + 6#64) (off := pos - 1)
      [Pure.digitAscii q] suffixBs (by simp; omega)
    simp only [List.length_cons, List.length_nil, Nat.zero_add,
      show pos - 1 + 1 = pos by omega, List.singleton_append, hfmt] at hm
    exact hm
  sep_rw [hmerge]
  sym_generalize_regs rbNext keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28,
    v8, v9, v10, v11, v12, v13, v14, v15, x1, x10]
  refine Reaches.mono_pre (by dsimp only [U32Frame]; sep_perm)
    (display_u32_at_fc vt valPtr vdq v fmtPtr dataPtr fdq flags prec s rb0 rbNext (pos - 1)
      hsp hsp_bnd hfmt_al hfmt_bnd hflag21 hflag23
      (by have : (formatDecimalNat v.toNat).length = suffixBs.length + 1 := by
            rw [← hfmt]; simp
          omega)
      (by assumption) (by assumption)
      ⟨by assumption,
       by rw [← hsaved.x19_eq]; assumption, by rw [← hsaved.x20_eq]; assumption,
       by rw [← hsaved.x21_eq]; assumption, by rw [← hsaved.x22_eq]; assumption,
       by rw [← hsaved.x23_eq]; assumption, by rw [← hsaved.x24_eq]; assumption,
       by rw [← hsaved.x25_eq]; assumption, by rw [← hsaved.x26_eq]; assumption,
       by rw [← hsaved.x27_eq]; assumption, by rw [← hsaved.x28_eq]; assumption,
       by rw [← hsaved.v8_eq]; assumption, by rw [← hsaved.v9_eq]; assumption,
       by rw [← hsaved.v10_eq]; assumption, by rw [← hsaved.v11_eq]; assumption,
       by rw [← hsaved.v12_eq]; assumption, by rw [← hsaved.v13_eq]; assumption,
       by rw [← hsaved.v14_eq]; assumption, by rw [← hsaved.v15_eq]; assumption⟩
      hcode_disp hsym_pad hcode_pad hcode_wp hven_pad hven_wp)

/-! ## Block 3: Zero / Single-Digit Dispatch (`+0xdc .. +0xe4`) -/

private theorem display_u32_at_dc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (s : σ) (rb0 rb : MachineRegs) (q pos : Nat) (suffixBs : List (BitVec 8))
    (hsp : rb0.sp.toNat % 16 = 0) (hsp_bnd : 32 ≤ rb0.sp.toNat)
    (hfmt_al : fmtPtr.toNat % 8 = 0) (hfmt_bnd : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hflag21 : flags &&& 0x200000#32 = 0#32) (hflag23 : flags &&& 0x800000#32 = 0#32)
    (hq : q < 10) (hpos_len : pos + suffixBs.length = 10)
    (hcases : (v = 0#32 ∧ q = 0 ∧ pos = 10 ∧ suffixBs = []) ∨
      (v ≠ 0#32 ∧ q = 0 ∧ suffixBs = formatDecimalNat v.toNat) ∨
      (v ≠ 0#32 ∧ 1 ≤ q ∧ Pure.digitAscii q :: suffixBs = formatDecimalNat v.toNat))
    (hx1 : rb.x1 = fmtPtr)
    (hx8 : rb.x8 = pl.atomAddr decLutAtom.id)
    (hx9 : rb.x9 = v.zeroExtend 64)
    (hx10 : rb.x10 = BitVec.ofNat 64 pos)
    (hx11 : rb.x11 = BitVec.ofNat 64 q)
    (hsaved : U32Saved rb0 rb)
    (hcode_disp : ctx ⊢ CodeAtomLoaded dispU32Atom pl)
    (hlut : ctx ⊢ RODataAtomLoaded decLutAtom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_pad : pl.veneerAt dispU32Atom.id 0x11c = none)
    (hven_wp : pl.veneerAt
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    Reaches onExit (pl.atomAddr dispU32Atom.id + 0xdc#64)
      (ctx ∗ regsOwn rb ∗ U32Frame vt valPtr vdq v fmtPtr dataPtr fdq flags prec s rb0 pos suffixBs)
      (U32Post vt valPtr vdq v fmtPtr dataPtr fdq flags prec s rb0) := by
  apply Reaches.dupl_pers (C := ctx)
  sep_apply hcode_disp
  norm_regs
  conv => arg 3; rw [hx9]
  sym_branch hv0
  · have hv_eq : v = 0#32 := by
      have := beq_iff_eq.mp hv0
      simpa [BitVec.truncate_eq_setWidth, BitVec.zeroExtend] using this
    rcases hcases with ⟨_, hq0, hpos10, hsuf⟩ | ⟨hne, _⟩ | ⟨hne, _⟩
    · subst hv_eq; subst hq0; subst hpos10; subst hsuf
      sym_generalize_regs rbNext keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28,
        v8, v9, v10, v11, v12, v13, v14, v15, x1, x8, x10, x11]
      refine Reaches.mono_pre (by sep_perm)
        (display_u32_at_e4 vt valPtr vdq 0#32 fmtPtr dataPtr fdq flags prec s rb0 rbNext 0 10 []
          hsp hsp_bnd hfmt_al hfmt_bnd hflag21 hflag23 (by decide) (by decide) rfl
          (Pure.formatDecimalNat_lt_10 (by decide)).symm
          (by rw [← hx1]; assumption) (by rw [← hx8]; assumption)
          (by rw [← hx10]; assumption) (by rw [← hx11]; assumption)
          ⟨by rw [← hsaved.sp_eq]; assumption,
           by rw [← hsaved.x19_eq]; assumption, by rw [← hsaved.x20_eq]; assumption,
           by rw [← hsaved.x21_eq]; assumption, by rw [← hsaved.x22_eq]; assumption,
           by rw [← hsaved.x23_eq]; assumption, by rw [← hsaved.x24_eq]; assumption,
           by rw [← hsaved.x25_eq]; assumption, by rw [← hsaved.x26_eq]; assumption,
           by rw [← hsaved.x27_eq]; assumption, by rw [← hsaved.x28_eq]; assumption,
           by rw [← hsaved.v8_eq]; assumption, by rw [← hsaved.v9_eq]; assumption,
           by rw [← hsaved.v10_eq]; assumption, by rw [← hsaved.v11_eq]; assumption,
           by rw [← hsaved.v12_eq]; assumption, by rw [← hsaved.v13_eq]; assumption,
           by rw [← hsaved.v14_eq]; assumption, by rw [← hsaved.v15_eq]; assumption⟩
          hcode_disp hlut hsym_pad hcode_pad hcode_wp hven_pad hven_wp)
    · exact absurd hv_eq hne
    · exact absurd hv_eq hne
  · have hv_ne : v ≠ 0#32 := by
      have := beq_eq_false_iff_ne.mp hv0
      intro heq; apply this; simp [heq]
    conv => arg 3; rw [hx11]
    sym_branch hq0
    · have hq_eq : q = 0 := by
        have h32 := beq_iff_eq.mp hq0
        rw [truncate32_ofNat64] at h32
        have := congrArg BitVec.toNat h32
        have hp32 : (2 ^ 32 : Nat) = 4294967296 := rfl
        simp only [BitVec.toNat_ofNat, hp32,
          Nat.mod_eq_of_lt (show q < 4294967296 by omega), Nat.zero_mod] at this
        exact this
      rcases hcases with ⟨heq, _⟩ | ⟨_, _, hsuf⟩ | ⟨_, hge1, _⟩
      · exact absurd heq hv_ne
      · subst hsuf
        sym_generalize_regs rbNext keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28,
          v8, v9, v10, v11, v12, v13, v14, v15, x1, x10]
        refine Reaches.mono_pre (by sep_perm)
          (display_u32_at_fc vt valPtr vdq v fmtPtr dataPtr fdq flags prec s rb0 rbNext pos
            hsp hsp_bnd hfmt_al hfmt_bnd hflag21 hflag23 hpos_len
            (by rw [← hx1]; assumption) (by rw [← hx10]; assumption)
            ⟨by rw [← hsaved.sp_eq]; assumption,
             by rw [← hsaved.x19_eq]; assumption, by rw [← hsaved.x20_eq]; assumption,
             by rw [← hsaved.x21_eq]; assumption, by rw [← hsaved.x22_eq]; assumption,
             by rw [← hsaved.x23_eq]; assumption, by rw [← hsaved.x24_eq]; assumption,
             by rw [← hsaved.x25_eq]; assumption, by rw [← hsaved.x26_eq]; assumption,
             by rw [← hsaved.x27_eq]; assumption, by rw [← hsaved.x28_eq]; assumption,
             by rw [← hsaved.v8_eq]; assumption, by rw [← hsaved.v9_eq]; assumption,
             by rw [← hsaved.v10_eq]; assumption, by rw [← hsaved.v11_eq]; assumption,
             by rw [← hsaved.v12_eq]; assumption, by rw [← hsaved.v13_eq]; assumption,
             by rw [← hsaved.v14_eq]; assumption, by rw [← hsaved.v15_eq]; assumption⟩
            hcode_disp hsym_pad hcode_pad hcode_wp hven_pad hven_wp)
      · omega
    · have hq_ne : q ≠ 0 := by
        intro h0; apply beq_eq_false_iff_ne.mp hq0; subst h0; rfl
      rcases hcases with ⟨heq, _⟩ | ⟨_, h0, _⟩ | ⟨_, _, hfmt⟩
      · exact absurd heq hv_ne
      · exact absurd h0 hq_ne
      · have hpos_lo : 1 ≤ pos := by
          have hlen10 : (formatDecimalNat v.toNat).length ≤ 10 :=
            Pure.formatDecimalNat_length_le_pow 10 v.toNat (by decide) (by have := v.isLt; omega)
          have : (formatDecimalNat v.toNat).length = suffixBs.length + 1 := by
            rw [← hfmt]; simp
          omega
        sym_generalize_regs rbNext keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28,
          v8, v9, v10, v11, v12, v13, v14, v15, x1, x8, x10, x11]
        refine Reaches.mono_pre (by sep_perm)
          (display_u32_at_e4 vt valPtr vdq v fmtPtr dataPtr fdq flags prec s rb0 rbNext q pos
            suffixBs hsp hsp_bnd hfmt_al hfmt_bnd hflag21 hflag23 hq hpos_lo hpos_len hfmt
            (by rw [← hx1]; assumption) (by rw [← hx8]; assumption)
            (by rw [← hx10]; assumption) (by assumption)
            ⟨by rw [← hsaved.sp_eq]; assumption,
             by rw [← hsaved.x19_eq]; assumption, by rw [← hsaved.x20_eq]; assumption,
             by rw [← hsaved.x21_eq]; assumption, by rw [← hsaved.x22_eq]; assumption,
             by rw [← hsaved.x23_eq]; assumption, by rw [← hsaved.x24_eq]; assumption,
             by rw [← hsaved.x25_eq]; assumption, by rw [← hsaved.x26_eq]; assumption,
             by rw [← hsaved.x27_eq]; assumption, by rw [← hsaved.x28_eq]; assumption,
             by rw [← hsaved.v8_eq]; assumption, by rw [← hsaved.v9_eq]; assumption,
             by rw [← hsaved.v10_eq]; assumption, by rw [← hsaved.v11_eq]; assumption,
             by rw [← hsaved.v12_eq]; assumption, by rw [← hsaved.v13_eq]; assumption,
             by rw [← hsaved.v14_eq]; assumption, by rw [← hsaved.v15_eq]; assumption⟩
            hcode_disp hlut hsym_pad hcode_pad hcode_wp hven_pad hven_wp)

/-! ## Block 4: Two-Digit Step (`+0xac .. +0xdc`) -/

private theorem display_u32_at_ac {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (s : σ) (rb0 rb : MachineRegs) (q pos : Nat) (suffixBs : List (BitVec 8))
    (hsp : rb0.sp.toNat % 16 = 0) (hsp_bnd : 32 ≤ rb0.sp.toNat)
    (hfmt_al : fmtPtr.toNat % 8 = 0) (hfmt_bnd : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hflag21 : flags &&& 0x200000#32 = 0#32) (hflag23 : flags &&& 0x800000#32 = 0#32)
    (hq_lo : 10 ≤ q) (hq_hi : q < 1000) (hpos_len : pos + suffixBs.length = 10)
    (hfmt : formatDecimalNat q ++ suffixBs = formatDecimalNat v.toNat)
    (hx1 : rb.x1 = fmtPtr)
    (hx8 : rb.x8 = pl.atomAddr decLutAtom.id)
    (hx9 : rb.x9 = v.zeroExtend 64)
    (hx10 : rb.x10 = BitVec.ofNat 64 pos)
    (hx11 : rb.x11 = BitVec.ofNat 64 q)
    (hsaved : U32Saved rb0 rb)
    (hcode_disp : ctx ⊢ CodeAtomLoaded dispU32Atom pl)
    (hlut : ctx ⊢ RODataAtomLoaded decLutAtom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_pad : pl.veneerAt dispU32Atom.id 0x11c = none)
    (hven_wp : pl.veneerAt
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    Reaches onExit (pl.atomAddr dispU32Atom.id + 0xac#64)
      (ctx ∗ regsOwn rb ∗ U32Frame vt valPtr vdq v fmtPtr dataPtr fdq flags prec s rb0 pos suffixBs)
      (U32Post vt valPtr vdq v fmtPtr dataPtr fdq flags prec s rb0) := by
  have hv_ne : v ≠ 0#32 := by
    intro h0
    have h1 : formatDecimalNat 0 = [Pure.digitAscii 0] := Pure.formatDecimalNat_lt_10 (by decide)
    have hq_len : 2 ≤ (formatDecimalNat q).length := by
      by_cases h100 : q < 100
      · rw [Pure.formatDecimalNat_10_to_99 hq_lo h100]; simp
      · rw [Pure.formatDecimalNat_100_to_999 (by omega) hq_hi]; simp
    have hlen_eq := congrArg List.length hfmt
    rw [List.length_append, h0, show (0#32 : BitVec 32).toNat = 0 from rfl, h1] at hlen_eq
    simp at hlen_eq; omega
  have hpos_lo : 2 ≤ pos := by
    have hlen10 : (formatDecimalNat v.toNat).length ≤ 10 :=
      Pure.formatDecimalNat_length_le_pow 10 v.toNat (by decide) (by have := v.isLt; omega)
    have hq_len : 2 ≤ (formatDecimalNat q).length := by
      by_cases h100 : q < 100
      · rw [Pure.formatDecimalNat_10_to_99 hq_lo h100]; simp
      · rw [Pure.formatDecimalNat_100_to_999 (by omega) hq_hi]; simp
    have hlen_eq := congrArg List.length hfmt
    simp only [List.length_append] at hlen_eq
    omega
  dsimp only [U32Frame]
  apply Reaches.dupl_pers (C := ctx)
  apply Reaches.dupl_pers (C := ctx)
  sep_apply hcode_disp
  have hlut_pair : ctx ⊢
      ptsTo (pl.atomAddr decLutAtom.id + (BitVec.ofNat 64 (q % 100) <<< 1)) .discarded
        (Pure.twoDigitsAscii (q % 100)) := by
    rw [shl1_ofNat64 (Nat.mod_lt q (by decide))]
    exact Entails.trans hlut (lut_extract_pair (pl := pl) (k := q % 100) (Nat.mod_lt q (by decide)))
  sep_apply hlut_pair
  sep_rw [ptsToUninit_split_tail (rb0.sp - 32#64 + 6#64) (pos := pos) (k := 2) hpos_lo (by omega)]
  have hslot2 : ptsToUninit ((rb0.sp - 32#64 + 6#64) + BitVec.ofNat 64 (pos - 2)) 2 =
      ptsToUninit (rb0.sp - 32#64 + BitVec.ofNat 64 (6 + (pos - 2))) 2 := by
    rw [bv64_add_ofNat_step (rb0.sp - 32#64) (a := 6) (b := pos - 2) (by omega)]
  sep_rw [hslot2]
  norm_regs
  conv => arg 3; rw [hsaved.sp_eq, hx1, hx8, hx9, hx10, hx11]
  sym_steps to 0xd0
  have hq1_eq : BitVec.truncate 32
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.ofNat 32 q) >>> 2 &&&
            BitVec.ofNat 64 (Nat.shiftLeft 1 14 - 1)) * 5243#32) >>> 17) =
      BitVec.ofNat 32 (q / 100) := by
    rw [ubfx_2_14_w32, lsr17_w32]
    exact div100_chain_w32 (by omega)
  have hr_eq : BitVec.zeroExtend 64
      (BitVec.ofNat 32 q - BitVec.ofNat 32 (q / 100) * 100#32) &&& 0xffff#64 =
      BitVec.ofNat 64 (q % 100) := by
    rw [mod100_msub_w32, zext64_ofNat32 (by omega)]
    exact bv64_and_ffff_small (Nat.mod_lt q (by decide))
  conv =>
    arg 3
    rw [show BitVec.truncate 32 0#64 = 0#32 from rfl, BitVec.zero_add,
      show BitVec.truncate 32 5243#64 = 5243#32 from rfl,
      show BitVec.truncate 32 100#64 = 100#32 from rfl,
      truncate32_ofNat64, hq1_eq, hr_eq,
      show BitVec.ofNat 64 pos - 2#64 = BitVec.ofNat 64 (pos - 2) from
        bv64_sub_ofNat hpos_lo (by omega),
      zext64_ofNat32 (show q / 100 < 2 ^ 32 by omega)]
  sym_steps to 0xdc
  conv =>
    arg 3
    rw [truncate16_zext64_16, focus_readSlice_zero_exact (Pure.twoDigitsAscii_length _),
      leBytes16_word16_twoDigits (Nat.mod_lt q (by decide)),
      ← bv64_add_ofNat_step (rb0.sp - 32#64) (a := 6) (b := pos - 2) (by omega),
      truncate32_ofNat64 (q / 100), zext64_ofNat32 (show q / 100 < 2 ^ 32 by omega),
      show BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
        BitVec.ofNat 64 (q / 100))) = BitVec.ofNat 64 (q / 100) by
        rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl,
          BitVec.zero_or, truncate32_ofNat64, zext64_ofNat32 (by omega)]]
  have hmerge : (ptsTo ((rb0.sp - 32#64 + 6#64) + BitVec.ofNat 64 (pos - 2)) .full
        (Pure.twoDigitsAscii (q % 100)) ∗
      ptsTo ((rb0.sp - 32#64 + 6#64) + BitVec.ofNat 64 pos) .full suffixBs) =
      ptsTo ((rb0.sp - 32#64 + 6#64) + BitVec.ofNat 64 (pos - 2)) .full
        (Pure.twoDigitsAscii (q % 100) ++ suffixBs) := by
    have hm := ptsTo_merge_suffix (rb0.sp - 32#64 + 6#64) (off := pos - 2)
      (Pure.twoDigitsAscii (q % 100)) suffixBs (by simp; omega)
    simp only [Pure.twoDigitsAscii_length, show pos - 2 + 2 = pos by omega] at hm
    exact hm
  sep_rw [hmerge]
  have hcases_next :
      (v = 0#32 ∧ q / 100 = 0 ∧ pos - 2 = 10 ∧ Pure.twoDigitsAscii (q % 100) ++ suffixBs = []) ∨
      (v ≠ 0#32 ∧ q / 100 = 0 ∧ Pure.twoDigitsAscii (q % 100) ++ suffixBs = formatDecimalNat v.toNat) ∨
      (v ≠ 0#32 ∧ 1 ≤ q / 100 ∧
        Pure.digitAscii (q / 100) :: (Pure.twoDigitsAscii (q % 100) ++ suffixBs) =
          formatDecimalNat v.toNat) := by
    by_cases h100 : q < 100
    · right; left
      refine ⟨hv_ne, by omega, ?_⟩
      rw [Nat.mod_eq_of_lt h100, ← Pure.formatDecimalNat_10_to_99 hq_lo h100]
      exact hfmt
    · right; right
      refine ⟨hv_ne, by omega, ?_⟩
      rw [← List.cons_append, ← Pure.formatDecimalNat_100_to_999 (by omega) hq_hi]
      exact hfmt
  sym_generalize_regs rbNext keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28,
    v8, v9, v10, v11, v12, v13, v14, v15, x1, x8, x9, x10, x11]
  refine Reaches.mono_pre (by dsimp only [U32Frame]; sep_perm)
    (display_u32_at_dc vt valPtr vdq v fmtPtr dataPtr fdq flags prec s rb0 rbNext
      (q / 100) (pos - 2) (Pure.twoDigitsAscii (q % 100) ++ suffixBs)
      hsp hsp_bnd hfmt_al hfmt_bnd hflag21 hflag23
      (by omega) (by simp; omega) hcases_next
      (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
      ⟨by assumption,
       by rw [← hsaved.x19_eq]; assumption, by rw [← hsaved.x20_eq]; assumption,
       by rw [← hsaved.x21_eq]; assumption, by rw [← hsaved.x22_eq]; assumption,
       by rw [← hsaved.x23_eq]; assumption, by rw [← hsaved.x24_eq]; assumption,
       by rw [← hsaved.x25_eq]; assumption, by rw [← hsaved.x26_eq]; assumption,
       by rw [← hsaved.x27_eq]; assumption, by rw [← hsaved.x28_eq]; assumption,
       by rw [← hsaved.v8_eq]; assumption, by rw [← hsaved.v9_eq]; assumption,
       by rw [← hsaved.v10_eq]; assumption, by rw [← hsaved.v11_eq]; assumption,
       by rw [← hsaved.v12_eq]; assumption, by rw [← hsaved.v13_eq]; assumption,
       by rw [← hsaved.v14_eq]; assumption, by rw [← hsaved.v15_eq]; assumption⟩
      hcode_disp hlut hsym_pad hcode_pad hcode_wp hven_pad hven_wp)

/-! ## Block 5: Four-Digit Loop Exit (`+0x8c .. +0x98`) & Single Iteration (`+0x48 .. +0x88`) -/

private theorem display_u32_at_8c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (s : σ) (rb0 rb : MachineRegs) (q pos : Nat) (suffixBs : List (BitVec 8))
    (hsp : rb0.sp.toNat % 16 = 0) (hsp_bnd : 32 ≤ rb0.sp.toNat)
    (hfmt_al : fmtPtr.toNat % 8 = 0) (hfmt_bnd : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hflag21 : flags &&& 0x200000#32 = 0#32) (hflag23 : flags &&& 0x800000#32 = 0#32)
    (hv_ne : v ≠ 0#32) (hq_hi : q < 1000) (hpos_len : pos + suffixBs.length = 10)
    (hfmt : (if q = 0 then [] else formatDecimalNat q) ++ suffixBs = formatDecimalNat v.toNat)
    (hx1 : rb.x1 = fmtPtr)
    (hx8 : rb.x8 = pl.atomAddr decLutAtom.id)
    (hx9 : rb.x9 = v.zeroExtend 64)
    (hx10 : rb.x10 = BitVec.ofNat 64 pos - 10#64)
    (hx11 : rb.x11 = BitVec.ofNat 64 q)
    (hsaved : U32Saved rb0 rb)
    (hcode_disp : ctx ⊢ CodeAtomLoaded dispU32Atom pl)
    (hlut : ctx ⊢ RODataAtomLoaded decLutAtom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_pad : pl.veneerAt dispU32Atom.id 0x11c = none)
    (hven_wp : pl.veneerAt
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    Reaches onExit (pl.atomAddr dispU32Atom.id + 0x8c#64)
      (ctx ∗ regsOwn rb ∗ U32Frame vt valPtr vdq v fmtPtr dataPtr fdq flags prec s rb0 pos suffixBs)
      (U32Post vt valPtr vdq v fmtPtr dataPtr fdq flags prec s rb0) := by
  apply Reaches.dupl_pers (C := ctx)
  sep_apply hcode_disp
  norm_regs
  conv => arg 3; rw [hx1, hx8, hx9, hx10, hx11]
  sym_steps to 0x94
  sym_branch hhi
  · have hq_lo : 10 ≤ q := by
      have hgt : (9#32 : BitVec 32) < BitVec.ofNat 32 q := by
        rw [← truncate32_ofNat64]
        exact of_decide_eq_true (by simpa using hhi)
      rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show q < 2 ^ 32 by omega)] at hgt
      omega
    simp only [show q ≠ 0 by omega, ↓reduceIte] at hfmt
    sym_generalize_regs rbNext keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28,
      v8, v9, v10, v11, v12, v13, v14, v15, x1, x8, x9, x10, x11]
    refine Reaches.mono_pre (by sep_perm)
      (display_u32_at_ac vt valPtr vdq v fmtPtr dataPtr fdq flags prec s rb0 rbNext q pos suffixBs
        hsp hsp_bnd hfmt_al hfmt_bnd hflag21 hflag23 hq_lo hq_hi hpos_len hfmt
        (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
        ⟨by rw [← hsaved.sp_eq]; assumption,
         by rw [← hsaved.x19_eq]; assumption, by rw [← hsaved.x20_eq]; assumption,
         by rw [← hsaved.x21_eq]; assumption, by rw [← hsaved.x22_eq]; assumption,
         by rw [← hsaved.x23_eq]; assumption, by rw [← hsaved.x24_eq]; assumption,
         by rw [← hsaved.x25_eq]; assumption, by rw [← hsaved.x26_eq]; assumption,
         by rw [← hsaved.x27_eq]; assumption, by rw [← hsaved.x28_eq]; assumption,
         by rw [← hsaved.v8_eq]; assumption, by rw [← hsaved.v9_eq]; assumption,
         by rw [← hsaved.v10_eq]; assumption, by rw [← hsaved.v11_eq]; assumption,
         by rw [← hsaved.v12_eq]; assumption, by rw [← hsaved.v13_eq]; assumption,
         by rw [← hsaved.v14_eq]; assumption, by rw [← hsaved.v15_eq]; assumption⟩
        hcode_disp hlut hsym_pad hcode_pad hcode_wp hven_pad hven_wp)
  · have hq_le9 : q < 10 := by
      have hn : ¬((9#32 : BitVec 32) < BitVec.ofNat 32 q) := by
        rw [← truncate32_ofNat64]
        exact of_decide_eq_false (by simpa using hhi)
      rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show q < 2 ^ 32 by omega)] at hn
      omega
    sym_steps to 0xdc
    have hcases_dc :
        (v = 0#32 ∧ q = 0 ∧ pos = 10 ∧ suffixBs = []) ∨
        (v ≠ 0#32 ∧ q = 0 ∧ suffixBs = formatDecimalNat v.toNat) ∨
        (v ≠ 0#32 ∧ 1 ≤ q ∧ Pure.digitAscii q :: suffixBs = formatDecimalNat v.toNat) := by
      by_cases hq0 : q = 0
      · right; left; subst hq0; simpa using ⟨hv_ne, hfmt⟩
      · right; right
        refine ⟨hv_ne, by omega, ?_⟩
        simp only [hq0, ↓reduceIte, Pure.formatDecimalNat_lt_10 hq_le9, List.singleton_append] at hfmt
        exact hfmt
    sym_generalize_regs rbNext keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28,
      v8, v9, v10, v11, v12, v13, v14, v15, x1, x8, x9, x10, x11]
    refine Reaches.mono_pre (by sep_perm)
      (display_u32_at_dc vt valPtr vdq v fmtPtr dataPtr fdq flags prec s rb0 rbNext q pos suffixBs
        hsp hsp_bnd hfmt_al hfmt_bnd hflag21 hflag23 hq_le9 hpos_len hcases_dc
        (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
        ⟨by rw [← hsaved.sp_eq]; assumption,
         by rw [← hsaved.x19_eq]; assumption, by rw [← hsaved.x20_eq]; assumption,
         by rw [← hsaved.x21_eq]; assumption, by rw [← hsaved.x22_eq]; assumption,
         by rw [← hsaved.x23_eq]; assumption, by rw [← hsaved.x24_eq]; assumption,
         by rw [← hsaved.x25_eq]; assumption, by rw [← hsaved.x26_eq]; assumption,
         by rw [← hsaved.x27_eq]; assumption, by rw [← hsaved.x28_eq]; assumption,
         by rw [← hsaved.v8_eq]; assumption, by rw [← hsaved.v9_eq]; assumption,
         by rw [← hsaved.v10_eq]; assumption, by rw [← hsaved.v11_eq]; assumption,
         by rw [← hsaved.v12_eq]; assumption, by rw [← hsaved.v13_eq]; assumption,
         by rw [← hsaved.v14_eq]; assumption, by rw [← hsaved.v15_eq]; assumption⟩
        hcode_disp hlut hsym_pad hcode_pad hcode_wp hven_pad hven_wp)

private theorem bv64_loop_slot6 (buf : BitVec 64) {pos : Nat} (h4 : 4 ≤ pos) (h10 : pos ≤ 10) :
    (buf + (BitVec.ofNat 64 pos - 10#64)) + 6#64 = buf + BitVec.ofNat 64 (pos - 4) := by
  rw [BitVec.add_assoc]; congr 1
  have h1 : BitVec.ofNat 64 pos = BitVec.ofNat 64 (pos - 4) + 4#64 := by
    apply BitVec.eq_of_toNat_eq
    have hp64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (4#64 : BitVec 64).toNat = 4 from rfl,
      hp64]; omega
  rw [h1]
  bv_omega

private theorem bv64_loop_slot8 (buf : BitVec 64) {pos : Nat} (h4 : 4 ≤ pos) (h10 : pos ≤ 10) :
    (buf + (BitVec.ofNat 64 pos - 10#64)) + 8#64 = buf + BitVec.ofNat 64 (pos - 2) := by
  rw [BitVec.add_assoc]; congr 1
  have h1 : BitVec.ofNat 64 pos = BitVec.ofNat 64 (pos - 2) + 2#64 := by
    apply BitVec.eq_of_toNat_eq
    have hp64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (2#64 : BitVec 64).toNat = 2 from rfl,
      hp64]; omega
  rw [h1]
  bv_omega

private theorem bv64_sub10_sub4 {pos : Nat} (h4 : 4 ≤ pos) (h10 : pos ≤ 10) :
    (BitVec.ofNat 64 pos - 10#64) - 4#64 = BitVec.ofNat 64 (pos - 4) - 10#64 := by
  have h1 : BitVec.ofNat 64 pos = BitVec.ofNat 64 (pos - 4) + 4#64 := by
    apply BitVec.eq_of_toNat_eq
    have hp64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (4#64 : BitVec 64).toNat = 4 from rfl,
      hp64]; omega
  rw [h1]
  bv_omega

set_option maxHeartbeats 400000 in
/-- Single iteration of the 4-digit loop (`+0x48 .. +0x88`) parameterized by continuations for
    the back-edge (`n > 9999999`, i.e. `n / 10000 ≥ 1000`) and loop exit (`n ≤ 9999999`). -/
private theorem display_u32_loop_iter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (s : σ) (rb0 rb : MachineRegs) (n pos : Nat) (suffixBs : List (BitVec 8))
    (hsp : rb0.sp.toNat % 16 = 0) (hsp_bnd : 32 ≤ rb0.sp.toNat)
    (hfmt_al : fmtPtr.toNat % 8 = 0) (hfmt_bnd : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hflag21 : flags &&& 0x200000#32 = 0#32) (hflag23 : flags &&& 0x800000#32 = 0#32)
    (hv_ne : v ≠ 0#32) (hn_lo : 1000 ≤ n) (hn_hi : n < 2 ^ 32)
    (hpos_lo : 4 ≤ pos) (hpos_len : pos + suffixBs.length = 10)
    (hfmt : formatDecimalNat n ++ suffixBs = formatDecimalNat v.toNat)
    (hx1 : rb.x1 = fmtPtr)
    (hx8 : rb.x8 = pl.atomAddr decLutAtom.id)
    (hx9 : rb.x9 = v.zeroExtend 64)
    (hx10 : rb.x10 = BitVec.ofNat 64 pos - 10#64)
    (hx11 : rb.x11 = BitVec.ofNat 64 n)
    (hx12 : rb.x12 = 0xd1b71759#64)
    (hx13 : rb.x13 = 10000#64)
    (hx14 : rb.x14 = 5243#64)
    (hx15 : rb.x15 = 100#64)
    (hx16 : rb.x16 = rb0.sp - 32#64 + 6#64)
    (hx17 : rb.x17 = 0x0098967f#64)
    (hsaved : U32Saved rb0 rb)
    (hcode_disp : ctx ⊢ CodeAtomLoaded dispU32Atom pl)
    (hlut : ctx ⊢ RODataAtomLoaded decLutAtom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_pad : pl.veneerAt dispU32Atom.id 0x11c = none)
    (hven_wp : pl.veneerAt
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none)
    (hback : ∀ (rbNext : MachineRegs),
      9999999 < n →
      rbNext.x1 = fmtPtr →
      rbNext.x8 = pl.atomAddr decLutAtom.id →
      rbNext.x9 = v.zeroExtend 64 →
      rbNext.x10 = BitVec.ofNat 64 (pos - 4) - 10#64 →
      rbNext.x11 = BitVec.ofNat 64 (n / 10000) →
      rbNext.x12 = 0xd1b71759#64 →
      rbNext.x13 = 10000#64 →
      rbNext.x14 = 5243#64 →
      rbNext.x15 = 100#64 →
      rbNext.x16 = rb0.sp - 32#64 + 6#64 →
      rbNext.x17 = 0x0098967f#64 →
      U32Saved rb0 rbNext →
      Reaches onExit (pl.atomAddr dispU32Atom.id + 0x48#64)
        (ctx ∗ regsOwn rbNext ∗ U32Frame vt valPtr vdq v fmtPtr dataPtr fdq flags prec s rb0
          (pos - 4) (Pure.fourDigitsAscii (n % 10000) ++ suffixBs))
        (U32Post vt valPtr vdq v fmtPtr dataPtr fdq flags prec s rb0)) :
    Reaches onExit (pl.atomAddr dispU32Atom.id + 0x48#64)
      (ctx ∗ regsOwn rb ∗ U32Frame vt valPtr vdq v fmtPtr dataPtr fdq flags prec s rb0 pos suffixBs)
      (U32Post vt valPtr vdq v fmtPtr dataPtr fdq flags prec s rb0) := by
  let r := n % 10000
  let r1 := r / 100
  let r0 := r % 100
  have hr_lt : r < 10000 := Nat.mod_lt n (by decide)
  have hr1_lt : r1 < 100 := by dsimp [r1]; omega
  have hr0_lt : r0 < 100 := Nat.mod_lt r (by decide)
  dsimp only [U32Frame]
  apply Reaches.dupl_pers (C := ctx)
  apply Reaches.dupl_pers (C := ctx)
  apply Reaches.dupl_pers (C := ctx)
  sep_apply hcode_disp
  have hlut_r1 : ctx ⊢
      ptsTo (pl.atomAddr decLutAtom.id +
        (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 r1)) <<< 1)) .discarded
        (Pure.twoDigitsAscii r1) := by
    rw [uxtw1_ofNat64 hr1_lt]
    exact Entails.trans hlut (lut_extract_pair (pl := pl) (k := r1) hr1_lt)
  have hlut_r0 : ctx ⊢
      ptsTo (pl.atomAddr decLutAtom.id + ((BitVec.ofNat 64 r0 &&& 0xffff#64) <<< 1)) .discarded
        (Pure.twoDigitsAscii r0) := by
    rw [bv64_and_ffff_small hr0_lt, shl1_ofNat64 hr0_lt]
    exact Entails.trans hlut (lut_extract_pair (pl := pl) (k := r0) hr0_lt)
  sep_apply hlut_r1
  sep_apply hlut_r0
  sep_rw [ptsToUninit_split_four2 (rb0.sp - 32#64 + 6#64) hpos_lo (by omega)]
  have hslot6_uninit :
      ptsToUninit ((rb0.sp - 32#64 + 6#64) + BitVec.ofNat 64 (pos - 4)) 2 =
      ptsToUninit ((rb0.sp - 32#64 + 6#64 + (BitVec.ofNat 64 pos - 10#64)) + 6#64) 2 := by
    rw [bv64_loop_slot6 _ hpos_lo (by omega)]
  have hslot8_uninit :
      ptsToUninit ((rb0.sp - 32#64 + 6#64) + BitVec.ofNat 64 (pos - 2)) 2 =
      ptsToUninit ((rb0.sp - 32#64 + 6#64 + (BitVec.ofNat 64 pos - 10#64)) + 8#64) 2 := by
    rw [bv64_loop_slot8 _ hpos_lo (by omega)]
  sep_rw [hslot6_uninit]
  sep_rw [hslot8_uninit]
  norm_regs
  conv => arg 3; rw [hsaved.sp_eq, hx1, hx8, hx9, hx10, hx11, hx12, hx13, hx14, hx15, hx16, hx17]
  sym_steps to 0x74
  have hq_eq : (BitVec.ofNat 64 n *
      BitVec.zeroExtend 64 (BitVec.truncate 32 0xd1b71759#64)) >>> 45 =
      BitVec.ofNat 64 (n / 10000) := by
    rw [← zext64_ofNat32 hn_hi,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 0xd1b71759#64) = 0xd1b71759#64 by decide]
    exact umull_lsr45_div10000 hn_hi
  have hr_w32 : BitVec.ofNat 32 n - BitVec.ofNat 32 (n / 10000) * 10000#32 = BitVec.ofNat 32 r :=
    mod10000_msub_w32 n
  have hr1_eq : BitVec.truncate 32
      (BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 r) >>> 2 &&&
          BitVec.ofNat 64 (Nat.shiftLeft 1 14 - 1)) * 5243#32) >>> 17) =
      BitVec.ofNat 32 r1 := by
    rw [ubfx_2_14_w32, lsr17_w32]
    exact div100_chain_w32 hr_lt
  have hr0_w32 : BitVec.ofNat 32 r - BitVec.ofNat 32 r1 * 100#32 = BitVec.ofNat 32 r0 :=
    mod100_msub_w32 r
  have hz_r1 : BitVec.zeroExtend 64 (BitVec.ofNat 32 r1) = BitVec.ofNat 64 r1 :=
    zext64_ofNat32 (by omega)
  have hz_r0 : BitVec.zeroExtend 64 (BitVec.ofNat 32 r0) = BitVec.ofNat 64 r0 :=
    zext64_ofNat32 (by omega)
  conv =>
    arg 3
    rw [truncate32_ofNat64 n, zext64_ofNat32 hn_hi,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl,
      show BitVec.truncate 32 0#64 = 0#32 from rfl,
      BitVec.zero_or, BitVec.zero_add,
      truncate32_ofNat64 n, hq_eq, truncate32_ofNat64 (n / 10000),
      show BitVec.truncate 32 10000#64 = 10000#32 from rfl,
      show BitVec.truncate 32 5243#64 = 5243#32 from rfl,
      show BitVec.truncate 32 100#64 = 100#32 from rfl,
      hr_w32, hr1_eq,
      hr0_w32, hz_r1, hz_r0, bv64_sub10_sub4 hpos_lo (by omega)]
  sym_steps to 0x88
  conv =>
    arg 3
    rw [truncate16_zext64_16, truncate16_zext64_16,
      focus_readSlice_zero_exact (Pure.twoDigitsAscii_length r1),
      focus_readSlice_zero_exact (Pure.twoDigitsAscii_length r0),
      leBytes16_word16_twoDigits hr1_lt, leBytes16_word16_twoDigits hr0_lt,
      bv64_loop_slot6 _ hpos_lo (by omega),
      bv64_loop_slot8 _ hpos_lo (by omega)]
  have hmerge4 :
      (ptsTo ((rb0.sp - 32#64 + 6#64) + BitVec.ofNat 64 (pos - 4)) .full (Pure.twoDigitsAscii r1) ∗
        ptsTo ((rb0.sp - 32#64 + 6#64) + BitVec.ofNat 64 (pos - 2)) .full (Pure.twoDigitsAscii r0) ∗
        ptsTo ((rb0.sp - 32#64 + 6#64) + BitVec.ofNat 64 pos) .full suffixBs) =
      ptsTo ((rb0.sp - 32#64 + 6#64) + BitVec.ofNat 64 (pos - 4)) .full
        (Pure.fourDigitsAscii r ++ suffixBs) := by
    have hm1 := ptsTo_merge_suffix (rb0.sp - 32#64 + 6#64) (off := pos - 2)
      (Pure.twoDigitsAscii r0) suffixBs (by simp; omega)
    simp only [Pure.twoDigitsAscii_length, show pos - 2 + 2 = pos by omega] at hm1
    have hm2 := ptsTo_merge_suffix (rb0.sp - 32#64 + 6#64) (off := pos - 4)
      (Pure.twoDigitsAscii r1) (Pure.twoDigitsAscii r0 ++ suffixBs) (by simp; omega)
    simp only [Pure.twoDigitsAscii_length, show pos - 4 + 2 = pos - 2 by omega] at hm2
    rw [hm1, hm2, ← List.append_assoc]
    rfl
  sep_rw [hmerge4]
  sym_branch hgt
  · have hn_gt : 9999999 < n := by
      have hbv : (0x0098967f#32 : BitVec 32) < BitVec.ofNat 32 n :=
        of_decide_eq_true (by simpa using hgt)
      rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_hi] at hbv
      omega
    sym_generalize_regs rbNext keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28,
      v8, v9, v10, v11, v12, v13, v14, v15,
      x1, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17]
    refine Reaches.mono_pre (by dsimp only [U32Frame]; sep_perm)
      (hback rbNext hn_gt (by assumption) (by assumption) (by assumption) (by assumption)
        (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
        (by assumption) (by assumption)
        ⟨by assumption,
         by rw [← hsaved.x19_eq]; assumption, by rw [← hsaved.x20_eq]; assumption,
         by rw [← hsaved.x21_eq]; assumption, by rw [← hsaved.x22_eq]; assumption,
         by rw [← hsaved.x23_eq]; assumption, by rw [← hsaved.x24_eq]; assumption,
         by rw [← hsaved.x25_eq]; assumption, by rw [← hsaved.x26_eq]; assumption,
         by rw [← hsaved.x27_eq]; assumption, by rw [← hsaved.x28_eq]; assumption,
         by rw [← hsaved.v8_eq]; assumption, by rw [← hsaved.v9_eq]; assumption,
         by rw [← hsaved.v10_eq]; assumption, by rw [← hsaved.v11_eq]; assumption,
         by rw [← hsaved.v12_eq]; assumption, by rw [← hsaved.v13_eq]; assumption,
         by rw [← hsaved.v14_eq]; assumption, by rw [← hsaved.v15_eq]; assumption⟩)
  · have hn_le : n ≤ 9999999 := by
      have hnbv : ¬((0x0098967f#32 : BitVec 32) < BitVec.ofNat 32 n) :=
        of_decide_eq_false (by simpa using hgt)
      rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_hi] at hnbv
      omega
    have hfmt_next :
        (if n / 10000 = 0 then [] else formatDecimalNat (n / 10000)) ++
          (Pure.fourDigitsAscii r ++ suffixBs) = formatDecimalNat v.toNat := by
      rw [← List.append_assoc, ← Pure.formatDecimalNat_ge_1000 hn_lo]
      exact hfmt
    sym_generalize_regs rbNext keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28,
      v8, v9, v10, v11, v12, v13, v14, v15, x1, x8, x9, x10, x11]
    refine Reaches.mono_pre (by dsimp only [U32Frame]; sep_perm)
      (display_u32_at_8c vt valPtr vdq v fmtPtr dataPtr fdq flags prec s rb0 rbNext
        (n / 10000) (pos - 4) (Pure.fourDigitsAscii r ++ suffixBs)
        hsp hsp_bnd hfmt_al hfmt_bnd hflag21 hflag23 hv_ne (by omega)
        (by simp; omega) hfmt_next
        (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
        ⟨by assumption,
         by rw [← hsaved.x19_eq]; assumption, by rw [← hsaved.x20_eq]; assumption,
         by rw [← hsaved.x21_eq]; assumption, by rw [← hsaved.x22_eq]; assumption,
         by rw [← hsaved.x23_eq]; assumption, by rw [← hsaved.x24_eq]; assumption,
         by rw [← hsaved.x25_eq]; assumption, by rw [← hsaved.x26_eq]; assumption,
         by rw [← hsaved.x27_eq]; assumption, by rw [← hsaved.x28_eq]; assumption,
         by rw [← hsaved.v8_eq]; assumption, by rw [← hsaved.v9_eq]; assumption,
         by rw [← hsaved.v10_eq]; assumption, by rw [← hsaved.v11_eq]; assumption,
         by rw [← hsaved.v12_eq]; assumption, by rw [← hsaved.v13_eq]; assumption,
         by rw [← hsaved.v14_eq]; assumption, by rw [← hsaved.v15_eq]; assumption⟩
        hcode_disp hlut hsym_pad hcode_pad hcode_wp hven_pad hven_wp)

/-! ## Top-Level Entry & Exported `@[fn_spec]` -/

private theorem movk_d1b71759 :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 5977#64) &&& 18446744069414649855#64 |||
          3518431232#64)) = 0xd1b71759#64 := by
  decide

private theorem movk_0098967f :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 38527#64) &&& 18446744069414649855#64 |||
          9961472#64)) = 0x0098967f#64 := by
  decide

private theorem mov_w_zext32 (v : BitVec 32) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| v.zeroExtend 64)) =
      v.zeroExtend 64 := by
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.zero_or]
  congr 1
  exact BitVec.setWidth_setWidth_of_le v (by decide)

set_option maxHeartbeats 400000 in
/-- Atom-level verification of `<u32 as core::fmt::Display>::fmt`. -/
theorem display_u32_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hcode_disp : ctx ⊢
      CodeAtomLoaded rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_pad : pl.veneerAt
      rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom.id 0x11c = none)
    (hven_wp : pl.veneerAt
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom.id)
      ctx
      (displayU32Spec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [displayU32Spec]
  apply Reaches.assert_pure
    (φ := rb0.x0 = valPtr ∧ rb0.x1 = fmtPtr ∧ valPtr.toNat % 4 = 0 ∧
      fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32)
    (by sep_frame)
  rintro ⟨hx0, hx1, hval_al, hfmt_al, hfmt_bnd, hflag21, hflag23⟩
  apply Reaches.dupl_pers (C := ctx)
  sep_apply hcode_disp
  sym_stack_alloc 32
  have hsp_bnd : 32 ≤ rb0.sp.toNat := by assumption
  stack_frame split (rb0.sp - 32#64) [6, 10, 16]
  norm_regs
  conv => arg 3; rw [hx0, hx1]
  sym_steps to 0x1c
  have hnil : ptsTo ((rb0.sp - 32#64 + 6#64) + BitVec.ofNat 64 10) .full ([] : List (BitVec 8)) =
      emp := ptsTo_nil _ _
  have hv_zext : v.zeroExtend 64 = BitVec.ofNat 64 v.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := v.isLt; omega)]
  have hsub32 : 32 + Nat.max 160 vt.stackNeed - 32 = Nat.max 160 vt.stackNeed :=
    Nat.add_sub_cancel_left 32 _
  sym_branch hlo
  · -- `v < 1000` (`+0x9c .. +0xa8`)
    have hv_lt1000 : v.toNat < 1000 := by
      have hbv : v < 1000#32 := of_decide_eq_true (by simpa using hlo)
      rw [BitVec.lt_def, show (1000#32 : BitVec 32).toNat = 1000 from rfl] at hbv
      exact hbv
    sym_steps to 0xa8
    conv =>
      arg 3
      rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 10#64) = BitVec.ofNat 64 10 from rfl,
        mov_w_zext32]
    sym_branch hle9
    · -- `v ≤ 9` -> `+0xdc`
      have hv_le9 : v.toNat < 10 := by
        have hbv : v ≤ 9#32 := of_decide_eq_true (by simpa using hle9)
        rw [BitVec.le_def, show (9#32 : BitVec 32).toNat = 9 from rfl] at hbv
        omega
      have hcases0 :
          (v = 0#32 ∧ v.toNat = 0 ∧ 10 = 10 ∧ ([] : List (BitVec 8)) = []) ∨
          (v ≠ 0#32 ∧ v.toNat = 0 ∧ [] = formatDecimalNat v.toNat) ∨
          (v ≠ 0#32 ∧ 1 ≤ v.toNat ∧ Pure.digitAscii v.toNat :: [] = formatDecimalNat v.toNat) := by
        by_cases hv0 : v = 0#32
        · left; subst hv0; exact ⟨rfl, rfl, rfl, rfl⟩
        · right; right
          have hpos : 1 ≤ v.toNat := by
            by_cases hz : v.toNat = 0
            · exact absurd (BitVec.eq_of_toNat_eq hz) hv0
            · omega
          exact ⟨hv0, hpos, (Pure.formatDecimalNat_lt_10 hv_le9).symm⟩
      sym_generalize_regs rbNext keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28,
        v8, v9, v10, v11, v12, v13, v14, v15, x1, x8, x9, x10, x11]
      refine Reaches.mono_pre (by dsimp only [U32Frame]; rw [hnil, hsub32]; sep_perm)
        (display_u32_at_dc vt valPtr vdq v fmtPtr dataPtr fdq flags prec s rb0 rbNext
          v.toNat 10 [] hsp hsp_bnd hfmt_al hfmt_bnd hflag21 hflag23 hv_le9 rfl hcases0
          (by assumption) (by assumption) (by assumption) (by assumption)
          (by rw [← hv_zext]; assumption)
          ⟨by assumption, by assumption, by assumption, by assumption, by assumption, by assumption,
           by assumption, by assumption, by assumption, by assumption, by assumption, by assumption,
           by assumption, by assumption, by assumption, by assumption, by assumption, by assumption,
           by assumption⟩
          hcode_disp hlut hsym_pad hcode_pad hcode_wp hven_pad hven_wp)
    · -- `10 ≤ v < 1000` -> `+0xac`
      have hv_ge10 : 10 ≤ v.toNat := by
        have hnbv : ¬(v ≤ 9#32) := of_decide_eq_false (by simpa using hle9)
        rw [BitVec.le_def, show (9#32 : BitVec 32).toNat = 9 from rfl] at hnbv
        omega
      sym_generalize_regs rbNext keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28,
        v8, v9, v10, v11, v12, v13, v14, v15, x1, x8, x9, x10, x11]
      refine Reaches.mono_pre (by dsimp only [U32Frame]; rw [hnil, hsub32]; sep_perm)
        (display_u32_at_ac vt valPtr vdq v fmtPtr dataPtr fdq flags prec s rb0 rbNext
          v.toNat 10 [] hsp hsp_bnd hfmt_al hfmt_bnd hflag21 hflag23 hv_ge10 hv_lt1000 rfl
          (List.append_nil _)
          (by assumption) (by assumption) (by assumption) (by assumption)
          (by rw [← hv_zext]; assumption)
          ⟨by assumption, by assumption, by assumption, by assumption, by assumption, by assumption,
           by assumption, by assumption, by assumption, by assumption, by assumption, by assumption,
           by assumption, by assumption, by assumption, by assumption, by assumption, by assumption,
           by assumption⟩
          hcode_disp hlut hsym_pad hcode_pad hcode_wp hven_pad hven_wp)
  · -- `1000 ≤ v < 2^32` (`+0x20 .. +0x48`)
    have hv_ge1000 : 1000 ≤ v.toNat := by
      have hnbv : ¬(v < 1000#32) := of_decide_eq_false (by simpa using hlo)
      rw [BitVec.lt_def, show (1000#32 : BitVec 32).toNat = 1000 from rfl] at hnbv
      omega
    have hv_ne : v ≠ 0#32 := by intro h0; subst h0; simp at hv_ge1000
    sym_steps to 0x48
    conv =>
      arg 3
      rw [mov_w_zext32, movk_d1b71759, movk_0098967f,
        show BitVec.zeroExtend 64 (BitVec.truncate 32 10000#64) = 10000#64 from rfl,
        show BitVec.zeroExtend 64 (BitVec.truncate 32 5243#64) = 5243#64 from rfl,
        show BitVec.zeroExtend 64 (BitVec.truncate 32 100#64) = 100#64 from rfl]
    sym_generalize_regs rbIter1 keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28,
      v8, v9, v10, v11, v12, v13, v14, v15,
      x1, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17]
    refine Reaches.mono_pre (by dsimp only [U32Frame]; rw [hnil, hsub32]; sep_perm)
      (display_u32_loop_iter vt valPtr vdq v fmtPtr dataPtr fdq flags prec s rb0 rbIter1
        v.toNat 10 [] hsp hsp_bnd hfmt_al hfmt_bnd hflag21 hflag23 hv_ne hv_ge1000 v.isLt
        (by decide) rfl (List.append_nil _)
        (by assumption) (by assumption) (by assumption)
        (by rw [show BitVec.ofNat 64 10 - 10#64 = 0#64 from rfl]; assumption)
        (by rw [← hv_zext]; assumption)
        (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
        (by assumption)
        ⟨by assumption, by assumption, by assumption, by assumption, by assumption, by assumption,
         by assumption, by assumption, by assumption, by assumption, by assumption, by assumption,
         by assumption, by assumption, by assumption, by assumption, by assumption, by assumption,
         by assumption⟩
        hcode_disp hlut hsym_pad hcode_pad hcode_wp hven_pad hven_wp
        (fun rbIter2 hv_gt hx1_2 hx8_2 hx9_2 hx10_2 hx11_2 hx12_2 hx13_2 hx14_2 hx15_2 hx16_2 hx17_2
            hsaved_2 =>
          -- Second (and final) iteration: `1000 ≤ v.toNat / 10000 ≤ 429496 ≤ 9999999`
          have hq_lo : 1000 ≤ v.toNat / 10000 := by omega
          have hq_lt : v.toNat / 10000 < 2 ^ 32 := by have := v.isLt; omega
          have hq_le : v.toNat / 10000 ≤ 9999999 := by have := v.isLt; omega
          have hfmt2 : formatDecimalNat (v.toNat / 10000) ++
              (Pure.fourDigitsAscii (v.toNat % 10000) ++ []) = formatDecimalNat v.toNat := by
            rw [List.append_nil]
            have hstep := Pure.formatDecimalNat_ge_1000 hv_ge1000
            simp only [show v.toNat / 10000 ≠ 0 by omega, ↓reduceIte] at hstep
            exact hstep.symm
          display_u32_loop_iter vt valPtr vdq v fmtPtr dataPtr fdq flags prec s rb0 rbIter2
            (v.toNat / 10000) 6 (Pure.fourDigitsAscii (v.toNat % 10000) ++ [])
            hsp hsp_bnd hfmt_al hfmt_bnd hflag21 hflag23 hv_ne hq_lo hq_lt
            (by decide) (by simp) hfmt2
            hx1_2 hx8_2 hx9_2 hx10_2 hx11_2 hx12_2 hx13_2 hx14_2 hx15_2 hx16_2 hx17_2 hsaved_2
            hcode_disp hlut hsym_pad hcode_pad hcode_wp hven_pad hven_wp
            (fun _ hgt2 => by omega)))

#derive_fn_specs sym "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt"
  from display_u32_atom_ok as display_u32_sym_ok

end VerifiedLibraries.RustStd

end
