/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure
public import VerifiedLibraries.RustStd.Proofs.Pure.Memrchr

/-!
# Pure Forward Byte Search & 16-Byte SWAR Soundness (`VerifiedLibraries.RustStd.Proofs.Pure.MemchrPure`)

- **Layer / Role**: Untrusted pure proof module (`Proofs/Pure`, importing only `ProofLib.Pure` and
  sibling `Pure.Memrchr`).
- **Purpose**: Defines the pure forward byte search model (`findFirstByteFrom`, `findFirstByte`)
  for `core::slice::memchr::memchr_aligned`, characterizes its `some` / `none` results, and proves
  the 16-byte forward Mycroft SWAR step lemma `swar16_forward_no_match` along with 8-byte pointer
  alignment arithmetic.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Pure

/-! ## 1. Pure Forward Byte Search Specification -/

/-- Fuel-indexed forward scan of `bs` starting at index `start`, returning the smallest
    `idx ∈ [start, min (start + rem) bs.length)` with `bs[idx] = needle`, or `none`. -/
@[expose] def findFirstByteAux (bs : List (BitVec 8)) (needle : BitVec 8) : Nat → Nat → Option Nat
  | _, 0 => none
  | start, rem + 1 =>
    if hk : start < bs.length then
      if bs[start]'hk = needle then some start
      else findFirstByteAux bs needle (start + 1) rem
    else
      none

/-- Scan `bs` forward from `start` to `bs.length`, returning `some idx` for the smallest
    `idx ≥ start` with `bs[idx] = needle`, or `none`. -/
@[expose] def findFirstByteFrom (bs : List (BitVec 8)) (needle : BitVec 8) (start : Nat) :
    Option Nat :=
  findFirstByteAux bs needle start (bs.length - start)

/-- Return `some idx` for the smallest index `idx < bs.length` with `bs[idx] = needle`, or `none`. -/
@[expose] def findFirstByte (bs : List (BitVec 8)) (needle : BitVec 8) : Option Nat :=
  findFirstByteFrom bs needle 0

@[simp] theorem findFirstByteFrom_ge {bs : List (BitVec 8)} {needle : BitVec 8} {start : Nat}
    (h : bs.length ≤ start) :
    findFirstByteFrom bs needle start = none := by
  unfold findFirstByteFrom
  have hsub : bs.length - start = 0 := by omega
  rw [hsub]
  rfl

theorem findFirstByteFrom_step_eq {bs : List (BitVec 8)} {needle : BitVec 8} {start : Nat}
    (hk : start < bs.length) (heq : bs[start]'hk = needle) :
    findFirstByteFrom bs needle start = some start := by
  unfold findFirstByteFrom
  have hsub : bs.length - start = (bs.length - (start + 1)) + 1 := by omega
  rw [hsub]
  simp only [findFirstByteAux, hk, dite_true, heq, ite_true]

theorem findFirstByteFrom_step_ne {bs : List (BitVec 8)} {needle : BitVec 8} {start : Nat}
    (hk : start < bs.length) (hne : bs[start]'hk ≠ needle) :
    findFirstByteFrom bs needle start = findFirstByteFrom bs needle (start + 1) := by
  unfold findFirstByteFrom
  have hsub : bs.length - start = (bs.length - (start + 1)) + 1 := by omega
  rw [hsub]
  simp only [findFirstByteAux, hk, dite_true, hne, ite_false]

theorem findFirstByteFrom_step_block {bs : List (BitVec 8)} {needle : BitVec 8}
    {start n : Nat} (hbnd : start + n ≤ bs.length)
    (hno : ∀ j (hj : j < bs.length), start ≤ j → j < start + n → bs[j]'hj ≠ needle) :
    findFirstByteFrom bs needle start = findFirstByteFrom bs needle (start + n) := by
  induction n generalizing start with
  | zero => simp
  | succ k ih =>
    have hlt : start < bs.length := by omega
    have hne : bs[start]'hlt ≠ needle := hno start hlt (by omega) (by omega)
    rw [findFirstByteFrom_step_ne hlt hne]
    have h1 := ih (start := start + 1) (by omega) (fun j hj hlo hhi =>
      hno j hj (by omega) (by omega))
    rw [show start + 1 + k = start + (k + 1) by omega] at h1
    exact h1

private theorem findFirstByteAux_some_props {bs : List (BitVec 8)} {needle : BitVec 8} :
    ∀ (rem start idx : Nat) (hbnd : start + rem ≤ bs.length),
      findFirstByteAux bs needle start rem = some idx →
      ∃ hlt : idx < start + rem,
        start ≤ idx ∧
        bs[idx]'(by omega) = needle ∧
        ∀ j (hj : j < bs.length), start ≤ j → j < idx → bs[j]'hj ≠ needle
  | 0, _, _, _, h => by simp [findFirstByteAux] at h
  | rem + 1, start, idx, hbnd, h => by
    have hk : start < bs.length := by omega
    simp only [findFirstByteAux, hk, dite_true] at h
    by_cases heq : bs[start]'hk = needle
    · simp only [heq, ite_true, Option.some.injEq] at h
      subst h
      exact ⟨by omega, Nat.le_refl _, heq, fun _ _ hlo hhi => by omega⟩
    · simp only [heq, ite_false] at h
      obtain ⟨hlt, hge, hget, hprev⟩ :=
        findFirstByteAux_some_props rem (start + 1) idx (by omega) h
      refine ⟨by omega, by omega, hget, fun j hj hlo hhi => ?_⟩
      by_cases hjs : j = start
      · subst hjs; exact heq
      · exact hprev j hj (by omega) hhi

private theorem findFirstByteAux_none_props {bs : List (BitVec 8)} {needle : BitVec 8} :
    ∀ (rem start : Nat),
      start + rem ≤ bs.length →
      findFirstByteAux bs needle start rem = none →
      ∀ j (hj : j < bs.length), start ≤ j → j < start + rem → bs[j]'hj ≠ needle
  | 0, _, _, _, _, _, hlo, hhi => by omega
  | rem + 1, start, hbnd, h, j, hj, hlo, hhi => by
    have hk : start < bs.length := by omega
    simp only [findFirstByteAux, hk, dite_true] at h
    by_cases heq : bs[start]'hk = needle
    · simp only [heq, ite_true] at h; cases h
    · simp only [heq, ite_false] at h
      by_cases hjs : j = start
      · subst hjs; exact heq
      · exact findFirstByteAux_none_props rem (start + 1) (by omega) h j hj (by omega) (by omega)

theorem findFirstByteFrom_some_props {bs : List (BitVec 8)} {needle : BitVec 8}
    {start idx : Nat} (hstart : start ≤ bs.length)
    (h : findFirstByteFrom bs needle start = some idx) :
    ∃ hlt : idx < bs.length,
      start ≤ idx ∧
      bs[idx]'hlt = needle ∧
      ∀ j (hj : j < bs.length), start ≤ j → j < idx → bs[j]'hj ≠ needle := by
  obtain ⟨hlt, hge, hget, hprev⟩ :=
    findFirstByteAux_some_props (bs.length - start) start idx (by omega) h
  exact ⟨by omega, hge, hget, hprev⟩

theorem findFirstByteFrom_none_props {bs : List (BitVec 8)} {needle : BitVec 8}
    {start : Nat} (hstart : start ≤ bs.length)
    (h : findFirstByteFrom bs needle start = none) :
    ∀ j (hj : j < bs.length), start ≤ j → bs[j]'hj ≠ needle := by
  intro j hj hlo
  exact findFirstByteAux_none_props (bs.length - start) start (by omega) h j hj hlo (by omega)

theorem findFirstByte_some_props {bs : List (BitVec 8)} {needle : BitVec 8} {idx : Nat}
    (h : findFirstByte bs needle = some idx) :
    ∃ hlt : idx < bs.length,
      bs[idx]'hlt = needle ∧
      ∀ j (hj : j < bs.length), j < idx → bs[j]'hj ≠ needle := by
  obtain ⟨hlt, _, hget, hprev⟩ := findFirstByteFrom_some_props (Nat.zero_le _) h
  exact ⟨hlt, hget, fun j hj hltj => hprev j hj (Nat.zero_le _) hltj⟩

theorem findFirstByte_none_props {bs : List (BitVec 8)} {needle : BitVec 8}
    (h : findFirstByte bs needle = none) :
    ∀ j (hj : j < bs.length), bs[j]'hj ≠ needle :=
  fun j hj => findFirstByteFrom_none_props (Nat.zero_le _) h j hj (Nat.zero_le _)

/-! ## 2. Forward 16-Byte Mycroft SWAR Soundness -/

private theorem extractLsb'_xor_64 (a b : BitVec 64) (s l : Nat) :
    (a ^^^ b).extractLsb' s l = a.extractLsb' s l ^^^ b.extractLsb' s l := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]

private theorem xor_ne_zero_iff_ne_8 {a b : BitVec 8} :
    a ^^^ b ≠ 0#8 ↔ a ≠ b := by
  constructor
  · intro hne heq
    subst heq
    apply hne
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp
  · intro hne hzero
    apply hne
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hbit := congrArg (fun v : BitVec 8 => v.getLsbD i) hzero
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hbit
    cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all

/-- Main forward 16-byte SWAR step soundness: when `swarPairTest` evaluates to `0#64`
    (`bics` sets `Z = 1`), none of the 16 bytes in `bs[cur .. cur + 16)` equals `needle`,
    so `findFirstByteFrom` advances across `cur ↦ cur + 16`. -/
theorem swar16_forward_no_match {bs : List (BitVec 8)} {needle : BitVec 8} {cur : Nat}
    (h16 : cur + 16 ≤ bs.length)
    (htest : swarPairTest
      (Arm64.word64OfBytesLE bs cur ^^^ repeatByte64 needle)
      (Arm64.word64OfBytesLE bs (cur + 8) ^^^ repeatByte64 needle) = 0#64) :
    findFirstByteFrom bs needle cur = findFirstByteFrom bs needle (cur + 16) := by
  obtain ⟨h0, h1⟩ := swarPairTest_eq_zero_split htest
  apply findFirstByteFrom_step_block h16
  intro j hj hlo hhi
  by_cases hhalf : j < cur + 8
  · have hk : j - cur < 8 := by omega
    have hne := swar_no_zero_byte h0 (j - cur) hk
    rw [extractLsb'_xor_64, word64OfBytesLE_extract_byte (by omega) hk,
        extractLsb'_repeatByte64 needle (j - cur) hk] at hne
    have hidx : cur + (j - cur) = j := by omega
    simpa [hidx] using xor_ne_zero_iff_ne_8.mp hne
  · have hk : j - (cur + 8) < 8 := by omega
    have hne := swar_no_zero_byte h1 (j - (cur + 8)) hk
    rw [extractLsb'_xor_64, word64OfBytesLE_extract_byte (by omega) hk,
        extractLsb'_repeatByte64 needle (j - (cur + 8)) hk] at hne
    have hidx : cur + 8 + (j - (cur + 8)) = j := by omega
    simpa [hidx] using xor_ne_zero_iff_ne_8.mp hne

/-! ## 3. 8-Byte Alignment Offset Arithmetic -/

private theorem bv64_and_align8_toNat (x : BitVec 64) :
    (x &&& 0xfffffffffffffff8#64).toNat = (x.toNat / 8) * 8 := by
  have hmask : (0xfffffffffffffff8#64 : BitVec 64) = ~~~7#64 := by decide
  rw [hmask]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [BitVec.testBit_toNat, BitVec.getLsbD_and, BitVec.getLsbD_not]
  by_cases hi64 : i < 64
  · by_cases hi3 : i < 3
    · have h7 : (7#64 : BitVec 64).getLsbD i = true := by
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> decide
      have hdiv : ((x.toNat / 8) * 8).testBit i = false := by
        have hmul : (x.toNat / 8) * 8 = (x.toNat / 8) * 2 ^ 3 := rfl
        rw [hmul, Nat.testBit_mul_two_pow]
        simp [show ¬(3 ≤ i) by omega]
      rw [hdiv, h7]
      simp [hi64]
    · have h7 : (7#64 : BitVec 64).getLsbD i = false := by
        rw [BitVec.getLsbD_ofNat]
        simp only [hi64, decide_true, Bool.true_and]
        exact Nat.testBit_lt_two_pow (by
          have : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          omega)
      have hdiv : ((x.toNat / 8) * 8).testBit i = x.toNat.testBit i := by
        have hmul : (x.toNat / 8) * 8 = (x.toNat / 2 ^ 3) * 2 ^ 3 := rfl
        rw [hmul, Nat.testBit_mul_two_pow]
        have hge3 : 3 ≤ i := by omega
        simp only [hge3, decide_true, Bool.true_and, Nat.testBit_div_two_pow]
        congr 1; omega
      rw [hdiv, ← BitVec.testBit_toNat, h7]
      simp [hi64]
  · have hlt : (x.toNat / 8) * 8 < 2 ^ 64 := by have := x.isLt; omega
    have hpow : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    simp only [hi64, decide_false, Bool.false_and, Bool.and_false]
    exact (Nat.testBit_lt_two_pow (by omega)).symm

/-- Exact byte offset `((ptr + 7) & ~7) - ptr` needed to reach the next 8-byte boundary. -/
theorem alignUp8_sub_toNat {ptr : BitVec 64} (hno_wrap : ptr.toNat + 7 < 2 ^ 64) :
    (((ptr + 7#64) &&& 0xfffffffffffffff8#64) - ptr).toNat = (8 - ptr.toNat % 8) % 8 := by
  have hadd : (ptr + 7#64).toNat = ptr.toNat + 7 := by
    rw [BitVec.toNat_add]
    have h7 : (7#64 : BitVec 64).toNat = 7 := rfl
    rw [h7, Nat.mod_eq_of_lt hno_wrap]
  have hand : ((ptr + 7#64) &&& 0xfffffffffffffff8#64).toNat = ((ptr.toNat + 7) / 8) * 8 := by
    rw [bv64_and_align8_toNat, hadd]
  have hle : ptr ≤ (ptr + 7#64) &&& 0xfffffffffffffff8#64 := by
    rw [BitVec.le_def, hand]; omega
  rw [BitVec.toNat_sub_of_le hle, hand]
  omega

/-- Adding `((ptr + 7) & ~7) - ptr` aligns `ptr` to an 8-byte boundary. -/
theorem ptr_add_alignUp8_mod8 (ptr : BitVec 64) :
    (ptr + (((ptr + 7#64) &&& 0xfffffffffffffff8#64) - ptr)).toNat % 8 = 0 := by
  have hcancel : ptr + (((ptr + 7#64) &&& 0xfffffffffffffff8#64) - ptr) =
      (ptr + 7#64) &&& 0xfffffffffffffff8#64 := by
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  rw [hcancel, bv64_and_align8_toNat]
  omega

end VerifiedLibraries.RustStd.Pure

end
