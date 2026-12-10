/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure

/-!
# Pure Reverse Byte Search and 64-Bit SWAR Soundness (`VerifiedLibraries.RustStd.Proofs.Pure.Memrchr`)

- **Layer / Role**: Untrusted pure proof module (`Proofs/Pure`, importing `ProofLib.Pure` only).
- **Purpose**: Defines the pure reverse byte search model (`findLastByteUpTo`, `findLastByte`) for
  `core::slice::memchr::memrchr`, proves its exact index characterization, and establishes the
  no-miss soundness of the 64-bit / 128-bit Mycroft SWAR zero-byte test emitted by `rustc` on
  AArch64 (`0x8080808080808080 &&& ~~~(((0x0101010101010100 - v0) ||| v0) &&&
  ((0x0101010101010100 - v1) ||| v1))`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd.Pure

/-! ## 1. Pure Reverse Byte Search Specification -/

/-- Scan `bs` backwards from `bound - 1` down to `0`, returning `some idx` for the largest
    `idx < min bound bs.length` with `bs[idx] = needle`, or `none`. -/
def findLastByteUpTo (bs : List (BitVec 8)) (needle : BitVec 8) : Nat → Option Nat
  | 0 => none
  | k + 1 =>
    if hk : k < bs.length then
      if bs[k]'hk = needle then some k else findLastByteUpTo bs needle k
    else
      findLastByteUpTo bs needle k

/-- Return `some idx` for the largest index `idx < bs.length` with `bs[idx] = needle`, or `none`. -/
def findLastByte (bs : List (BitVec 8)) (needle : BitVec 8) : Option Nat :=
  findLastByteUpTo bs needle bs.length

@[simp] theorem findLastByteUpTo_zero (bs : List (BitVec 8)) (needle : BitVec 8) :
    findLastByteUpTo bs needle 0 = none :=
  rfl

theorem findLastByteUpTo_succ_eq {bs : List (BitVec 8)} {needle : BitVec 8} {k : Nat}
    (hk : k < bs.length) (heq : bs[k]'hk = needle) :
    findLastByteUpTo bs needle (k + 1) = some k := by
  simp [findLastByteUpTo, hk, heq]

theorem findLastByteUpTo_succ_ne {bs : List (BitVec 8)} {needle : BitVec 8} {k : Nat}
    (hk : k < bs.length) (hne : bs[k]'hk ≠ needle) :
    findLastByteUpTo bs needle (k + 1) = findLastByteUpTo bs needle k := by
  simp [findLastByteUpTo, hk, hne]

theorem findLastByteUpTo_step_block {bs : List (BitVec 8)} {needle : BitVec 8}
    {lo n : Nat} (hbnd : lo + n ≤ bs.length)
    (hno : ∀ j (hj : j < bs.length), lo ≤ j → j < lo + n → bs[j]'hj ≠ needle) :
    findLastByteUpTo bs needle (lo + n) = findLastByteUpTo bs needle lo := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hm_lt : lo + m < bs.length := by omega
    have hne : bs[lo + m]'hm_lt ≠ needle := hno (lo + m) hm_lt (by omega) (by omega)
    have hadd : lo + (m + 1) = (lo + m) + 1 := by omega
    rw [hadd, findLastByteUpTo_succ_ne hm_lt hne]
    exact ih (by omega) (fun j hj h1 h2 => hno j hj h1 (by omega))

theorem findLastByteUpTo_some_props {bs : List (BitVec 8)} {needle : BitVec 8}
    {bound idx : Nat} (hbnd : bound ≤ bs.length)
    (h : findLastByteUpTo bs needle bound = some idx) :
    ∃ hlt : idx < bound,
      bs[idx]'(by omega) = needle ∧
      ∀ j (hj : j < bound), idx < j → bs[j]'(by omega) ≠ needle := by
  induction bound with
  | zero => simp [findLastByteUpTo] at h
  | succ k ih =>
    have hk : k < bs.length := by omega
    simp only [findLastByteUpTo, hk, ↓reduceDIte] at h
    by_cases heq : bs[k]'hk = needle
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h
      subst h
      refine ⟨by omega, heq, ?_⟩
      intro j hj hgt
      omega
    · simp only [heq, ↓reduceIte] at h
      obtain ⟨hlt, hmatch, hnone⟩ := ih (by omega) h
      refine ⟨by omega, hmatch, ?_⟩
      intro j hj hgt
      by_cases hjk : j = k
      · subst hjk; exact heq
      · exact hnone j (by omega) hgt

theorem findLastByteUpTo_none_props {bs : List (BitVec 8)} {needle : BitVec 8}
    {bound : Nat} (hbnd : bound ≤ bs.length)
    (h : findLastByteUpTo bs needle bound = none) :
    ∀ j (hj : j < bound), bs[j]'(by omega) ≠ needle := by
  induction bound with
  | zero => intro j hj; omega
  | succ k ih =>
    have hk : k < bs.length := by omega
    simp only [findLastByteUpTo, hk, ↓reduceDIte] at h
    by_cases heq : bs[k]'hk = needle
    · simp [heq] at h
    · simp only [heq, ↓reduceIte] at h
      intro j hj
      by_cases hjk : j = k
      · subst hjk; exact heq
      · exact ih (by omega) h j (by omega)

theorem findLastByte_some_props {bs : List (BitVec 8)} {needle : BitVec 8} {idx : Nat}
    (h : findLastByte bs needle = some idx) :
    ∃ hlt : idx < bs.length,
      bs[idx]'hlt = needle ∧
      ∀ j (hj : j < bs.length), idx < j → bs[j]'hj ≠ needle :=
  findLastByteUpTo_some_props (Nat.le_refl _) h

theorem findLastByte_none_props {bs : List (BitVec 8)} {needle : BitVec 8}
    (h : findLastByte bs needle = none) :
    ∀ j (hj : j < bs.length), bs[j]'hj ≠ needle :=
  findLastByteUpTo_none_props (Nat.le_refl _) h

/-! ## 2. `repeatByte64` and `word64OfBytesLE` Byte Extraction -/

/-- Broadcast an 8-bit byte across all 8 lanes of a 64-bit word (`mul x11, x9, 0x0101010101010101`). -/
def repeatByte64 (b : BitVec 8) : BitVec 64 :=
  b.zeroExtend 64 * 0x0101010101010101#64

private theorem repeatByte64_toNat (b : BitVec 8) :
    (repeatByte64 b).toNat = b.toNat * 72340172838076673 := by
  unfold repeatByte64
  have hb := b.isLt
  rw [BitVec.toNat_mul, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
  have hmod1 : b.toNat % 18446744073709551616 = b.toNat := Nat.mod_eq_of_lt (by omega)
  change (b.toNat % 18446744073709551616 * 72340172838076673) % 18446744073709551616 =
    b.toNat * 72340172838076673
  rw [hmod1]
  have hlt : b.toNat * 72340172838076673 < 18446744073709551616 := by
    have hle : b.toNat ≤ 255 := by omega
    have hmul := Nat.mul_le_mul_right 72340172838076673 hle
    omega
  exact Nat.mod_eq_of_lt hlt

private theorem extract_lane_mul_helper (n C M R : Nat)
    (hn : n < 256) (hC : 0 < C)
    (hdecomp : 72340172838076673 = C * (256 * M + 1) + R)
    (hR : 255 * R < C) :
    ((n * 72340172838076673) / C) % 256 = n := by
  have hmul : n * 72340172838076673 = n * R + C * (256 * (n * M) + n) := by
    rw [hdecomp]
    calc n * (C * (256 * M + 1) + R)
        = n * (C * (256 * M + 1)) + n * R := Nat.left_distrib _ _ _
      _ = C * (n * (256 * M + 1)) + n * R := by
          rw [← Nat.mul_assoc, Nat.mul_comm n C, Nat.mul_assoc]
      _ = C * (256 * (n * M) + n) + n * R := by
          have h1 : n * (256 * M + 1) = 256 * (n * M) + n := by
            rw [Nat.left_distrib, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm n 256, Nat.mul_assoc]
          rw [h1]
      _ = n * R + C * (256 * (n * M) + n) := Nat.add_comm _ _
  have hnR : n * R < C := by
    have hle : n ≤ 255 := by omega
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right R hle) hR
  rw [hmul, Nat.add_mul_div_left _ _ hC, Nat.div_eq_of_lt hnR, Nat.zero_add]
  have hmod : (256 * (n * M) + n) % 256 = n % 256 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left]
  rw [hmod, Nat.mod_eq_of_lt hn]

private theorem toNat_extractLsb'_eq {w : Nat} (v : BitVec w) (s l : Nat) :
    (v.extractLsb' s l).toNat = (v.toNat / 2 ^ s) % 2 ^ l := by
  unfold BitVec.extractLsb'
  rw [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]

theorem extractLsb'_repeatByte64 (b : BitVec 8) (k : Nat) (hk : k < 8) :
    (repeatByte64 b).extractLsb' (8 * k) 8 = b := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_extractLsb'_eq, repeatByte64_toNat]
  have hb := b.isLt
  match k, hk with
  | 0, _ => exact extract_lane_mul_helper b.toNat 1 282578800148737 0 hb (by decide) rfl (by decide)
  | 1, _ => exact extract_lane_mul_helper b.toNat 256 1103823438081 1 hb (by decide) rfl (by decide)
  | 2, _ => exact extract_lane_mul_helper b.toNat 65536 4311810305 257 hb (by decide) rfl (by decide)
  | 3, _ => exact extract_lane_mul_helper b.toNat 16777216 16843009 65793 hb (by decide) rfl (by decide)
  | 4, _ => exact extract_lane_mul_helper b.toNat 4294967296 65793 16843009 hb (by decide) rfl (by decide)
  | 5, _ => exact extract_lane_mul_helper b.toNat 1099511627776 257 4311810305 hb (by decide) rfl (by decide)
  | 6, _ => exact extract_lane_mul_helper b.toNat 281474976710656 1 1103823438081 hb (by decide) rfl (by decide)
  | 7, _ => exact extract_lane_mul_helper b.toNat 72057594037927936 0 282578800148737 hb (by decide) rfl (by decide)

theorem word64OfBytesLE_extract_byte {bs : List (BitVec 8)} {off k : Nat}
    (hb : off + 8 ≤ bs.length) (hk : k < 8) :
    (Arm64.word64OfBytesLE bs off).extractLsb' (8 * k) 8 = bs[off + k]'(by omega) := by
  have hle := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := off) hb
  have hget : (Arm64.leBytes64 (Arm64.word64OfBytesLE bs off))[k]'(by simp [hk]) =
      bs[off + k]'(by omega) := by
    have h1 : (Arm64.leBytes64 (Arm64.word64OfBytesLE bs off))[k]'(by simp [hk]) =
        ((bs.drop off).take 8)[k]'(by simp; omega) := by
      simp [hle]
    simpa using h1
  have hk8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hk8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simpa [Arm64.leBytes64, Arm64.Obj.bytesLE] using hget

/-! ## 3. Mycroft 64-Bit / 128-Bit SWAR Zero-Byte Detection Soundness -/

/-- Per-word SWAR mask `(0x0101010101010100 - v) ||| v` computed by `memrchr`. -/
def swarMask (v : BitVec 64) : BitVec 64 :=
  (0x0101010101010100#64 - v) ||| v

/-- Combined 16-byte SWAR zero-byte test (`bics xzr, x13, x14`). -/
def swarPairTest (v0 v1 : BitVec 64) : BitVec 64 :=
  0x8080808080808080#64 &&& ~~~(swarMask v0 &&& swarMask v1)

private theorem add_not_self_64 (x : BitVec 64) :
    x + ~~~x = BitVec.allOnes 64 := by
  have hand : x &&& ~~~x = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ hand]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_allOnes, hi, decide_true,
    Bool.true_and]
  cases x.getLsbD i <;> rfl

private theorem neg_add_self_64 (x : BitVec 64) :
    (-x) + x = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_neg]
  have hx := x.isLt
  by_cases h0 : x.toNat = 0
  · simp [h0]
  · have h1 : (18446744073709551616 - x.toNat) % 18446744073709551616 =
        18446744073709551616 - x.toNat :=
      Nat.mod_eq_of_lt (by omega)
    change ((18446744073709551616 - x.toNat) % 18446744073709551616 + x.toNat) %
        18446744073709551616 = 0
    rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_self]

private theorem add_left_cancel_64 {a b c : BitVec 64} (h : a + b = a + c) : b = c := by
  calc b
      = 0#64 + b := (BitVec.zero_add b).symm
    _ = ((-a) + a) + b := by rw [neg_add_self_64]
    _ = (-a) + (a + b) := BitVec.add_assoc _ _ _
    _ = (-a) + (a + c) := by rw [h]
    _ = ((-a) + a) + c := (BitVec.add_assoc _ _ _).symm
    _ = 0#64 + c := by rw [neg_add_self_64]
    _ = c := BitVec.zero_add c

theorem not_swarMask_eq (v : BitVec 64) :
    ~~~(swarMask v) = (v - 0x0101010101010101#64) &&& ~~~v := by
  unfold swarMask
  have hnot_or : ∀ a b : BitVec 64, ~~~(a ||| b) = ~~~a &&& ~~~b := by
    intro a b
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_not, BitVec.getLsbD_or, BitVec.getLsbD_and, hi, decide_true,
      Bool.true_and]
    cases a.getLsbD i <;> cases b.getLsbD i <;> rfl
  rw [hnot_or]
  have hsub : ~~~(0x0101010101010100#64 - v) = v - 0x0101010101010101#64 := by
    apply add_left_cancel_64 (a := 0x0101010101010100#64 - v)
    rw [add_not_self_64]
    have hsum : (0x0101010101010100#64 - v) + (v - 0x0101010101010101#64) =
        0x0101010101010100#64 + (-0x0101010101010101#64) := by
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
          ← BitVec.add_assoc (-v) v _, neg_add_self_64, BitVec.zero_add]
    rw [hsum]
    rfl
  rw [hsub]

private def loOnes : Nat → Nat
  | 0 => 0
  | m + 1 => loOnes m + 2 ^ (8 * m)

private theorem mod_mul_256 (N P : Nat) (hP : 0 < P) :
    N % (256 * P) = N % P + ((N / P) % 256) * P := by
  have h1 : N = P * (N / P) + N % P := (Nat.div_add_mod N P).symm
  have h2 : N / P = 256 * ((N / P) / 256) + (N / P) % 256 := (Nat.div_add_mod (N / P) 256).symm
  have hlt_rem : N % P < P := Nat.mod_lt N hP
  have hlt_q : (N / P) % 256 < 256 := Nat.mod_lt _ (by decide)
  have hbound : N % P + ((N / P) % 256) * P < 256 * P := by
    have hle : (N / P) % 256 ≤ 255 := by omega
    have hmul := Nat.mul_le_mul_right P hle
    omega
  have hexpand : N = N % P + ((N / P) % 256) * P + (256 * P) * ((N / P) / 256) := by
    conv => lhs; rw [h1, h2]
    rw [Nat.left_distrib, ← Nat.mul_assoc, Nat.mul_comm P 256, Nat.mul_assoc]
    have hcomm : ((N / P) % 256) * P = P * ((N / P) % 256) := Nat.mul_comm _ _
    omega
  conv => lhs; rw [hexpand]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbound]

private theorem swar_scan_lanes (v : BitVec 64) :
    ∀ m : Nat, m ≤ 8 →
      ((∀ j, j < m → v.extractLsb' (8 * j) 8 ≠ 0#8) ∧ loOnes m ≤ v.toNat % 2 ^ (8 * m)) ∨
      (∃ k₀, k₀ < m ∧ v.extractLsb' (8 * k₀) 8 = 0#8 ∧ loOnes k₀ ≤ v.toNat % 2 ^ (8 * k₀))
  | 0, _ => Or.inl ⟨fun _ hj => by omega, by simp [loOnes]⟩
  | m + 1, hm => by
    rcases swar_scan_lanes v m (by omega) with ⟨hall, hle⟩ | ⟨k₀, hk₀, hz, hle⟩
    · by_cases hb : v.extractLsb' (8 * m) 8 = 0#8
      · exact Or.inr ⟨m, by omega, hb, hle⟩
      · left
        refine ⟨?_, ?_⟩
        · intro j hj
          by_cases hjm : j = m
          · subst hjm; exact hb
          · exact hall j (by omega)
        · have hnz : 1 ≤ (v.extractLsb' (8 * m) 8).toNat := by
            by_cases h0 : (v.extractLsb' (8 * m) 8).toNat = 0
            · exact absurd (BitVec.eq_of_toNat_eq h0) hb
            · omega
          rw [toNat_extractLsb'_eq] at hnz
          have hpow : 2 ^ (8 * (m + 1)) = 256 * 2 ^ (8 * m) := by
            have heq : 8 * (m + 1) = 8 * m + 8 := by omega
            rw [heq, Nat.pow_add, Nat.mul_comm]
          have hP : 0 < 2 ^ (8 * m) := Nat.two_pow_pos _
          rw [hpow, mod_mul_256 v.toNat (2 ^ (8 * m)) hP]
          unfold loOnes
          have hmul : 1 * 2 ^ (8 * m) ≤ ((v.toNat / 2 ^ (8 * m)) % 256) * 2 ^ (8 * m) :=
            Nat.mul_le_mul_right _ hnz
          omega
    · exact Or.inr ⟨k₀, by omega, hz, hle⟩

private theorem getLsbD_via_lane_msb (w : BitVec 64) (k₀ : Nat) (hk₀ : k₀ < 8) :
    w.getLsbD (8 * k₀ + 7) =
      decide (((w.toNat % (256 * 2 ^ (8 * k₀))) / (128 * 2 ^ (8 * k₀))) = 1) := by
  have hlt64 : 8 * k₀ + 7 < 64 := by omega
  rw [BitVec.getLsbD_eq_getElem hlt64]
  change w.toNat.testBit (8 * k₀ + 7) = _
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ (8 * k₀ + 7) = 128 * 2 ^ (8 * k₀) := by
    rw [Nat.pow_add, Nat.mul_comm]
  rw [hpow]
  let H := 128 * 2 ^ (8 * k₀)
  have h256 : 256 * 2 ^ (8 * k₀) = 2 * H := by
    dsimp [H]
    omega
  rw [h256]
  change decide ((w.toNat / H) % 2 = 1) = decide ((w.toNat % (2 * H)) / H = 1)
  have hH : 0 < H := by
    have : 0 < 2 ^ (8 * k₀) := Nat.two_pow_pos _
    omega
  have h1 : w.toNat = (2 * H) * (w.toNat / (2 * H)) + w.toNat % (2 * H) :=
    (Nat.div_add_mod w.toNat (2 * H)).symm
  have hrem_lt : w.toNat % (2 * H) < 2 * H := Nat.mod_lt _ (by omega)
  have hdiv : w.toNat / H = (w.toNat % (2 * H)) / H + 2 * (w.toNat / (2 * H)) := by
    conv => lhs; rw [h1]
    have hmul : (2 * H) * (w.toNat / (2 * H)) + w.toNat % (2 * H) =
        w.toNat % (2 * H) + H * (2 * (w.toNat / (2 * H))) := by
      have ha : (2 * H) * (w.toNat / (2 * H)) = H * (2 * (w.toNat / (2 * H))) := by
        rw [Nat.mul_comm 2 H, Nat.mul_assoc]
      omega
    rw [hmul, Nat.add_mul_div_left _ _ hH]
  have hq_bound : (w.toNat % (2 * H)) / H < 2 := by
    by_cases hge : H ≤ w.toNat % (2 * H)
    · have hsub : w.toNat % (2 * H) = (w.toNat % (2 * H) - H) + H * 1 := by omega
      rw [hsub, Nat.add_mul_div_left _ _ hH, Nat.div_eq_of_lt (by omega)]
      omega
    · rw [Nat.div_eq_of_lt (by omega)]
      decide
  rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq_bound]

private theorem lane_constants (k₀ : Nat) (hk₀ : k₀ < 8) :
    ∃ Q QL : Nat,
      18446744073709551616 = (256 * 2 ^ (8 * k₀)) * Q ∧
      72340172838076673 = (256 * 2 ^ (8 * k₀)) * QL + (loOnes k₀ + 2 ^ (8 * k₀)) ∧
      QL + 1 ≤ Q ∧
      loOnes k₀ < 2 ^ (8 * k₀) ∧
      (0x8080808080808080#64).getLsbD (8 * k₀ + 7) = true := by
  match k₀, hk₀ with
  | 0, _ => exact ⟨72057594037927936, 282578800148737, rfl, rfl, by decide, by decide, rfl⟩
  | 1, _ => exact ⟨281474976710656, 1103823438081, rfl, rfl, by decide, by decide, rfl⟩
  | 2, _ => exact ⟨1099511627776, 4311810305, rfl, rfl, by decide, by decide, rfl⟩
  | 3, _ => exact ⟨4294967296, 16843009, rfl, rfl, by decide, by decide, rfl⟩
  | 4, _ => exact ⟨16777216, 65793, rfl, rfl, by decide, by decide, rfl⟩
  | 5, _ => exact ⟨65536, 257, rfl, rfl, by decide, by decide, rfl⟩
  | 6, _ => exact ⟨256, 1, rfl, rfl, by decide, by decide, rfl⟩
  | 7, _ => exact ⟨1, 0, rfl, rfl, by decide, by decide, rfl⟩

theorem swar_no_zero_byte {v : BitVec 64}
    (h : 0x8080808080808080#64 &&& ~~~(swarMask v) = 0#64)
    (k : Nat) (hk : k < 8) :
    v.extractLsb' (8 * k) 8 ≠ 0#8 := by
  rcases swar_scan_lanes v 8 (by decide) with ⟨hall, _⟩ | ⟨k₀, hk₀, hz, hle⟩
  · exact hall k hk
  · exfalso
    rw [not_swarMask_eq] at h
    obtain ⟨Q, QL, hM, hL, hQL, hlo_lt, hhi⟩ := lane_constants k₀ hk₀
    have hP : 0 < 2 ^ (8 * k₀) := Nat.two_pow_pos _
    have hz_nat : (v.toNat / 2 ^ (8 * k₀)) % 256 = 0 := by
      have h0 : (v.extractLsb' (8 * k₀) 8).toNat = 0 := by rw [hz]; rfl
      rwa [toNat_extractLsb'_eq] at h0
    have hv_msb := getLsbD_via_lane_msb v k₀ hk₀
    have hsub_msb := getLsbD_via_lane_msb (v - 0x0101010101010101#64) k₀ hk₀
    generalize hP_eq : 2 ^ (8 * k₀) = P at *
    have hv_mod256 : v.toNat % (256 * P) = v.toNat % P := by
      rw [mod_mul_256 v.toNat P hP, hz_nat, Nat.zero_mul, Nat.add_zero]
    have hv_ltP : v.toNat % P < P := Nat.mod_lt _ hP
    have hv_bit : v.getLsbD (8 * k₀ + 7) = false := by
      rw [hv_msb, hv_mod256, Nat.div_eq_of_lt (by omega)]
      rfl
    have hsub_bit : (v - 0x0101010101010101#64).getLsbD (8 * k₀ + 7) = true := by
      rw [hsub_msb, BitVec.toNat_sub]
      change decide ((((18446744073709551616 - 72340172838076673 + v.toNat) %
        18446744073709551616) % (256 * P)) / (128 * P) = 1) = true
      have hmod_mod : ∀ X : Nat, (X % 18446744073709551616) % (256 * P) = X % (256 * P) := by
        intro X
        rw [hM, Nat.mod_mul_right_mod]
      rw [hmod_mod]
      have hdiff : 18446744073709551616 - 72340172838076673 =
          (256 * P) * (Q - QL - 1) + (255 * P - loOnes k₀) := by
        rw [hM, hL]
        have h1 : (256 * P) * Q = (256 * P) * (Q - QL - 1) + (256 * P) * QL + 256 * P := by
          have hq : Q = (Q - QL - 1) + QL + 1 := by omega
          conv => lhs; rw [hq]
          rw [Nat.left_distrib, Nat.left_distrib, Nat.mul_one]
        omega
      have hv_split : v.toNat = (256 * P) * (v.toNat / (256 * P)) + v.toNat % P := by
        have hd := (Nat.div_add_mod v.toNat (256 * P)).symm
        rwa [hv_mod256] at hd
      have htot : 18446744073709551616 - 72340172838076673 + v.toNat =
          (255 * P + (v.toNat % P - loOnes k₀)) +
            (256 * P) * ((Q - QL - 1) + v.toNat / (256 * P)) := by
        conv => lhs; rw [hdiff, hv_split]
        rw [Nat.left_distrib]
        omega
      have htot_mod : (18446744073709551616 - 72340172838076673 + v.toNat) % (256 * P) =
          255 * P + (v.toNat % P - loOnes k₀) := by
        rw [htot, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [htot_mod]
      have hdiv1 : (255 * P + (v.toNat % P - loOnes k₀)) / (128 * P) = 1 := by
        have hsplit : 255 * P + (v.toNat % P - loOnes k₀) =
            (127 * P + (v.toNat % P - loOnes k₀)) + (128 * P) * 1 := by omega
        rw [hsplit, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]
      rw [hdiv1]
      rfl
    have hbit := congrArg (fun x => x.getLsbD (8 * k₀ + 7)) h
    have hlt64 : decide (8 * k₀ + 7 < 64) = true := decide_eq_true (by omega)
    rw [BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
        hlt64, hhi, hsub_bit, hv_bit] at hbit
    cases hbit

theorem swarPairTest_eq_zero_split {v0 v1 : BitVec 64} (h : swarPairTest v0 v1 = 0#64) :
    0x8080808080808080#64 &&& ~~~(swarMask v0) = 0#64 ∧
    0x8080808080808080#64 &&& ~~~(swarMask v1) = 0#64 := by
  unfold swarPairTest at h
  have hlt : ∀ i, i < 64 → decide (i < 64) = true := fun _ hi => decide_eq_true hi
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hbit := congrArg (fun x => x.getLsbD i) h
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_and, BitVec.getLsbD_zero, hlt i hi] at hbit
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hlt i hi]
    cases hc : (0x8080808080808080#64).getLsbD i <;>
      cases hm0 : (swarMask v0).getLsbD i <;>
      cases hm1 : (swarMask v1).getLsbD i <;>
      simp only [hc, hm0, hm1, Bool.and_true, Bool.and_false,
        Bool.not_true, Bool.not_false] at hbit ⊢ <;>
      first | rfl | exact hbit
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hbit := congrArg (fun x => x.getLsbD i) h
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_and, BitVec.getLsbD_zero, hlt i hi] at hbit
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hlt i hi]
    cases hc : (0x8080808080808080#64).getLsbD i <;>
      cases hm0 : (swarMask v0).getLsbD i <;>
      cases hm1 : (swarMask v1).getLsbD i <;>
      simp only [hc, hm0, hm1, Bool.and_true, Bool.and_false,
        Bool.not_true, Bool.not_false] at hbit ⊢ <;>
      first | rfl | exact hbit

private theorem extractLsb'_xor_64 (a b : BitVec 64) (s l : Nat) :
    (a ^^^ b).extractLsb' s l = a.extractLsb' s l ^^^ b.extractLsb' s l := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_xor, hi]

private theorem xor_ne_zero_iff_ne_8 {a b : BitVec 8} :
    a ^^^ b ≠ 0#8 ↔ a ≠ b := by
  constructor
  · intro h heq
    subst heq
    exact h BitVec.xor_self
  · intro hne hxor
    apply hne
    calc a
        = a ^^^ 0#8 := BitVec.xor_zero.symm
      _ = a ^^^ (b ^^^ b) := by rw [BitVec.xor_self]
      _ = (a ^^^ b) ^^^ b := (BitVec.xor_assoc a b b).symm
      _ = 0#8 ^^^ b := by rw [hxor]
      _ = b := BitVec.zero_xor

/-- Main 16-byte SWAR step soundness: when `swarPairTest` evaluates to `0#64` (`bics` sets `Z=1`),
    none of the 16 bytes in `bs[cur - 16 .. cur)` equals `needle`, so `findLastByteUpTo` is
    preserved across `cur ↦ cur - 16`. -/
theorem swar16_no_match {bs : List (BitVec 8)} {needle : BitVec 8} {cur : Nat}
    (h16 : 16 ≤ cur) (hcur : cur ≤ bs.length)
    (htest : swarPairTest
      (Arm64.word64OfBytesLE bs (cur - 16) ^^^ repeatByte64 needle)
      (Arm64.word64OfBytesLE bs (cur - 8) ^^^ repeatByte64 needle) = 0#64) :
    findLastByteUpTo bs needle cur = findLastByteUpTo bs needle (cur - 16) := by
  obtain ⟨h0, h1⟩ := swarPairTest_eq_zero_split htest
  have hcur_eq : cur = (cur - 16) + 16 := by omega
  rw [hcur_eq]
  apply findLastByteUpTo_step_block (by omega)
  intro j hj hlo hhi
  by_cases hmid : j < (cur - 16) + 8
  · let k := j - (cur - 16)
    have hk : k < 8 := by omega
    have hj_eq : j = (cur - 16) + k := by omega
    have hnz := swar_no_zero_byte h0 k hk
    rw [extractLsb'_xor_64, word64OfBytesLE_extract_byte (by omega) hk,
        extractLsb'_repeatByte64 needle k hk, xor_ne_zero_iff_ne_8] at hnz
    simpa [hj_eq] using hnz
  · let k := j - (cur - 8)
    have hk : k < 8 := by omega
    have hj_eq : j = (cur - 8) + k := by omega
    have hnz := swar_no_zero_byte h1 k hk
    rw [extractLsb'_xor_64, word64OfBytesLE_extract_byte (by omega) hk,
        extractLsb'_repeatByte64 needle k hk, xor_ne_zero_iff_ne_8] at hnz
    simpa [hj_eq] using hnz

end VerifiedLibraries.RustStd.Pure

end
