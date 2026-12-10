/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module


/-!
# Pure Single-Word Carry, Widening Multiply, & Magic/Barrett Division (`ProofLib.Pure.Limbs.Word`)

- **Layer / Role**: Untrusted pure proof library (`ProofLib.Pure`, `Init` only, enforced by
  `pure-import-boundary`).
- **Purpose**: 64-bit carry/borrow (`adc64`, `sbb64`), widening 64×64→128 multiplication and
  multiply-accumulate (`umulh64`, `mulWide64`, `mac64`, `macCarry64`), and Granlund–Montgomery
  magic-multiplier unsigned division and Barrett reduction.
-/

public section

namespace AtomSep.Pure

/-! ## 1. Single-Word Carry and Borrow (`adc64`, `sbb64`) -/

/-- 64-bit addition with carry-in, returning `(sum, carryOut)`. -/
@[expose] def adc64 (a b : BitVec 64) (cin : Bool) : BitVec 64 × Bool :=
  (a + b + (if cin then 1#64 else 0#64), decide (2 ^ 64 ≤ a.toNat + b.toNat + cin.toNat))

/-- 64-bit subtraction with borrow-in, returning `(diff, borrowOut)`. -/
@[expose] def sbb64 (a b : BitVec 64) (bin : Bool) : BitVec 64 × Bool :=
  (a - b - (if bin then 1#64 else 0#64), decide (a.toNat < b.toNat + bin.toNat))

/-- Exact natural-number value identity for `adc64`. -/
theorem adc64_val (a b : BitVec 64) (cin : Bool) :
    (adc64 a b cin).1.toNat + (adc64 a b cin).2.toNat * 2 ^ 64 =
      a.toNat + b.toNat + cin.toNat := by
  have ha := a.isLt; have hb := b.isLt
  unfold adc64
  cases cin <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Bool.toNat_true,
      BitVec.toNat_add, BitVec.toNat_ofNat]
  · by_cases h : 2 ^ 64 ≤ a.toNat + b.toNat + 0
    · simp only [h, decide_true, Bool.toNat_true]; omega
    · simp only [h, decide_false, Bool.toNat_false]; omega
  · by_cases h : 2 ^ 64 ≤ a.toNat + b.toNat + 1
    · simp only [h, decide_true, Bool.toNat_true]; omega
    · simp only [h, decide_false, Bool.toNat_false]; omega

/-- Exact natural-number value identity for `sbb64`. -/
theorem sbb64_val (a b : BitVec 64) (bin : Bool) :
    (sbb64 a b bin).1.toNat + b.toNat + bin.toNat =
      a.toNat + (sbb64 a b bin).2.toNat * 2 ^ 64 := by
  have ha := a.isLt; have hb := b.isLt
  unfold sbb64
  cases bin <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Bool.toNat_true,
      BitVec.toNat_sub, BitVec.toNat_ofNat]
  · by_cases h : a.toNat < b.toNat + 0
    · simp only [h, decide_true, Bool.toNat_true]; omega
    · simp only [h, decide_false, Bool.toNat_false]; omega
  · by_cases h : a.toNat < b.toNat + 1
    · simp only [h, decide_true, Bool.toNat_true]; omega
    · simp only [h, decide_false, Bool.toNat_false]; omega

/-- Signed integer value identity for `sbb64`. -/
theorem sbb64_val_int (a b : BitVec 64) (bin : Bool) :
    ((sbb64 a b bin).1.toNat : Int) - (sbb64 a b bin).2.toNat * 2 ^ 64 =
      a.toNat - b.toNat - bin.toNat := by
  have h := sbb64_val a b bin; omega

/-- AArch64 inverted-carry equivalence: `ADCS a (~~~b) (!bin)` equals `sbb64 a b bin` with
inverted carry-out (`cout = !bout`). -/
theorem adc64_not_eq_sbb64 (a b : BitVec 64) (bin : Bool) :
    adc64 a (~~~b) (!bin) = ((sbb64 a b bin).1, !(sbb64 a b bin).2) := by
  have ha := a.isLt; have hb := b.isLt
  have hnot : (~~~b).toNat = 2 ^ 64 - 1 - b.toNat := BitVec.toNat_not
  apply Prod.ext
  · apply BitVec.eq_of_toNat_eq
    unfold adc64 sbb64
    cases bin <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, hnot] <;>
      omega
  · unfold adc64 sbb64
    cases bin <;>
      simp only [Bool.not_false, Bool.not_true, Bool.toNat_false, Bool.toNat_true, hnot]
    · by_cases h : a.toNat < b.toNat + 0
      · simp only [h, decide_true, Bool.not_true, decide_eq_false_iff_not]; omega
      · simp only [h, decide_false, Bool.not_false, decide_eq_true_eq]; omega
    · by_cases h : a.toNat < b.toNat + 1
      · simp only [h, decide_true, Bool.not_true, decide_eq_false_iff_not]; omega
      · simp only [h, decide_false, Bool.not_false, decide_eq_true_eq]; omega

/-! ## 2. Widening 64×64→128 Multiply and MAC (`umulh64`, `mulWide64`, `mac64`, `macCarry64`) -/

/-- Upper 64 bits of the unsigned 64×64→128 product `a * b` (AArch64 `UMULH`). -/
@[expose] def umulh64 (a b : BitVec 64) : BitVec 64 :=
  ((a.zeroExtend 128 * b.zeroExtend 128) >>> 64).truncate 64

/-- Full unsigned 64×64→128 product `(lo, hi) = (a * b, umulh64 a b)`. -/
@[expose] def mulWide64 (a b : BitVec 64) : BitVec 64 × BitVec 64 :=
  (a * b, umulh64 a b)

/-- Unsigned multiply-accumulate `acc + a * b` as `(lo, hi)` (never overflows 128 bits). -/
@[expose] def mac64 (acc a b : BitVec 64) : BitVec 64 × BitVec 64 :=
  let (lo, c) := adc64 acc (a * b) false
  (lo, umulh64 a b + (if c then 1#64 else 0#64))

/-- Unsigned multiply-accumulate with carry `acc + a * b + carry` as `(lo, hi)` (never overflows
128 bits since `(2^64 - 1)^2 + 2 * (2^64 - 1) = 2^128 - 1`). -/
@[expose] def macCarry64 (acc a b carry : BitVec 64) : BitVec 64 × BitVec 64 :=
  let (lo1, c1) := adc64 acc (a * b) false
  let (lo2, c2) := adc64 lo1 carry false
  (lo2, umulh64 a b + (if c1 then 1#64 else 0#64) + (if c2 then 1#64 else 0#64))

/-- `umulh64 a b` equals `(a.toNat * b.toNat) / 2^64`. -/
theorem umulh64_toNat (a b : BitVec 64) :
    (umulh64 a b).toNat = (a.toNat * b.toNat) / 2 ^ 64 := by
  have ha := a.isLt; have hb := b.isLt
  have hpow : 2 ^ 64 * 2 ^ 64 = 2 ^ 128 := by rw [← Nat.pow_add]
  have hlt128 : 2 ^ 64 < 2 ^ 128 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hprod : a.toNat * b.toNat < 2 ^ 128 :=
    hpow ▸ Nat.mul_lt_mul_of_lt_of_lt ha hb
  have hdiv : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)]
    exact hpow.symm ▸ hprod
  unfold umulh64 BitVec.truncate BitVec.zeroExtend
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans ha hlt128),
      Nat.mod_eq_of_lt (Nat.lt_trans hb hlt128),
      Nat.mod_eq_of_lt hprod, Nat.mod_eq_of_lt hdiv]

/-- Exact 128-bit product identity for `(a * b, umulh64 a b)`. -/
theorem mulWide64_val (a b : BitVec 64) :
    (a * b).toNat + (umulh64 a b).toNat * 2 ^ 64 = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul, umulh64_toNat, Nat.mul_comm _ (2 ^ 64), Nat.mod_add_div]

private theorem mul_add_add_lt_sq {B a b acc c : Nat}
    (ha : a < B) (hb : b < B) (hacc : acc < B) (hc : c < B) :
    acc + a * b + c < B * B := by
  have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le a) ha
  have h1 : a * b ≤ (B - 1) * (B - 1) :=
    Nat.mul_le_mul (Nat.le_sub_one_of_lt ha) (Nat.le_sub_one_of_lt hb)
  have h2 : (B - 1) * (B - 1) + (B - 1) = (B - 1) * B := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel hB]
  have h3 : (B - 1) * B + B = B * B := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel hB]
  omega

private theorem hi_lt_of_add_mul_lt {B lo hi s : Nat}
    (hsum : lo + hi * B = s) (hlt : s < B * B) : hi < B :=
  Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (hsum.symm ▸ hlt))

/-- Exact 128-bit value identity for `mac64`. -/
theorem mac64_val (acc a b : BitVec 64) :
    (mac64 acc a b).1.toNat + (mac64 acc a b).2.toNat * 2 ^ 64 =
      acc.toNat + a.toNat * b.toNat := by
  unfold mac64; dsimp only
  have hadc := adc64_val acc (a * b) false
  have hmul := mulWide64_val a b
  simp only [Bool.toNat_false, Nat.add_zero] at hadc
  have hsum : (adc64 acc (a * b) false).1.toNat +
      ((umulh64 a b).toNat + (adc64 acc (a * b) false).2.toNat) * 2 ^ 64 =
      acc.toNat + a.toNat * b.toNat := by
    rw [Nat.add_mul, ← Nat.add_assoc, Nat.add_right_comm _ ((umulh64 a b).toNat * 2 ^ 64),
        hadc, Nat.add_assoc, hmul]
  have hhi : (umulh64 a b).toNat + (adc64 acc (a * b) false).2.toNat < 2 ^ 64 :=
    hi_lt_of_add_mul_lt hsum
      (by simpa only [Nat.add_zero] using mul_add_add_lt_sq a.isLt b.isLt acc.isLt (Nat.two_pow_pos 64))
  have hhi_eq : (umulh64 a b + if (adc64 acc (a * b) false).2 then 1#64 else 0#64).toNat =
      (umulh64 a b).toNat + (adc64 acc (a * b) false).2.toNat := by
    cases hc : (adc64 acc (a * b) false).2 <;>
      simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Bool.toNat_true,
        BitVec.toNat_add, BitVec.toNat_ofNat] at hhi ⊢
    · exact Nat.mod_eq_of_lt (by simpa only [Nat.zero_mod] using hhi)
    · have h1 : 1 % 2 ^ 64 = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
      rw [h1]; exact Nat.mod_eq_of_lt hhi
  rw [hhi_eq, hsum]

/-- Exact 128-bit value identity for `macCarry64`. -/
theorem macCarry64_val (acc a b c : BitVec 64) :
    (macCarry64 acc a b c).1.toNat + (macCarry64 acc a b c).2.toNat * 2 ^ 64 =
      acc.toNat + a.toNat * b.toNat + c.toNat := by
  unfold macCarry64; dsimp only
  have hadc1 := adc64_val acc (a * b) false
  have hadc2 := adc64_val (adc64 acc (a * b) false).1 c false
  have hmul := mulWide64_val a b
  simp only [Bool.toNat_false, Nat.add_zero] at hadc1 hadc2
  have hsum : (adc64 (adc64 acc (a * b) false).1 c false).1.toNat +
      ((umulh64 a b).toNat + (adc64 acc (a * b) false).2.toNat +
        (adc64 (adc64 acc (a * b) false).1 c false).2.toNat) * 2 ^ 64 =
      acc.toNat + a.toNat * b.toNat + c.toNat := by
    rw [Nat.add_mul, Nat.add_mul, ← Nat.add_assoc, ← Nat.add_assoc,
        Nat.add_right_comm _ ((adc64 acc (a * b) false).2.toNat * 2 ^ 64),
        Nat.add_right_comm _ ((umulh64 a b).toNat * 2 ^ 64),
        hadc2, Nat.add_right_comm _ c.toNat, Nat.add_right_comm _ c.toNat,
        Nat.add_right_comm _ ((umulh64 a b).toNat * 2 ^ 64),
        hadc1, Nat.add_assoc acc.toNat, hmul]
  have hhi : (umulh64 a b).toNat + (adc64 acc (a * b) false).2.toNat +
      (adc64 (adc64 acc (a * b) false).1 c false).2.toNat < 2 ^ 64 :=
    hi_lt_of_add_mul_lt hsum (mul_add_add_lt_sq a.isLt b.isLt acc.isLt c.isLt)
  have h1 : 1 % 2 ^ 64 = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  have hhi_eq : (umulh64 a b +
      (if (adc64 acc (a * b) false).2 then 1#64 else 0#64) +
      (if (adc64 (adc64 acc (a * b) false).1 c false).2 then 1#64 else 0#64)).toNat =
      (umulh64 a b).toNat + (adc64 acc (a * b) false).2.toNat +
        (adc64 (adc64 acc (a * b) false).1 c false).2.toNat := by
    cases hc1 : (adc64 acc (a * b) false).2 <;>
      cases hc2 : (adc64 (adc64 acc (a * b) false).1 c false).2 <;>
      simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Bool.toNat_true,
        BitVec.toNat_add, BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero, h1] at hhi ⊢
    · rw [Nat.mod_eq_of_lt hhi, Nat.mod_eq_of_lt hhi]
    · rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_succ _) hhi), Nat.mod_eq_of_lt hhi]
    · rw [Nat.mod_eq_of_lt hhi, Nat.mod_eq_of_lt hhi]
    · rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_succ _) hhi), Nat.mod_eq_of_lt hhi]
  rw [hhi_eq, hsum]

/-! ## 3. Magic-Multiplier Unsigned Division and Barrett Reduction -/

/-- Granlund–Montgomery magic-multiplier unsigned division identity: if `d > 0`, `2^s ≤ m * d`,
and `n * (m * d - 2^s) < 2^s`, then `(n * m) / 2^s = n / d`. -/
theorem magicDiv_eq (n m d s : Nat) (hd : 0 < d)
    (hlo : 2 ^ s ≤ m * d)
    (hhi : n * (m * d - 2 ^ s) < 2 ^ s) :
    (n * m) / 2 ^ s = n / d := by
  have hpow : 0 < 2 ^ s := Nat.two_pow_pos s
  apply Nat.div_eq_of_lt_le
  · calc (n / d) * 2 ^ s
        ≤ (n / d) * (m * d) := Nat.mul_le_mul_left _ hlo
      _ = (d * (n / d)) * m := by
          rw [Nat.mul_comm m d, Nat.mul_left_comm, ← Nat.mul_assoc]
      _ ≤ n * m := Nat.mul_le_mul_right _ (Nat.mul_div_le n d)
  · have hstep : n * (m * d) = n * 2 ^ s + n * (m * d - 2 ^ s) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hlo]
    have hlt1 : n * (m * d) < (n + 1) * 2 ^ s := by
      rw [hstep, Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hhi _
    have hn1 : n + 1 ≤ (n / d + 1) * d := by
      have hdm : n = d * (n / d) + n % d := (Nat.div_add_mod n d).symm
      have hmod : n % d < d := Nat.mod_lt n hd
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n / d) d]; omega
    have hlt2 : n * m * d < ((n / d + 1) * 2 ^ s) * d := by
      calc n * m * d
          = n * (m * d) := Nat.mul_assoc n m d
        _ < (n + 1) * 2 ^ s := hlt1
        _ ≤ (n / d + 1) * d * 2 ^ s := Nat.mul_le_mul_right _ hn1
        _ = ((n / d + 1) * 2 ^ s) * d := by rw [Nat.mul_right_comm]
    exact Nat.lt_of_mul_lt_mul_right hlt2

/-- 64-bit `UMULH`-based magic-multiplier division: `(umulh64 n m >>> sh).toNat = n.toNat / d`. -/
theorem magicDiv_umulh64 (n m : BitVec 64) (d sh : Nat) (hd : 0 < d)
    (hlo : 2 ^ (64 + sh) ≤ m.toNat * d)
    (hhi : n.toNat * (m.toNat * d - 2 ^ (64 + sh)) < 2 ^ (64 + sh)) :
    (umulh64 n m >>> sh).toNat = n.toNat / d := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, umulh64_toNat,
      Nat.div_div_eq_div_mul, ← Nat.pow_add]
  exact magicDiv_eq n.toNat m.toNat d (64 + sh) hd hlo hhi

/-- Overflow-safe add-and-shift magic-multiplier division (used when the multiplier exceeds `2^64`):
`(q + (n.toNat - q) / 2) / 2^sh = n.toNat / d` where `q = (umulh64 n m).toNat`. -/
theorem magicDiv_addShift_umulh64 (n m : BitVec 64) (d sh : Nat) (hd : 0 < d)
    (hlo : 2 ^ (65 + sh) ≤ (2 ^ 64 + m.toNat) * d)
    (hhi : n.toNat * ((2 ^ 64 + m.toNat) * d - 2 ^ (65 + sh)) < 2 ^ (65 + sh)) :
    let q := (umulh64 n m).toNat
    (q + (n.toNat - q) / 2) / 2 ^ sh = n.toNat / d := by
  intro q
  have hq_eq : q = (n.toNat * m.toNat) / 2 ^ 64 := umulh64_toNat n m
  have hq_le : q ≤ n.toNat := by
    rw [hq_eq]
    have hmul : n.toNat * m.toNat ≤ n.toNat * 2 ^ 64 := Nat.mul_le_mul_left _ (Nat.le_of_lt m.isLt)
    exact Nat.le_trans (Nat.div_le_div_right hmul)
      (by rw [Nat.mul_div_cancel _ (Nat.two_pow_pos 64)]; exact Nat.le_refl _)
  have hhalf : q + (n.toNat - q) / 2 = (n.toNat + q) / 2 := by omega
  have hadd : n.toNat + q = (n.toNat * (2 ^ 64 + m.toNat)) / 2 ^ 64 := by
    rw [hq_eq, Nat.mul_add, Nat.add_comm (n.toNat * 2 ^ 64),
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos 64), Nat.add_comm]
  rw [hhalf, hadd, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  have hpow : 2 ^ 64 * (2 * 2 ^ sh) = 2 ^ (65 + sh) := by
    rw [← Nat.mul_assoc, Nat.pow_add, show 2 ^ 65 = 2 ^ 64 * 2 from Nat.pow_succ 2 64]
  rw [hpow]
  exact magicDiv_eq n.toNat (2 ^ 64 + m.toNat) d (65 + sh) hd hlo hhi

/-- BitVec form of `magicDiv_addShift_umulh64` (neither `n - q` nor `q + ((n - q) >>> 1)`
overflows 64 bits). -/
theorem magicDiv_addShift_umulh64_bv (n m : BitVec 64) (d sh : Nat) (hd : 0 < d)
    (hlo : 2 ^ (65 + sh) ≤ (2 ^ 64 + m.toNat) * d)
    (hhi : n.toNat * ((2 ^ 64 + m.toNat) * d - 2 ^ (65 + sh)) < 2 ^ (65 + sh)) :
    let q := umulh64 n m
    ((q + ((n - q) >>> 1)) >>> sh).toNat = n.toNat / d := by
  intro q
  have hq_le : q.toNat ≤ n.toNat := by
    rw [umulh64_toNat]
    have hmul : n.toNat * m.toNat ≤ n.toNat * 2 ^ 64 := Nat.mul_le_mul_left _ (Nat.le_of_lt m.isLt)
    exact Nat.le_trans (Nat.div_le_div_right hmul)
      (by rw [Nat.mul_div_cancel _ (Nat.two_pow_pos 64)]; exact Nat.le_refl _)
  have hn := n.isLt
  have hsub : (n - q).toNat = n.toNat - q.toNat := by rw [BitVec.toNat_sub]; omega
  have hsum : (q + ((n - q) >>> 1)).toNat = q.toNat + (n.toNat - q.toNat) / 2 := by
    rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hsub]
    have h2 : 2 ^ 1 = 2 := rfl
    rw [h2]; omega
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hsum]
  exact magicDiv_addShift_umulh64 n m d sh hd hlo hhi

/-- Barrett reduction specification: if `mu * d ≤ 2^s` and `n * (2^s - mu * d) < 2^s * d`,
then `q = (n * mu) / 2^s` satisfies `q * d ≤ n`, `n - q * d < 2 * d`, and
`(n - q * d) % d = n % d`. -/
theorem barrettRed_spec (n mu d s : Nat) (hd : 0 < d)
    (hlo : mu * d ≤ 2 ^ s)
    (hhi : n * (2 ^ s - mu * d) < 2 ^ s * d) :
    let q := (n * mu) / 2 ^ s
    q * d ≤ n ∧ n - q * d < 2 * d ∧ (n - q * d) % d = n % d := by
  intro q
  have hpow : 0 < 2 ^ s := Nat.two_pow_pos s
  have hqd_le : q * d ≤ n := by
    have h2 : q * d * 2 ^ s ≤ n * 2 ^ s := by
      calc q * d * 2 ^ s
          = q * 2 ^ s * d := Nat.mul_right_comm q d (2 ^ s)
        _ ≤ n * mu * d := Nat.mul_le_mul_right d (Nat.div_mul_le_self (n * mu) (2 ^ s))
        _ = n * (mu * d) := Nat.mul_assoc n mu d
        _ ≤ n * 2 ^ s := Nat.mul_le_mul_left n hlo
    exact Nat.le_of_mul_le_mul_right h2 hpow
  have hrem_lt : n - q * d < 2 * d := by
    have hq1 : n * mu < (q + 1) * 2 ^ s := by
      have hmod : (n * mu) % 2 ^ s < 2 ^ s := Nat.mod_lt _ hpow
      have hdm : 2 ^ s * q + (n * mu) % 2 ^ s = n * mu := Nat.div_add_mod (n * mu) (2 ^ s)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q (2 ^ s)]; omega
    have h1 : n * (mu * d) < (q + 1) * 2 ^ s * d := by
      rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right hq1 hd
    have hsum : n * 2 ^ s < (q + 2) * d * 2 ^ s := by
      have hsplit : n * 2 ^ s = n * (mu * d) + n * (2 ^ s - mu * d) := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hlo]
      have h2 : (q + 1) * 2 ^ s * d + 2 ^ s * d = (q + 2) * d * 2 ^ s := by
        rw [Nat.mul_right_comm (q + 1), Nat.mul_comm (2 ^ s) d, ← Nat.add_mul,
            show (q + 1) * d + d = (q + 2) * d by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.two_mul, Nat.add_assoc]]
      rw [hsplit, ← h2]
      exact Nat.add_lt_add h1 hhi
    have hn_lt : n < (q + 2) * d := Nat.lt_of_mul_lt_mul_right hsum
    rw [Nat.add_mul] at hn_lt; omega
  have hmod : (n - q * d) % d = n % d := by
    have heq : n = (n - q * d) + q * d := (Nat.sub_add_cancel hqd_le).symm
    conv => rhs; rw [heq]
    rw [Nat.add_mul_mod_self_right]
  exact ⟨hqd_le, hrem_lt, hmod⟩

/-- Exact conditional subtraction finishing a Barrett reduction. -/
theorem barrettRed_exact (n mu d s : Nat) (hd : 0 < d)
    (hlo : mu * d ≤ 2 ^ s)
    (hhi : n * (2 ^ s - mu * d) < 2 ^ s * d) :
    let r := n - ((n * mu) / 2 ^ s) * d
    (if d ≤ r then r - d else r) = n % d := by
  intro r
  obtain ⟨_, hlt, hmod⟩ := barrettRed_spec n mu d s hd hlo hhi
  split
  · rename_i hge
    have heq : r = (r - d) + d := (Nat.sub_add_cancel hge).symm
    rw [← hmod]
    change r - d = r % d
    conv => rhs; rw [heq]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rename_i hnot
    rw [← hmod, Nat.mod_eq_of_lt (by omega)]

/-- Standard Barrett specialization with `mu = 2^s / d` and `n ≤ 2^s`. -/
theorem barrettRed_of_div (n d s : Nat) (hd : 0 < d) (hn : n ≤ 2 ^ s) :
    let r := n - ((n * (2 ^ s / d)) / 2 ^ s) * d
    (if d ≤ r then r - d else r) = n % d := by
  have hlo : (2 ^ s / d) * d ≤ 2 ^ s := Nat.div_mul_le_self (2 ^ s) d
  have hrem : 2 ^ s - (2 ^ s / d) * d = 2 ^ s % d := by
    have hdm := Nat.div_add_mod (2 ^ s) d
    rw [Nat.mul_comm d (2 ^ s / d)] at hdm; omega
  have hhi : n * (2 ^ s - (2 ^ s / d) * d) < 2 ^ s * d := by
    rw [hrem]
    calc n * (2 ^ s % d)
        ≤ 2 ^ s * (2 ^ s % d) := Nat.mul_le_mul_right _ hn
      _ < 2 ^ s * d := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hd) (Nat.two_pow_pos s)
  exact barrettRed_exact n (2 ^ s / d) d s hd hlo hhi


end AtomSep.Pure
