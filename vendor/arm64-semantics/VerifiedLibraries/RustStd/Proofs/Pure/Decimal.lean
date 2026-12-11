/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure
public import Arm64.Trusted.Pure.Ascii

/-!
# Pure Base-10 Formatting Algebra & Reciprocal-Multiplication Identities (`Pure.Decimal`)

Pure mathematical foundation for `core::fmt::num::imp::<impl u64>::_fmt_inner`:
1. Exact reciprocal-multiplication division identities for `u64 / 10000`
   (`0x346dc5d63886594b`, shift `75 = 64 + 11`) and `(r < 10000) / 100` (`5243`, shift `2 + 17`).
2. `DEC_DIGITS_LUT` (`"000102...99"`, 200 bytes) byte lookup lemmas.
3. Unfolding, 1/2/3/4-digit chunk decomposition, and `≤ 20`-byte length bound for
   `Arm64.formatDecimalNat`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd.Pure

open Arm64

/-! ## 1. Reciprocal-Multiplication Division Identities -/

/-- For every 64-bit unsigned integer `n < 2 ^ 64`, multiplying by `0x346dc5d63886594b`
    (`3777893186295716171`) and right-shifting by `75` (`64` from `UMULH` + `11` from `LSR`)
    computes `n / 10000` exactly. -/
theorem div_10000_magic {n : Nat} (hn : n < 2 ^ 64) :
    ((n * 0x346dc5d63886594b) / 2 ^ 64) / 2 ^ 11 = n / 10000 := by
  rw [Nat.div_div_eq_div_mul]
  have hpow : (2 ^ 64 : Nat) * 2 ^ 11 = 37778931862957161709568 := by decide
  rw [hpow]
  let q := n / 10000
  let r := n % 10000
  have hdecomp : n = 10000 * q + r := (Nat.div_add_mod n 10000).symm
  have hr : r < 10000 := Nat.mod_lt n (by decide)
  have hq : q ≤ 1844674407370955 := by
    dsimp [q]
    have hle : n ≤ 18446744073709551615 := by
      have h64 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
      omega
    have htop_div : (18446744073709551615 : Nat) / 10000 = 1844674407370955 := by decide
    rw [← htop_div]
    exact Nat.div_le_div_right hle
  have hmul :
      n * 3777893186295716171 =
        q * 37778931862957161709568 + (432 * q + r * 3777893186295716171) := by
    have h10k : (10000 : Nat) * 3777893186295716171 = 37778931862957161709568 + 432 := by decide
    calc
      n * 3777893186295716171
          = (10000 * q + r) * 3777893186295716171 := by rw [← hdecomp]
      _ = q * (10000 * 3777893186295716171) + r * 3777893186295716171 := by
            rw [Nat.add_mul, Nat.mul_comm 10000 q, Nat.mul_assoc]
      _ = q * (37778931862957161709568 + 432) + r * 3777893186295716171 := by rw [h10k]
      _ = q * 37778931862957161709568 + (432 * q + r * 3777893186295716171) := by
            rw [Nat.mul_add, Nat.mul_comm q 432, Nat.add_assoc]
  have herr_lt : 432 * q + r * 3777893186295716171 < 37778931862957161709568 := by
    have hq_mul : 432 * q ≤ 432 * 1844674407370955 := Nat.mul_le_mul_left 432 hq
    have hr_le : r ≤ 9999 := Nat.le_of_lt_succ hr
    have hr_mul : r * 3777893186295716171 ≤ 9999 * 3777893186295716171 :=
      Nat.mul_le_mul_right 3777893186295716171 hr_le
    have hsum : 432 * q + r * 3777893186295716171 ≤
        432 * 1844674407370955 + 9999 * 3777893186295716171 := Nat.add_le_add hq_mul hr_mul
    have htop : 432 * 1844674407370955 + 9999 * 3777893186295716171 <
        37778931862957161709568 := by decide
    exact Nat.lt_of_le_of_lt hsum htop
  rw [hmul, Nat.add_comm (q * _), Nat.add_mul_div_right _ _ (by decide),
      Nat.div_eq_of_lt herr_lt, Nat.zero_add]

/-- For every `r < 10000`, `((r / 4) * 5243) / 2 ^ 17 = r / 100`. -/
theorem div_100_magic {r : Nat} (hr : r < 10000) :
    ((r / 4) * 5243) / 131072 = r / 100 := by
  let q := r / 100
  let rem := r % 100
  have hdecomp : r = 100 * q + rem := (Nat.div_add_mod r 100).symm
  have hrem : rem < 100 := Nat.mod_lt r (by decide)
  have hq : q < 100 := by dsimp [q]; omega
  have hr4 : r / 4 = 25 * q + rem / 4 := by
    rw [hdecomp]
    omega
  have hmul : (r / 4) * 5243 = q * 131072 + (3 * q + (rem / 4) * 5243) := by
    rw [hr4]
    omega
  have herr_lt : 3 * q + (rem / 4) * 5243 < 131072 := by
    omega
  rw [hmul, Nat.add_comm (q * _), Nat.add_mul_div_right _ _ (by decide),
      Nat.div_eq_of_lt herr_lt, Nat.zero_add]

/-! ## 2. `DEC_DIGITS_LUT` (`"000102...99"`) Table Model -/

/-- ASCII byte for decimal digit `d` (`0 ≤ d < 10`). -/
def digitAscii (d : Nat) : BitVec 8 :=
  BitVec.ofNat 8 (0x30 + d)

/-- Pure 200-byte lookup table `"000102...99"` used by `core::fmt::num::imp::_fmt_inner`. -/
def decDigitsLut : List (BitVec 8) :=
  (List.range 100).flatMap fun k => [digitAscii (k / 10), digitAscii (k % 10)]

theorem decDigitsLut_length : decDigitsLut.length = 200 := by
  decide +kernel

theorem decDigitsLut_even {k : Nat} (hk : k < 100) :
    decDigitsLut.getD (2 * k) 0#8 = digitAscii (k / 10) := by
  revert hk
  suffices ∀ j : Fin 100, decDigitsLut.getD (2 * j.val) 0#8 = digitAscii (j.val / 10) by
    intro hk; exact this ⟨k, hk⟩
  decide +kernel

theorem decDigitsLut_odd {k : Nat} (hk : k < 100) :
    decDigitsLut.getD (2 * k + 1) 0#8 = digitAscii (k % 10) := by
  revert hk
  suffices ∀ j : Fin 100, decDigitsLut.getD (2 * j.val + 1) 0#8 = digitAscii (j.val % 10) by
    intro hk; exact this ⟨k, hk⟩
  decide +kernel

theorem decDigitsLut_pair {k : Nat} (hk : k < 100) :
    (decDigitsLut.drop (2 * k)).take 2 = [digitAscii (k / 10), digitAscii (k % 10)] := by
  revert hk
  suffices ∀ j : Fin 100,
      (decDigitsLut.drop (2 * j.val)).take 2 = [digitAscii (j.val / 10), digitAscii (j.val % 10)] by
    intro hk; exact this ⟨k, hk⟩
  decide +kernel

/-! ## 3. `Arm64.formatDecimalNat` Decomposition & Length Bounds -/

private theorem natToDigits10Aux_irrel :
    ∀ (n fuel1 fuel2 : Nat) (acc : List Nat),
      n < fuel1 → n < fuel2 →
      natToDigits10Aux fuel1 n acc = natToDigits10Aux fuel2 n acc := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro fuel1 fuel2 acc hf1 hf2
    cases fuel1 with
    | zero => omega
    | succ f1 =>
      cases fuel2 with
      | zero => omega
      | succ f2 =>
        simp only [natToDigits10Aux]
        split
        · rfl
        · rename_i hge
          have hdiv_lt : n / 10 < n := Nat.div_lt_self (by omega) (by decide)
          exact ih (n / 10) hdiv_lt f1 f2 ((n % 10) :: acc) (by omega) (by omega)

private theorem natToDigits10Aux_append :
    ∀ (n fuel : Nat) (acc : List Nat),
      n < fuel →
      natToDigits10Aux fuel n acc = natToDigits10 n ++ acc := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro fuel acc hf
    cases fuel with
    | zero => omega
    | succ f =>
      unfold natToDigits10
      rw [natToDigits10Aux_irrel n (f + 1) (n + 1) acc hf (by omega)]
      simp only [natToDigits10Aux]
      split
      · simp
      · rename_i hge
        have hdiv_lt : n / 10 < n := Nat.div_lt_self (by omega) (by decide)
        rw [ih (n / 10) hdiv_lt n ((n % 10) :: acc) (by omega),
            ih (n / 10) hdiv_lt n [n % 10] (by omega)]
        simp [List.append_assoc]

/-- Single-digit `formatDecimalNat` (`d < 10`). -/
theorem formatDecimalNat_lt_10 {d : Nat} (hd : d < 10) :
    formatDecimalNat d = [digitAscii d] := by
  unfold formatDecimalNat natToDigits10 digitAscii
  cases d with
  | zero => rfl
  | succ d' =>
    simp [natToDigits10Aux, hd, Nat.mod_eq_of_lt hd]

/-- Step equation for `formatDecimalNat` when `n ≥ 10`. -/
theorem formatDecimalNat_ge_10 {n : Nat} (hn : 10 ≤ n) :
    formatDecimalNat n = formatDecimalNat (n / 10) ++ [digitAscii (n % 10)] := by
  have hnot : ¬ (n < 10) := by omega
  have hdigits : natToDigits10 n = natToDigits10 (n / 10) ++ [n % 10] := by
    unfold natToDigits10
    conv => lhs; unfold natToDigits10Aux
    simp only [hnot, ite_false]
    exact natToDigits10Aux_append (n / 10) n [n % 10] (Nat.div_lt_self (by omega) (by decide))
  unfold formatDecimalNat digitAscii
  rw [hdigits, List.map_append]
  rfl

/-- 2-digit formatting slice (`00..99`). -/
def twoDigitsAscii (k : Nat) : List (BitVec 8) :=
  [digitAscii (k / 10), digitAscii (k % 10)]

/-- 4-digit formatting slice (`0000..9999`). -/
def fourDigitsAscii (r : Nat) : List (BitVec 8) :=
  twoDigitsAscii (r / 100) ++ twoDigitsAscii (r % 100)

@[simp]
theorem twoDigitsAscii_length (k : Nat) : (twoDigitsAscii k).length = 2 := rfl

@[simp]
theorem fourDigitsAscii_length (r : Nat) : (fourDigitsAscii r).length = 4 := rfl

/-- Two-digit number (`10 ≤ n < 100`). -/
theorem formatDecimalNat_10_to_99 {n : Nat} (hlo : 10 ≤ n) (hhi : n < 100) :
    formatDecimalNat n = twoDigitsAscii n := by
  rw [formatDecimalNat_ge_10 hlo, formatDecimalNat_lt_10 (by omega)]
  rfl

/-- Three-digit number (`100 ≤ n < 1000`). -/
theorem formatDecimalNat_100_to_999 {n : Nat} (hlo : 100 ≤ n) (hhi : n < 1000) :
    formatDecimalNat n = digitAscii (n / 100) :: twoDigitsAscii (n % 100) := by
  have hn10 : 10 ≤ n := by omega
  have hq10 : 10 ≤ n / 10 := by omega
  have hq_lt : n / 10 < 100 := by omega
  rw [formatDecimalNat_ge_10 hn10, formatDecimalNat_10_to_99 hq10 hq_lt]
  simp only [twoDigitsAscii, Nat.div_div_eq_div_mul]
  have hmid : (n / 10) % 10 = (n % 100) / 10 := by omega
  have hlow : n % 10 = (n % 100) % 10 := by omega
  rw [hmid, hlow]
  rfl

/-- Four-digit chunk step for `n ≥ 1000`:
    - when `1000 ≤ n < 10000` (`n / 10000 = 0`), `formatDecimalNat n = fourDigitsAscii (n % 10000)`;
    - when `n ≥ 10000`, `formatDecimalNat n = formatDecimalNat (n / 10000) ++ fourDigitsAscii (n % 10000)`. -/
theorem formatDecimalNat_ge_1000 {n : Nat} (hn : 1000 ≤ n) :
    formatDecimalNat n =
      (if n / 10000 = 0 then [] else formatDecimalNat (n / 10000)) ++
        fourDigitsAscii (n % 10000) := by
  have hd0 : formatDecimalNat n = formatDecimalNat (n / 10) ++ [digitAscii (n % 10)] :=
    formatDecimalNat_ge_10 (by omega)
  have hd1 : formatDecimalNat (n / 10) =
      formatDecimalNat (n / 100) ++ [digitAscii ((n / 10) % 10)] := by
    rw [formatDecimalNat_ge_10 (by omega), Nat.div_div_eq_div_mul]
  have hd2 : formatDecimalNat (n / 100) =
      formatDecimalNat (n / 1000) ++ [digitAscii ((n / 100) % 10)] := by
    rw [formatDecimalNat_ge_10 (by omega), Nat.div_div_eq_div_mul]
  by_cases h10000 : n < 10000
  · have hq0 : n / 10000 = 0 := Nat.div_eq_of_lt h10000
    have hr_eq : n % 10000 = n := Nat.mod_eq_of_lt h10000
    have hd3 : formatDecimalNat (n / 1000) = [digitAscii (n / 1000)] :=
      formatDecimalNat_lt_10 (by omega)
    simp only [hq0, hr_eq, ↓reduceIte, List.nil_append]
    rw [hd0, hd1, hd2, hd3]
    simp only [fourDigitsAscii, twoDigitsAscii, List.cons_append, List.nil_append]
    have e1 : (n / 100) / 10 = n / 1000 := by omega
    have e2 : (n % 100) / 10 = (n / 10) % 10 := by omega
    have e3 : (n % 100) % 10 = n % 10 := by omega
    rw [e1, e2, e3]
  · have hge10000 : 10000 ≤ n := by omega
    have hq_ne : n / 10000 ≠ 0 := by omega
    have hd3 : formatDecimalNat (n / 1000) =
        formatDecimalNat (n / 10000) ++ [digitAscii ((n / 1000) % 10)] := by
      rw [formatDecimalNat_ge_10 (by omega), Nat.div_div_eq_div_mul]
    simp only [hq_ne, ↓reduceIte]
    rw [hd0, hd1, hd2, hd3]
    simp only [fourDigitsAscii, twoDigitsAscii, List.append_assoc, List.cons_append, List.nil_append]
    have e1 : ((n % 10000) / 100) / 10 = (n / 1000) % 10 := by omega
    have e2 : ((n % 10000) / 100) % 10 = (n / 100) % 10 := by omega
    have e3 : ((n % 10000) % 100) / 10 = (n / 10) % 10 := by omega
    have e4 : ((n % 10000) % 100) % 10 = n % 10 := by omega
    rw [e1, e2, e3, e4]

/-- Every `formatDecimalNat n` is non-empty (`1 ≤ length`). -/
theorem formatDecimalNat_length_pos (n : Nat) : 1 ≤ (formatDecimalNat n).length := by
  by_cases h10 : n < 10
  · rw [formatDecimalNat_lt_10 h10]; simp
  · rw [formatDecimalNat_ge_10 (by omega), List.length_append]
    simp

/-- Upper bound on `formatDecimalNat n` length by powers of `10`. -/
theorem formatDecimalNat_length_le_pow :
    ∀ (k n : Nat), 1 ≤ k → n < 10 ^ k → (formatDecimalNat n).length ≤ k := by
  intro k
  induction k with
  | zero => intro _ hk; omega
  | succ k' ih =>
    intro n _ hlt
    cases k' with
    | zero =>
      rw [formatDecimalNat_lt_10 (by simpa using hlt)]
      simp
    | succ k'' =>
      by_cases h10 : n < 10
      · rw [formatDecimalNat_lt_10 h10]
        simp
      · rw [formatDecimalNat_ge_10 (by omega), List.length_append]
        have hdiv : n / 10 < 10 ^ (k'' + 1) := by
          rw [Nat.pow_succ] at hlt
          exact Nat.div_lt_of_lt_mul (by omega)
        have hih := ih (n / 10) (by omega) hdiv
        simp only [List.length]
        omega

/-- Every 64-bit unsigned integer formats to between `1` and `20` ASCII decimal bytes. -/
theorem formatDecimalNat_u64_length {n : Nat} (hn : n < 2 ^ 64) :
    1 ≤ (formatDecimalNat n).length ∧ (formatDecimalNat n).length ≤ 20 := by
  refine ⟨formatDecimalNat_length_pos n, formatDecimalNat_length_le_pow 20 n (by decide) ?_⟩
  have h20 : (2 ^ 64 : Nat) < 10 ^ 20 := by decide
  exact Nat.lt_trans hn h20

end VerifiedLibraries.RustStd.Pure
