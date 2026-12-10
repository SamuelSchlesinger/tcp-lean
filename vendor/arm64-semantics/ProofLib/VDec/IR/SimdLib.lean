/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.IR.Syntax
public import ProofLib.Pure.SimdLanes
import ProofLib.BV.SimdEval

/-!
# `IRProofLib` NEON SIMD & Bit-Scan Algebra (`VDec.IR.SimdLib`)

- **Layer / Role**: Untrusted proof library (`Role::Proof`, `0` TCB edits).
- **Exports**:
  - Byte-lane extraction (`byteLane64`), 8-bit lane masks (`packMask8`, `expandByteMask`), and
    exact algebraic characterizations of `evalDup8b`, `evalCmeq8b`, `evalCmltZero8b`, `evalUmaxv8b`,
    and `rbit64`/`clz64` lowest-set-byte-lane extraction for 8-lane SIMD byte scans.
  - 128-bit and 64-bit NEON lane extraction, `getSimdLane`/`setSimdLane` round-trip laws, and
    simp/bridge/algebraic libraries for `evalSimdThreeSameVal`, `evalSimdImmShiftVal`,
    `evalSimdInsDupVecVal`, `evalSimdInsDupGprVal`, `evalSimdPermuteVal`, `evalSimdExtVal`,
    `evalSimdTblVal`, `evalSimdModImmRmwVal`, `evalSimdTwoRegMiscVal`, and `Arm64.evalSimdThreeDiff`.
-/

public section

set_option autoImplicit false

namespace VDec.IR

open Arm64

/-- Extract little-endian byte lane `i` (`0 ≤ i < 8`) from a 64-bit word. -/
@[expose] def byteLane64 (w : BitVec 64) (i : Nat) : BitVec 8 :=
  (w >>> (i * 8)).truncate 8

/-- Pack 8 per-lane booleans into an 8-bit lane mask (`bit i = p i`). -/
@[expose] def packMask8 (p : Nat → Bool) : BitVec 8 :=
  (if p 0 then 0x01#8 else 0#8) |||
  (if p 1 then 0x02#8 else 0#8) |||
  (if p 2 then 0x04#8 else 0#8) |||
  (if p 3 then 0x08#8 else 0#8) |||
  (if p 4 then 0x10#8 else 0#8) |||
  (if p 5 then 0x20#8 else 0#8) |||
  (if p 6 then 0x40#8 else 0#8) |||
  (if p 7 then 0x80#8 else 0#8)

/-- Expand an 8-bit lane mask into an 8-byte word where lane `i` is `0xff` iff bit `i` is set. -/
@[expose] def expandByteMask (m : BitVec 8) : BitVec 64 :=
  (if m.getLsbD 0 then 0x00000000000000ff#64 else 0#64) |||
  (if m.getLsbD 1 then 0x000000000000ff00#64 else 0#64) |||
  (if m.getLsbD 2 then 0x0000000000ff0000#64 else 0#64) |||
  (if m.getLsbD 3 then 0x00000000ff000000#64 else 0#64) |||
  (if m.getLsbD 4 then 0x000000ff00000000#64 else 0#64) |||
  (if m.getLsbD 5 then 0x0000ff0000000000#64 else 0#64) |||
  (if m.getLsbD 6 then 0x00ff000000000000#64 else 0#64) |||
  (if m.getLsbD 7 then 0xff00000000000000#64 else 0#64)

/-- Extensionality for `packMask8` on lanes `0..7`. -/
theorem packMask8_congr {p q : Nat → Bool} (h : ∀ i < 8, p i = q i) :
    packMask8 p = packMask8 q := by
  simp only [packMask8, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

private theorem lt2_cases {n : Nat} (h : n < 2) : n = 0 ∨ n = 1 := by
  match n, h with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr rfl
  | m + 2, h => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 2 m) h)

private theorem lt4_cases {n : Nat} (h : n < 4) : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by
  match n, h with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr rfl))
  | m + 4, h => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 4 m) h)

private theorem lt8_cases {n : Nat} (h : n < 8) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by
  match n, h with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 5, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | 6, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  | 7, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  | m + 8, h => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 8 m) h)

private theorem mul_add_div_eq {a b c : Nat} (hb : 0 < b) (hc : c < b) :
    (a * b + c) / b = a := by
  rw [Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt hc, Nat.add_zero]

private theorem mul_add_mod_eq {a b c : Nat} (hc : c < b) :
    (a * b + c) % b = c := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]

private theorem mul_add_lt_mul {a b c d : Nat} (ha : a < d) (hc : c < b) :
    a * b + c < d * b :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc (a * b))
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right b ha)

private theorem div_ne_of_lt_mul {k i w : Nat} (hlt : k < i * w) : k / w ≠ i :=
  fun h => Nat.not_le.mpr hlt (by have := Nat.mul_div_le k w; rw [h, Nat.mul_comm] at this; exact this)

private theorem sub_lt_of_div_eq {k i w : Nat} (heq : k / w = i) (hw : 0 < w) : k - i * w < w := by
  have h := Nat.div_add_mod k w
  rw [heq, Nat.mul_comm] at h
  rw [← h, Nat.add_sub_cancel_left]
  exact Nat.mod_lt k hw

private theorem not_sub_lt_of_div_ne {k i w : Nat} (hge : ¬ (k < i * w)) (hne : k / w ≠ i)
    (hw : 0 < w) : ¬ (k - i * w < w) :=
  fun hlt => hne (by
    have hle : i * w ≤ k := Nat.not_lt.mp hge
    have hk : k = i * w + (k - i * w) := (Nat.add_sub_cancel' hle).symm
    rw [hk, mul_add_div_eq hw hlt])

private theorem not_lt_mul_of_div_eq {k i w : Nat} (heq : k / w = i) : ¬ (k < i * w) :=
  fun hlt => div_ne_of_lt_mul hlt heq

private theorem sub_mul_eq_mod {k i w : Nat} (heq : k / w = i) : k - i * w = k % w := by
  have h := Nat.div_add_mod k w
  rw [heq, Nat.mul_comm] at h
  conv => lhs; rw [← h]
  rw [Nat.add_sub_cancel_left]

private theorem bitMask_getLsbD {n w : Nat} (hw : w < n) (m : Nat) :
    (((1#n <<< w) - 1#n : BitVec n)).getLsbD m = decide (m < w) := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le w) hw)
  have hpow : 2 ^ w < 2 ^ n := Nat.pow_lt_pow_right (by decide : 1 < 2) hw
  have h1n : (1#n : BitVec n).toNat = 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.one_lt_two_pow hn0)]
  have h1 : (1#n <<< w : BitVec n).toNat = 2 ^ w := by
    rw [BitVec.toNat_shiftLeft, h1n, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt hpow
  have hsub : (((1#n <<< w) - 1#n : BitVec n)).toNat = 2 ^ w - 1 := by
    rw [BitVec.toNat_sub, h1, h1n]
    have hpos : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    have h1le : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hrew : 2 ^ n - 1 + 2 ^ w = 2 ^ n + (2 ^ w - 1) := by
      rw [← Nat.sub_add_comm h1le, Nat.add_sub_assoc hpos]
    rw [hrew, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hpow)
  change (((1#n <<< w) - 1#n : BitVec n)).toNat.testBit m = decide (m < w)
  rw [hsub, Nat.testBit_two_pow_sub_one]

private theorem bit1_shift_getLsbD {n : Nat} (hn : 1 < n) (c : Nat) {k : Nat} (hk : k < n) :
    (1#n <<< c : BitVec n).getLsbD k = decide (k = c) := by
  rw [BitVec.getLsbD_shiftLeft, decide_eq_true hk, Bool.true_and]
  have hb : ∀ m, (1#n : BitVec n).getLsbD m = decide (m < 1) := by
    intro m
    have h1 : (1#n : BitVec n) = (1#n <<< 1) - 1#n := by
      apply BitVec.eq_of_toNat_eq
      have h1n : (1#n : BitVec n).toNat = 1 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (Nat.ne_of_gt (Nat.lt_trans Nat.zero_lt_one hn)))]
      have h2lt : 2 < 2 ^ n := by
        calc 2 = 2 ^ 1 := rfl
          _ < 2 ^ n := Nat.pow_lt_pow_right (by decide) hn
      rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, h1n, Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_one,
        Nat.mod_eq_of_lt h2lt]
      have h1le : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [← Nat.sub_add_comm h1le, Nat.add_sub_assoc (by decide : 1 ≤ 2), Nat.add_mod_left,
        Nat.mod_eq_of_lt (Nat.lt_trans (by decide : 1 < 2) h2lt)]
    rw [h1]; exact bitMask_getLsbD hn m
  rw [hb]
  by_cases hlt : k < c
  · rw [decide_eq_true hlt, Bool.not_true, Bool.false_and, decide_eq_false (Nat.ne_of_lt hlt)]
  · rw [decide_eq_false hlt, Bool.not_false, Bool.true_and]
    by_cases heq : k = c
    · subst heq; rw [Nat.sub_self, decide_eq_true Nat.zero_lt_one, decide_eq_true rfl]
    · have hpos : 0 < k - c :=
        Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (Ne.symm heq))
      rw [decide_eq_false (Nat.not_lt.mpr hpos), decide_eq_false heq]

/-- Bit `i < 8` of `packMask8 p` equals `p i`. -/
theorem packMask8_getLsbD (p : Nat → Bool) {i : Nat} (hi : i < 8) :
    (packMask8 p).getLsbD i = p i := by
  have hchange : packMask8 p =
      (if p 0 then (1#8 <<< 0 : BitVec 8) else 0#8) |||
      (if p 1 then (1#8 <<< 1 : BitVec 8) else 0#8) |||
      (if p 2 then (1#8 <<< 2 : BitVec 8) else 0#8) |||
      (if p 3 then (1#8 <<< 3 : BitVec 8) else 0#8) |||
      (if p 4 then (1#8 <<< 4 : BitVec 8) else 0#8) |||
      (if p 5 then (1#8 <<< 5 : BitVec 8) else 0#8) |||
      (if p 6 then (1#8 <<< 6 : BitVec 8) else 0#8) |||
      (if p 7 then (1#8 <<< 7 : BitVec 8) else 0#8) := rfl
  have hbit : ∀ (b : Bool) (m : Nat),
      (if b then (1#8 <<< m : BitVec 8) else 0#8).getLsbD i = (b && decide (i = m)) := by
    intro b m; cases b
    · rw [ite_eq_right Bool.false_ne_true, BitVec.getLsbD_zero, Bool.false_and]
    · rw [ite_eq_left rfl, bit1_shift_getLsbD (by decide) m hi, Bool.true_and]
  rw [hchange]
  simp only [BitVec.getLsbD_or, hbit]
  rcases lt8_cases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Nat.reduceEqDiff, decide_false, decide_true,
      Bool.and_false, Bool.and_true, Bool.or_false, Bool.false_or]

/-- `packMask8 p = 0#8` iff `p i = false` for all `i < 8`. -/
theorem packMask8_eq_zero_iff (p : Nat → Bool) :
    packMask8 p = 0#8 ↔ ∀ i < 8, p i = false := by
  constructor
  · intro h i hi
    have hb := congrArg (fun x => x.getLsbD i) h
    rw [packMask8_getLsbD p hi, BitVec.getLsbD_zero] at hb
    exact hb
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [packMask8_getLsbD p hi, h i hi, BitVec.getLsbD_zero]

private theorem ff_getLsbD {n : Nat} (hn : 8 ≤ n) (m : Nat) :
    (0xff#n : BitVec n).getLsbD m = decide (m < 8) := by
  have hlt : 255 < 2 ^ n :=
    Nat.lt_of_lt_of_le (by decide : 255 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) hn)
  change (0xff#n : BitVec n).toNat.testBit m = decide (m < 8)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact Nat.testBit_two_pow_sub_one (n := 8) (i := m)

private theorem ff_shift_getLsbD {n : Nat} (hn : 8 ≤ n) (i : Nat) {k : Nat} (hk : k < n) :
    ((0xff#n <<< (i * 8) : BitVec n)).getLsbD k = decide (k / 8 = i) := by
  rw [BitVec.getLsbD_shiftLeft, decide_eq_true hk, Bool.true_and, ff_getLsbD hn]
  by_cases hlt : k < i * 8
  · rw [decide_eq_true hlt, Bool.not_true, Bool.false_and, decide_eq_false (div_ne_of_lt_mul hlt)]
  · rw [decide_eq_false hlt, Bool.not_false, Bool.true_and]
    by_cases heq : k / 8 = i
    · rw [decide_eq_true (sub_lt_of_div_eq heq (by decide)), decide_eq_true heq]
    · rw [decide_eq_false (not_sub_lt_of_div_ne hlt heq (by decide)), decide_eq_false heq]

private theorem expandByteMask_getLsbD (m : BitVec 8) {k : Nat} (hk : k < 64) :
    (expandByteMask m).getLsbD k = m.getLsbD (k / 8) := by
  have hterm : ∀ (b : Bool) (i : Nat),
      (if b then (0xff#64 <<< (i * 8) : BitVec 64) else 0#64).getLsbD k =
        (b && decide (k / 8 = i)) := by
    intro b i; cases b
    · rw [ite_eq_right Bool.false_ne_true, BitVec.getLsbD_zero, Bool.false_and]
    · rw [ite_eq_left rfl, ff_shift_getLsbD (by decide) i hk, Bool.true_and]
  have hchange : expandByteMask m =
      (if m.getLsbD 0 then (0xff#64 <<< (0 * 8) : BitVec 64) else 0#64) |||
      (if m.getLsbD 1 then (0xff#64 <<< (1 * 8) : BitVec 64) else 0#64) |||
      (if m.getLsbD 2 then (0xff#64 <<< (2 * 8) : BitVec 64) else 0#64) |||
      (if m.getLsbD 3 then (0xff#64 <<< (3 * 8) : BitVec 64) else 0#64) |||
      (if m.getLsbD 4 then (0xff#64 <<< (4 * 8) : BitVec 64) else 0#64) |||
      (if m.getLsbD 5 then (0xff#64 <<< (5 * 8) : BitVec 64) else 0#64) |||
      (if m.getLsbD 6 then (0xff#64 <<< (6 * 8) : BitVec 64) else 0#64) |||
      (if m.getLsbD 7 then (0xff#64 <<< (7 * 8) : BitVec 64) else 0#64) := rfl
  rw [hchange]
  simp only [BitVec.getLsbD_or, hterm]
  have hq : k / 8 < 8 := Nat.div_lt_of_lt_mul hk
  rcases lt8_cases hq with h | h | h | h | h | h | h | h <;>
    simp only [h, Nat.reduceEqDiff, decide_false, decide_true,
      Bool.and_false, Bool.and_true, Bool.or_false, Bool.false_or]

private theorem eq_mul8_add7_iff (k i : Nat) :
    decide (k = i * 8 + 7) = (decide (k / 8 = i) && decide (k % 8 = 7)) := by
  by_cases h : k = i * 8 + 7
  · subst h
    rw [decide_eq_true rfl, mul_add_div_eq (by decide) (by decide),
      mul_add_mod_eq (by decide), decide_eq_true rfl, decide_eq_true rfl]; rfl
  · rw [decide_eq_false h]
    by_cases hq : k / 8 = i
    · rw [decide_eq_true hq, Bool.true_and]
      by_cases hr : k % 8 = 7
      · exact False.elim (h (by have := Nat.div_add_mod k 8; rw [hq, hr, Nat.mul_comm] at this; exact this.symm))
      · rw [decide_eq_false hr]
    · rw [decide_eq_false hq, Bool.false_and]

private theorem msbMask64_getLsbD {k : Nat} (hk : k < 64) :
    (0x8080808080808080#64 : BitVec 64).getLsbD k = decide (k % 8 = 7) := by
  have hchange : (0x8080808080808080#64 : BitVec 64) =
      (1#64 <<< (0 * 8 + 7)) ||| (1#64 <<< (1 * 8 + 7)) |||
      (1#64 <<< (2 * 8 + 7)) ||| (1#64 <<< (3 * 8 + 7)) |||
      (1#64 <<< (4 * 8 + 7)) ||| (1#64 <<< (5 * 8 + 7)) |||
      (1#64 <<< (6 * 8 + 7)) ||| (1#64 <<< (7 * 8 + 7)) := rfl
  rw [hchange]
  simp only [BitVec.getLsbD_or, bit1_shift_getLsbD (by decide : 1 < 64) _ hk, eq_mul8_add7_iff]
  have hq : k / 8 < 8 := Nat.div_lt_of_lt_mul hk
  rcases lt8_cases hq with h | h | h | h | h | h | h | h <;>
    simp only [h, Nat.reduceEqDiff, decide_false, decide_true,
      Bool.false_and, Bool.true_and, Bool.or_false, Bool.false_or]

private theorem expandByteMask_lane_128 (m8 : BitVec 8) {i : Nat} (hi : i < 8) :
    (((expandByteMask m8).zeroExtend 128 >>> (i * 8)) &&& 0xff#128) =
      if m8.getLsbD i then 0xff#128 else 0#128 := by
  have hff : ∀ j, (0xff#128 : BitVec 128).getLsbD j = decide (j < 8) :=
    fun j => ff_getLsbD (by decide) j
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, hff j]
  by_cases hj8 : j < 8
  · have h64 : i * 8 + j < 64 := mul_add_lt_mul hi hj8
    have h128 : i * 8 + j < 128 := Nat.lt_trans h64 (by decide)
    have hdiv : (i * 8 + j) / 8 = i := mul_add_div_eq (by decide) hj8
    rw [expandByteMask_getLsbD m8 h64, hdiv, decide_eq_true h128, decide_eq_true hj8,
      Bool.true_and, Bool.and_true]
    cases m8.getLsbD i
    · rw [ite_eq_right Bool.false_ne_true, BitVec.getLsbD_zero]
    · rw [ite_eq_left rfl, hff j, decide_eq_true hj8]
  · rw [decide_eq_false hj8, Bool.and_false]
    cases m8.getLsbD i
    · rw [ite_eq_right Bool.false_ne_true, BitVec.getLsbD_zero]
    · rw [ite_eq_left rfl, hff j, decide_eq_false hj8]

private theorem evalUmaxv8bAux_expandByteMask (m8 : BitVec 8) :
    ∀ (n : Nat) (_hn : n ≤ 8) (b : Bool),
      evalUmaxv8bAux n ((expandByteMask m8).zeroExtend 128) (if b then 0xff#128 else 0#128) =
        if (b || (List.range n).any m8.getLsbD) then 0xff#128 else 0#128 := by
  intro n
  induction n with
  | zero => intro _ b; simp only [evalUmaxv8bAux, List.range_zero, List.any_nil, Bool.or_false]
  | succ k ih =>
    intro hle b
    simp only [evalUmaxv8bAux, expandByteMask_lane_128 m8 hle]
    have hstep :
        (if BitVec.ult (if b then 0xff#128 else 0#128) (if m8.getLsbD k then 0xff#128 else 0#128)
         then if m8.getLsbD k then 0xff#128 else 0#128
         else if b then 0xff#128 else 0#128) =
        (if (b || m8.getLsbD k) then 0xff#128 else 0#128) := by
      cases b <;> cases m8.getLsbD k <;> rfl
    rw [hstep, ih (Nat.le_of_succ_le hle) (b || m8.getLsbD k), List.range_succ, List.any_append,
      List.any_cons, List.any_nil, Bool.or_false]
    cases b <;> cases m8.getLsbD k <;> cases (List.range k).any m8.getLsbD <;> rfl

private theorem evalUmaxv8b_expandByteMask (m8 : BitVec 8) :
    evalUmaxv8b ((expandByteMask m8).zeroExtend 128) =
      if m8 != 0#8 then 0xff#128 else 0#128 := by
  unfold evalUmaxv8b
  have h := evalUmaxv8bAux_expandByteMask m8 8 (Nat.le_refl 8) false
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or] at h
  rw [h]
  have hany : (List.range 8).any m8.getLsbD = (m8 != 0#8) := by
    cases hne : (m8 != 0#8)
    · have hm0 : m8 = 0#8 := by simpa using hne
      subst hm0; rfl
    · rw [List.any_eq_true]
      exact Classical.byContradiction fun hall => by
        have h0 : m8 = 0#8 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          by_cases hbi : m8.getLsbD i = true
          · exact False.elim (hall ⟨i, List.mem_range.mpr hi, hbi⟩)
          · simp only [Bool.not_eq_true] at hbi; rw [hbi, BitVec.getLsbD_zero]
        subst h0; exact Bool.noConfusion hne
  rw [hany]

/-- `evalUmaxv8b` on an expanded 8-byte mask: bit 0 of the 32-bit `fmov w, s` result is set iff
    the 8-bit mask is nonzero. -/
theorem evalUmaxv8b_expandByteMask_bit0_iff (m8 : BitVec 8) :
    ((evalUmaxv8b ((expandByteMask m8).zeroExtend 128)).truncate 32).getLsbD 0 = true ↔
      m8 ≠ 0#8 := by
  rw [evalUmaxv8b_expandByteMask]
  cases h : (m8 != 0#8)
  · have hm0 : m8 = 0#8 := by simpa using h
    subst hm0; simp only [Bool.false_eq_true, ↓reduceIte]; decide
  · have hne : m8 ≠ 0#8 := bne_iff_ne.mp h
    simp only [↓reduceIte, hne, ne_eq, not_false_eq_true, iff_true]; rfl

/-- Zero-extended 64-bit variant matching `fmov w, s` followed by `tbnz w, #0` (`.bitOne64`). -/
theorem evalUmaxv8b_expandByteMask_zext64_bit0 (m8 : BitVec 8) :
    (((evalUmaxv8b ((expandByteMask m8).zeroExtend 128)).truncate 32).zeroExtend 64).getLsbD 0 =
      (m8 != 0#8) := by
  rw [evalUmaxv8b_expandByteMask]
  cases (m8 != 0#8) <;> rfl

/-- `signExtend32` bit 31 equals byte bit 7. -/
theorem signExtend32_getLsbD_31 (b : BitVec 8) :
    (b.signExtend 32).getLsbD 31 = b.getLsbD 7 := by
  simp only [BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last]
  rfl

/-- Sign-extended byte tested at bit 31 via 64-bit `tbz w, #31` (`.bitZero64 ... 31`) equals the
    sign bit (bit 7) of the byte. -/
theorem signExtend32_zext64_getLsbD_31 (b : BitVec 8) :
    ((b.signExtend 32).zeroExtend 64).getLsbD 31 = b.getLsbD 7 := by
  rw [BitVec.getLsbD_setWidth, decide_eq_true (by omega : 31 < 64), Bool.true_and,
    signExtend32_getLsbD_31]

/-- For an 8-bit mask `m8`, `(expandByteMask m8 &&& 0x8080808080808080#64) = 0#64 ↔ m8 = 0#8`. -/
theorem expandByteMask_and_msb_eq_zero_iff (m8 : BitVec 8) :
    (expandByteMask m8 &&& 0x8080808080808080#64) = 0#64 ↔ m8 = 0#8 := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := congrArg (fun x => x.getLsbD (i * 8 + 7)) h
    rw [BitVec.getLsbD_and, expandByteMask_getLsbD m8 (by omega : i * 8 + 7 < 64),
      msbMask64_getLsbD (by omega : i * 8 + 7 < 64), BitVec.getLsbD_zero] at hb
    have hdiv : (i * 8 + 7) / 8 = i := by omega
    have hmod : (i * 8 + 7) % 8 = 7 := by omega
    rw [hdiv, hmod, decide_eq_true rfl, Bool.and_true] at hb
    rw [BitVec.getLsbD_zero]; exact hb
  · intro h; subst h; rfl

/-- `expandByteMask m8 = 0#64 ↔ m8 = 0#8`. -/
theorem expandByteMask_eq_zero_iff (m8 : BitVec 8) :
    expandByteMask m8 = 0#64 ↔ m8 = 0#8 := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := congrArg (fun x => x.getLsbD (i * 8)) h
    rw [expandByteMask_getLsbD m8 (by omega : i * 8 < 64), BitVec.getLsbD_zero] at hb
    have hdiv : (i * 8) / 8 = i := by omega
    rw [hdiv] at hb
    rw [BitVec.getLsbD_zero]; exact hb
  · intro h; subst h; rfl

/-! ## Algebraic `rbit64` / `clz64` Bit-Scan Lemmas -/

private theorem reverseBits64_getLsbD (bv : BitVec 64) {k : Nat} (hk : k < 64) :
    (Arm64.reverseBits bv).getLsbD k = bv.getLsbD (63 - k) := by
  unfold Arm64.reverseBits
  let body : Nat → BitVec 64 → Id (ForInStep (BitVec 64)) := fun i acc =>
    if bv.getLsbD i = true then
      Pure.pure (ForInStep.yield (acc ||| (BitVec.ofNat 64 1 <<< (64 - 1 - i))))
    else
      Pure.pure (ForInStep.yield acc)
  have hforIn : ∀ (xs : List Nat) (acc : BitVec 64),
      forIn (m := Id) xs acc body =
        xs.foldl (fun a i => if bv.getLsbD i then a ||| (1#64 <<< (63 - i)) else a) acc := by
    intro xs
    induction xs with
    | nil => intro acc; rfl
    | cons x xs ih =>
      intro acc
      simp only [List.forIn_cons, List.foldl_cons, body]
      cases bv.getLsbD x <;> exact ih _
  change (forIn (m := Id) [0:64] (0 : BitVec 64) body).getLsbD k = bv.getLsbD (63 - k)
  rw [Std.Legacy.Range.forIn_eq_forIn_range', hforIn]
  have hr : List.range' [0:64].start [0:64].size [0:64].step = List.range 64 := by
    simp only [Std.Legacy.Range.size, List.range_eq_range']
  rw [hr]
  have h1bit : ∀ (c : Nat), (1#64 <<< c : BitVec 64).getLsbD k = decide (k = c) :=
    fun c => bit1_shift_getLsbD (by decide) c hk
  have hfold : ∀ n : Nat, n ≤ 64 →
      ((List.range n).foldl (fun a i =>
        if bv.getLsbD i then a ||| (1#64 <<< (63 - i)) else a) 0#64).getLsbD k =
        if 63 - k < n then bv.getLsbD (63 - k) else false := by
    intro n
    induction n with
    | zero => intro _; simp only [List.range_zero, List.foldl_nil, BitVec.getLsbD_zero,
        Nat.not_lt_zero, ↓reduceIte]
    | succ m ih =>
      intro hle
      have hm64 : m ≤ 64 := Nat.le_of_succ_le hle
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases hmeq : m = 63 - k
      · subst hmeq
        have hsub : 63 - (63 - k) = k := Nat.sub_sub_self (Nat.le_of_lt_succ hk)
        cases hb : bv.getLsbD (63 - k)
        · simp only [Bool.false_eq_true, ↓reduceIte, ih hm64, Nat.lt_irrefl, Nat.lt_succ_self]
        · simp only [↓reduceIte, BitVec.getLsbD_or, ih hm64, Nat.lt_irrefl, Bool.false_or,
            h1bit, hsub, decide_true, Nat.lt_succ_self]
      · have hne : k ≠ 63 - m := fun heq => hmeq (by rw [heq, Nat.sub_sub_self (Nat.le_of_lt_succ hle)])
        have hiff : (63 - k < m + 1) ↔ (63 - k < m) :=
          ⟨fun h => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) (Ne.symm hmeq), Nat.lt_succ_of_lt⟩
        cases bv.getLsbD m
        · simp only [Bool.false_eq_true, ↓reduceIte, ih hm64, hiff]
        · simp only [↓reduceIte, BitVec.getLsbD_or, ih hm64, h1bit, hne, decide_false,
            Bool.or_false, hiff]
  have hres := hfold 64 (Nat.le_refl 64)
  rw [ite_eq_left (Nat.lt_of_le_of_lt (Nat.sub_le 63 k) (by decide : 63 < 64))] at hres
  exact hres

private theorem countLeadingZeros64_eq {bv : BitVec 64} {c : Nat} (hc : c < 64)
    (hset : bv.getLsbD (63 - c) = true)
    (hhi : ∀ j, 63 - c < j → j < 64 → bv.getLsbD j = false) :
    Arm64.countLeadingZeros bv = c := by
  have hloop : ∀ k : Nat, 63 - c < k → k ≤ 64 → Arm64.countLeadingZeros.loop bv k = c := by
    intro k
    induction k with
    | zero => intro hlt _; exact False.elim (Nat.not_lt_zero _ hlt)
    | succ k' ih =>
      intro hlt hle
      simp only [Arm64.countLeadingZeros.loop]
      by_cases heq : k' = 63 - c
      · subst heq; rw [hset, ite_eq_left rfl]
        exact Nat.sub_sub_self (Nat.le_of_lt_succ hc)
      · have hgt : 63 - c < k' := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) (Ne.symm heq)
        rw [hhi k' hgt hle, ite_eq_right Bool.false_ne_true]
        exact ih hgt (Nat.le_of_succ_le hle)
  exact hloop 64 (Nat.lt_of_le_of_lt (Nat.sub_le 63 c) (by decide : 63 < 64)) (Nat.le_refl 64)

private theorem clz_rbit64_eq {bv : BitVec 64} {c : Nat} (hc : c < 64)
    (hset : bv.getLsbD c = true) (hlo : ∀ j < c, bv.getLsbD j = false) :
    Arm64.countLeadingZeros (Arm64.reverseBits bv) = c := by
  apply countLeadingZeros64_eq hc
  · rw [reverseBits64_getLsbD bv (Nat.lt_of_le_of_lt (Nat.sub_le 63 c) (by decide : 63 < 64)),
      Nat.sub_sub_self (Nat.le_of_lt_succ hc)]
    exact hset
  · intro j hgt hj
    rw [reverseBits64_getLsbD bv hj]
    have hadd : 63 < j + c := by
      have h := Nat.add_lt_add_right hgt c
      rwa [Nat.sub_add_cancel (Nat.le_of_lt_succ hc)] at h
    exact hlo (63 - j) (Nat.sub_lt_left_of_lt_add (Nat.le_of_lt_succ hj) hadd)

private theorem exists_lowest_set_bit8 {m8 : BitVec 8} (hne : m8 ≠ 0#8) :
    ∃ lane < 8, m8.getLsbD lane = true ∧ ∀ j < lane, m8.getLsbD j = false := by
  have go : ∀ n : Nat, n ≤ 8 → (∃ j < n, m8.getLsbD j = true) →
      ∃ lane < n, m8.getLsbD lane = true ∧ ∀ j < lane, m8.getLsbD j = false := by
    intro n
    induction n with
    | zero => intro _ ⟨j, hj, _⟩; exact False.elim (Nat.not_lt_zero j hj)
    | succ k ih =>
      intro hle ⟨j, hj, hset⟩
      by_cases hex : ∃ j' < k, m8.getLsbD j' = true
      · obtain ⟨lane, hlane, ht, hlo⟩ := ih (Nat.le_of_succ_le hle) hex
        exact ⟨lane, Nat.lt_succ_of_lt hlane, ht, hlo⟩
      · have hjk : j = k :=
          Classical.byContradiction fun hne' =>
            hex ⟨j, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hne', hset⟩
        subst hjk
        refine ⟨j, Nat.lt_succ_self j, hset, fun j' hj' => ?_⟩
        cases hb : m8.getLsbD j'
        · rfl
        · exact False.elim (hex ⟨j', hj', hb⟩)
  apply go 8 (Nat.le_refl 8)
  exact Classical.byContradiction fun hnone => by
    apply hne
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    cases hb : m8.getLsbD j
    · rw [BitVec.getLsbD_zero]
    · exact False.elim (hnone ⟨j, hj, hb⟩)

private theorem testBit_mul_two_pow_add (q m r k : Nat) (hr : r < 2 ^ m) :
    (q * 2 ^ m + r).testBit k = if k < m then r.testBit k else q.testBit (k - m) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hkm : k < m
  · rw [ite_eq_left hkm, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ m = 2 ^ k * 2 ^ (m - k) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hkm)]
    have hpow2 : 2 ^ (m - k) = 2 * 2 ^ (m - k - 1) := by
      have hsucc : m - k = (m - k - 1) + 1 := (Nat.sub_add_cancel (Nat.sub_pos_of_lt hkm)).symm
      conv => lhs; rw [hsucc]
      rw [Nat.pow_succ']
    have hdiv : (q * 2 ^ m + r) / 2 ^ k = q * 2 ^ (m - k) + r / 2 ^ k := by
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm (q * 2 ^ k) (2 ^ (m - k)),
        Nat.mul_comm q (2 ^ k), ← Nat.mul_assoc, Nat.mul_comm (2 ^ (m - k)) (2 ^ k),
        Nat.mul_assoc, Nat.mul_add_div (Nat.two_pow_pos k)]
      rw [Nat.mul_comm (2 ^ (m - k)) q]
    have hmul : q * (2 * 2 ^ (m - k - 1)) = 2 * (q * 2 ^ (m - k - 1)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm q 2, Nat.mul_assoc]
    rw [hdiv, hpow2, hmul, Nat.mul_add_mod]
  · rw [ite_eq_right hkm, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ k = 2 ^ m * 2 ^ (k - m) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.not_lt.mp hkm)]
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm q (2 ^ m),
      Nat.mul_add_div (Nat.two_pow_pos m), Nat.div_eq_of_lt hr, Nat.add_zero]

private theorem clear_lowest_bit64 {x : BitVec 64} {c : Nat} (hc : c < 64)
    (hset : x.getLsbD c = true) (hlo : ∀ j < c, x.getLsbD j = false) :
    ∀ k < 64, ((x - 1#64) &&& x).getLsbD k = if k = c then false else x.getLsbD k := by
  have hmod : x.toNat % 2 ^ c = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hi : i < c
    · rw [decide_eq_true hi, Bool.true_and]; exact hlo i hi
    · rw [decide_eq_false hi, Bool.false_and]
  have hdiv_odd : (x.toNat / 2 ^ c) % 2 = 1 := by
    have htb : x.toNat.testBit c = true := hset
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at htb
    exact htb
  have hq : x.toNat = (x.toNat / 2 ^ (c + 1)) * 2 ^ (c + 1) + 2 ^ c := by
    have h1 := Nat.div_add_mod x.toNat (2 ^ c)
    rw [hmod, Nat.add_zero] at h1
    have h2 := Nat.div_add_mod (x.toNat / 2 ^ c) 2
    rw [hdiv_odd] at h2
    have hdiv2 : x.toNat / 2 ^ c / 2 = x.toNat / 2 ^ (c + 1) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    rw [hdiv2] at h2
    have hpow : 2 ^ (c + 1) = 2 ^ c * 2 := Nat.pow_succ 2 c
    rw [hpow]
    calc x.toNat = 2 ^ c * (x.toNat / 2 ^ c) := h1.symm
      _ = 2 ^ c * (2 * (x.toNat / 2 ^ (c + 1)) + 1) := by rw [← h2]
      _ = (x.toNat / 2 ^ (c + 1)) * (2 ^ c * 2) + 2 ^ c := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (2 ^ c) (2 * _),
          Nat.mul_assoc, Nat.mul_comm (x.toNat / 2 ^ (c + 1)) (2 ^ c),
          ← Nat.mul_assoc, Nat.mul_comm (2 * 2 ^ c) _, Nat.mul_comm 2 (2 ^ c)]
  have hpow_pos : 1 ≤ 2 ^ c := Nat.one_le_two_pow
  have hpow_lt : 2 ^ c < 2 ^ (c + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self c)
  have hpow_sub_lt : 2 ^ c - 1 < 2 ^ (c + 1) := Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hpow_lt
  have hsub_toNat : (x - 1#64).toNat = (x.toNat / 2 ^ (c + 1)) * 2 ^ (c + 1) + (2 ^ c - 1) := by
    rw [BitVec.toNat_sub]
    have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
    rw [h1]
    have hxlt : x.toNat < 2 ^ 64 := x.isLt
    have hxpos : 1 ≤ x.toNat := Nat.le_trans hpow_pos (by rw [hq]; exact Nat.le_add_left _ _)
    have h1le64 : 1 ≤ 2 ^ 64 := Nat.one_le_two_pow
    rw [← Nat.sub_add_comm h1le64, Nat.add_sub_assoc hxpos, Nat.add_mod_left,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hxlt)]
    conv => lhs; rw [hq]
    rw [Nat.add_sub_assoc hpow_pos]
  intro k _hk
  rw [BitVec.getLsbD_and]
  by_cases hkc : k < c
  · rw [ite_eq_right (Nat.ne_of_lt hkc), hlo k hkc, Bool.and_false]
  · by_cases heq : k = c
    · subst heq
      rw [ite_eq_left rfl]
      have htb : (x - 1#64).getLsbD k = false := by
        change (x - 1#64).toNat.testBit k = false
        rw [hsub_toNat, testBit_mul_two_pow_add _ _ _ _ hpow_sub_lt,
          ite_eq_left (Nat.lt_succ_self k), Nat.testBit_two_pow_sub_one,
          decide_eq_false (Nat.lt_irrefl k)]
      rw [htb, Bool.false_and]
    · rw [ite_eq_right heq]
      have hgt : ¬ (k < c + 1) :=
        Nat.not_lt.mpr (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.not_lt.mp hkc) (Ne.symm heq)))
      have hsame : (x - 1#64).getLsbD k = x.getLsbD k := by
        change (x - 1#64).toNat.testBit k = x.toNat.testBit k
        rw [hsub_toNat, testBit_mul_two_pow_add _ _ _ _ hpow_sub_lt, ite_eq_right hgt]
        conv => rhs; rw [hq]
        rw [testBit_mul_two_pow_add _ _ _ _ hpow_lt, ite_eq_right hgt]
      rw [hsame, Bool.and_self]

/-- Lowest set lane index `(BitVec.ofNat 64 (clz (rbit mask)) >>> 3).toNat` for a non-zero
    full 8-byte mask (`expandByteMask m8`): returns the smallest `lane < 8` with
    `m8.getLsbD lane = true`. -/
theorem rbit_clz_lsr3_expandByteMask_spec (m8 : BitVec 8) (hne : m8 ≠ 0#8) :
    let lane := (BitVec.ofNat 64 (Arm64.countLeadingZeros (Arm64.reverseBits (expandByteMask m8))) >>> 3).toNat
    lane < 8 ∧ m8.getLsbD lane = true ∧ ∀ j < lane, m8.getLsbD j = false := by
  obtain ⟨l, hl, hset, hlo⟩ := exists_lowest_set_bit8 hne
  have hl8 : l * 8 < 64 := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hl (by decide)) (Nat.le_refl 64)
  have hclz : Arm64.countLeadingZeros (Arm64.reverseBits (expandByteMask m8)) = l * 8 := by
    apply clz_rbit64_eq hl8
    · rw [expandByteMask_getLsbD m8 hl8, Nat.mul_div_cancel l (by decide)]
      exact hset
    · intro j hj
      rw [expandByteMask_getLsbD m8 (Nat.lt_trans hj hl8)]
      exact hlo (j / 8) (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hj))
  have hlane : (BitVec.ofNat 64 (Arm64.countLeadingZeros (Arm64.reverseBits (expandByteMask m8))) >>> 3).toNat = l := by
    rw [hclz, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans hl8 (by decide : 64 < 2 ^ 64)), Nat.shiftRight_eq_div_pow]
    exact Nat.mul_div_cancel l (by decide : 0 < 2 ^ 3)
  dsimp only
  rw [hlane]
  exact ⟨hl, hset, hlo⟩

/-- Same lowest-set-lane specification for an MSB-filtered 8-byte match mask
    `mask = expandByteMask m8 &&& 0x8080808080808080#64`, plus clearing the lowest set bit
    `((mask - 1#64) &&& mask)` clears exactly bit `lane` of `m8`. -/
theorem rbit_clz_lsr3_msbMask_spec (m8 : BitVec 8) (hne : m8 ≠ 0#8) :
    let mask := expandByteMask m8 &&& 0x8080808080808080#64
    let lane := (BitVec.ofNat 64 (Arm64.countLeadingZeros (Arm64.reverseBits mask)) >>> 3).toNat
    lane < 8 ∧ m8.getLsbD lane = true ∧
      (∀ j < lane, m8.getLsbD j = false) ∧
      ((mask - 1#64) &&& mask) =
        expandByteMask (m8 &&& ~~~(1#8 <<< lane)) &&& 0x8080808080808080#64 := by
  obtain ⟨l, hl, hset, hlo⟩ := exists_lowest_set_bit8 hne
  let mask := expandByteMask m8 &&& 0x8080808080808080#64
  have hl64 : l * 8 + 7 < 64 := mul_add_lt_mul hl (by decide : 7 < 8)
  have hmask_set : mask.getLsbD (l * 8 + 7) = true := by
    rw [BitVec.getLsbD_and, expandByteMask_getLsbD m8 hl64, msbMask64_getLsbD hl64,
      mul_add_div_eq (by decide) (by decide), mul_add_mod_eq (by decide), hset]; rfl
  have hmask_lo : ∀ j < l * 8 + 7, mask.getLsbD j = false := by
    intro j hj
    have hj64 : j < 64 := Nat.lt_trans hj hl64
    rw [BitVec.getLsbD_and, expandByteMask_getLsbD m8 hj64, msbMask64_getLsbD hj64]
    by_cases hq : j / 8 < l
    · rw [hlo (j / 8) hq, Bool.false_and]
    · have hmod : j % 8 ≠ 7 := fun hm => by
        have hdm := Nat.div_add_mod j 8
        have hle : l * 8 ≤ 8 * (j / 8) := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left 8 (Nat.not_lt.mp hq)
        exact Nat.not_le.mpr hj (by rw [← hdm, hm]; exact Nat.add_le_add_right hle 7)
      rw [decide_eq_false hmod, Bool.and_false]
  have hclz : Arm64.countLeadingZeros (Arm64.reverseBits mask) = l * 8 + 7 :=
    clz_rbit64_eq hl64 hmask_set hmask_lo
  have hlane : (BitVec.ofNat 64 (Arm64.countLeadingZeros (Arm64.reverseBits mask)) >>> 3).toNat = l := by
    rw [hclz, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans hl64 (by decide : 64 < 2 ^ 64)), Nat.shiftRight_eq_div_pow]
    exact mul_add_div_eq (by decide : 0 < 8) (by decide : 7 < 8)
  dsimp only
  change _ ∧ _ ∧ _ ∧ _
  rw [show (BitVec.ofNat 64 (Arm64.countLeadingZeros (Arm64.reverseBits mask)) >>> 3).toNat = l from hlane]
  refine ⟨hl, hset, hlo, ?_⟩
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hq8 : k / 8 < 8 := Nat.div_lt_of_lt_mul hk
  rw [clear_lowest_bit64 hl64 hmask_set hmask_lo k hk]
  simp only [mask, BitVec.getLsbD_and, expandByteMask_getLsbD _ hk, msbMask64_getLsbD hk,
    BitVec.getLsbD_not, bit1_shift_getLsbD (by decide : 1 < 8) l hq8]
  by_cases hmod : k % 8 = 7
  · rw [decide_eq_true hmod, Bool.and_true]
    by_cases hkeq : k = l * 8 + 7
    · subst hkeq
      rw [ite_eq_left rfl, mul_add_div_eq (by decide) (by decide), decide_eq_true rfl,
        Bool.not_true, Bool.and_false, Bool.and_false, Bool.false_and]
    · have hqne : k / 8 ≠ l := fun hq => hkeq (by
        have := Nat.div_add_mod k 8; rw [hq, hmod, Nat.mul_comm] at this; exact this.symm)
      rw [ite_eq_right hkeq, decide_eq_true hq8, Bool.true_and, decide_eq_false hqne, Bool.not_false,
        Bool.and_true, Bool.and_true]
  · have hkeq : k ≠ l * 8 + 7 := fun h => hmod (by rw [h, mul_add_mod_eq (by decide)])
    rw [ite_eq_right hkeq, decide_eq_false hmod, Bool.and_false, Bool.and_false]

/-! ## Generic 8-Byte NEON Lane Comparisons (`evalCmeq8b`, `evalCmltZero8b`) -/

private theorem mask0xff128_getLsbD {j : Nat} (_hj : j < 128) :
    (0xff#128 : BitVec 128).getLsbD j = decide (j < 8) :=
  bitMask_getLsbD (n := 128) (w := 8) (by omega) j

private theorem byteLane64_eq_mask_128 (w : BitVec 64) {i : Nat} (hi : i < 8) :
    ((w.zeroExtend 128 >>> (i * 8)) &&& 0xff#128) = (byteLane64 w i).zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  unfold byteLane64
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
    mask0xff128_getLsbD hj]
  by_cases hj8 : j < 8
  · have hlt : i * 8 + j < 64 := by omega
    have hlt128 : i * 8 + j < 128 := by omega
    simp [hj, hj8, hlt, hlt128]
  · simp [hj8]

private theorem evalDup8bAux_getLsbD (n : Nat) (b : BitVec 8) (acc : BitVec 128)
    {k : Nat} (hk : k < 128) :
    (evalDup8bAux n (b.zeroExtend 128) acc).getLsbD k =
      (acc.getLsbD k || (decide (k / 8 < n) && b.getLsbD (k % 8))) := by
  induction n generalizing acc with
  | zero =>
    simp only [evalDup8bAux, Nat.not_lt_zero, decide_false, Bool.false_and, Bool.or_false]
  | succ m ih =>
    simp only [evalDup8bAux]
    rw [ih, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      decide_eq_true hk, Bool.true_and]
    by_cases hq : k / 8 = m
    · have hge : ¬ (k < m * 8) := not_lt_mul_of_div_eq hq
      have hsub : k - m * 8 = k % 8 := sub_mul_eq_mod hq
      have hsub128 : k % 8 < 128 := Nat.lt_trans (Nat.mod_lt k (by decide)) (by decide)
      have hltm : ¬ (k / 8 < m) := by rw [hq]; exact Nat.lt_irrefl m
      have hltm1 : k / 8 < m + 1 := by rw [hq]; exact Nat.lt_succ_self m
      simp only [hge, decide_false, Bool.not_false, hsub, hsub128, decide_true,
        hltm, Bool.false_and, Bool.or_false, hltm1, Bool.true_and]
    · have hterm : (!decide (k < m * 8) && (decide (k - m * 8 < 128) && b.getLsbD (k - m * 8))) = false := by
        by_cases hlt : k < m * 8
        · rw [decide_eq_true hlt, Bool.not_true, Bool.false_and]
        · have hge8 : 8 ≤ k - m * 8 := Nat.not_lt.mp (not_sub_lt_of_div_ne hlt hq (by decide))
          rw [decide_eq_false hlt, Bool.not_false, Bool.true_and,
            BitVec.getLsbD_of_ge b _ hge8, Bool.and_false]
      have hiff : (k / 8 < m + 1) ↔ (k / 8 < m) :=
        ⟨fun h => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hq, Nat.lt_succ_of_lt⟩
      simp only [hterm, Bool.or_false, hiff]

private theorem evalDup8b_lane (b32 : BitVec 32) {i : Nat} (hi : i < 8) :
    ((evalDup8b b32 >>> (i * 8)) &&& 0xff#128) = (b32.truncate 8).zeroExtend 128 := by
  unfold evalDup8b
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
    mask0xff128_getLsbD hj, decide_eq_true hj, Bool.true_and]
  by_cases hj8 : j < 8
  · have h128 : i * 8 + j < 128 := Nat.lt_trans (mul_add_lt_mul hi hj8) (by decide)
    rw [evalDup8bAux_getLsbD 8 (b32.truncate 8) 0#128 h128, BitVec.getLsbD_zero, Bool.false_or,
      mul_add_div_eq (by decide) hj8, mul_add_mod_eq hj8,
      decide_eq_true hi, decide_eq_true hj8, Bool.true_and, Bool.and_true]
  · rw [decide_eq_false hj8, Bool.and_false, BitVec.getLsbD_of_ge (b32.truncate 8) j (Nat.not_lt.mp hj8)]

private theorem zipSimdLanes_false_8_unroll (vn vm : BitVec 128)
    (f : BitVec 128 → BitVec 128 → BitVec 128) :
    Arm64.zipSimdLanes false 8 vn vm f =
      let lane (i : Nat) : BitVec 128 :=
        ((f ((vn >>> (i * 8)) &&& 0xff#128) ((vm >>> (i * 8)) &&& 0xff#128)) &&& 0xff#128) <<< (i * 8)
      lane 0 ||| lane 1 ||| lane 2 ||| lane 3 ||| lane 4 ||| lane 5 ||| lane 6 ||| lane 7 := by
  unfold Arm64.zipSimdLanes
  simp only [Bool.false_eq_true, ↓reduceIte]
  let mask : BitVec 128 := (1#128 <<< 8) - 1#128
  have hmask : mask = 0xff#128 := by decide
  let step (i : Nat) (acc : BitVec 128) : BitVec 128 :=
    acc ||| (((f ((vn >>> (i * 8)) &&& mask) ((vm >>> (i * 8)) &&& mask)) &&& mask) <<< (i * 8))
  let body : Nat → BitVec 128 → Id (ForInStep (BitVec 128)) :=
    fun i acc => Pure.pure (ForInStep.yield (step i acc))
  have hstep : ∀ (i : Nat) (is : List Nat) (acc : BitVec 128),
      forIn (m := Id) (i :: is) acc body = forIn (m := Id) is (step i acc) body := by
    intro i is acc; simp [body]
  change Id.run (forIn (m := Id) [0:8] 0#128 body) = _
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  change forIn (m := Id) [0, 1, 2, 3, 4, 5, 6, 7] 0#128 body = _
  rw [hstep, hstep, hstep, hstep, hstep, hstep, hstep, hstep]
  change step 7 (step 6 (step 5 (step 4 (step 3 (step 2 (step 1 (step 0 0#128))))))) = _
  simp only [step, hmask, BitVec.zero_or]

private theorem mapSimdLanes_false_8_unroll (vn : BitVec 128)
    (f : BitVec 128 → BitVec 128) :
    Arm64.mapSimdLanes false 8 vn f =
      let lane (i : Nat) : BitVec 128 :=
        ((f ((vn >>> (i * 8)) &&& 0xff#128)) &&& 0xff#128) <<< (i * 8)
      lane 0 ||| lane 1 ||| lane 2 ||| lane 3 ||| lane 4 ||| lane 5 ||| lane 6 ||| lane 7 := by
  unfold Arm64.mapSimdLanes
  simp only [Bool.false_eq_true, ↓reduceIte]
  let mask : BitVec 128 := (1#128 <<< 8) - 1#128
  have hmask : mask = 0xff#128 := by decide
  let step (i : Nat) (acc : BitVec 128) : BitVec 128 :=
    acc ||| (((f ((vn >>> (i * 8)) &&& mask)) &&& mask) <<< (i * 8))
  let body : Nat → BitVec 128 → Id (ForInStep (BitVec 128)) :=
    fun i acc => Pure.pure (ForInStep.yield (step i acc))
  have hstep : ∀ (i : Nat) (is : List Nat) (acc : BitVec 128),
      forIn (m := Id) (i :: is) acc body = forIn (m := Id) is (step i acc) body := by
    intro i is acc; simp [body]
  change Id.run (forIn (m := Id) [0:8] 0#128 body) = _
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  change forIn (m := Id) [0, 1, 2, 3, 4, 5, 6, 7] 0#128 body = _
  rw [hstep, hstep, hstep, hstep, hstep, hstep, hstep, hstep]
  change step 7 (step 6 (step 5 (step 4 (step 3 (step 2 (step 1 (step 0 0#128))))))) = _
  simp only [step, hmask, BitVec.zero_or]

private theorem expandByteMask_packMask8_zext128 (p : Nat → Bool) :
    (expandByteMask (packMask8 p)).zeroExtend 128 =
      ((if p 0 then 0xff#128 else 0#128) <<< 0) |||
      ((if p 1 then 0xff#128 else 0#128) <<< 8) |||
      ((if p 2 then 0xff#128 else 0#128) <<< 16) |||
      ((if p 3 then 0xff#128 else 0#128) <<< 24) |||
      ((if p 4 then 0xff#128 else 0#128) <<< 32) |||
      ((if p 5 then 0xff#128 else 0#128) <<< 40) |||
      ((if p 6 then 0xff#128 else 0#128) <<< 48) |||
      ((if p 7 then 0xff#128 else 0#128) <<< 56) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hterm : ∀ (b : Bool) (i : Nat),
      ((if b then 0xff#128 else 0#128) <<< (i * 8)).getLsbD k =
        (b && decide (k / 8 = i)) := by
    intro b i; cases b
    · rw [ite_eq_right Bool.false_ne_true, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero,
        Bool.and_false, Bool.false_and]
    · rw [ite_eq_left rfl, ff_shift_getLsbD (by decide) i hk, Bool.true_and]
  rw [BitVec.getLsbD_setWidth, decide_eq_true hk, Bool.true_and]
  simp only [BitVec.getLsbD_or,
    hterm (p 0) 0, hterm (p 1) 1, hterm (p 2) 2, hterm (p 3) 3,
    hterm (p 4) 4, hterm (p 5) 5, hterm (p 6) 6, hterm (p 7) 7]
  by_cases hk64 : k < 64
  · have hq : k / 8 < 8 := Nat.div_lt_of_lt_mul hk64
    rw [expandByteMask_getLsbD _ hk64, packMask8_getLsbD p hq]
    rcases lt8_cases hq with h | h | h | h | h | h | h | h <;>
      simp only [h, Nat.reduceEqDiff, decide_false, decide_true,
        Bool.and_false, Bool.and_true, Bool.or_false, Bool.false_or]
  · have hge64 : 64 ≤ k := Nat.not_lt.mp hk64
    have hge8 : 8 ≤ k / 8 := Nat.div_le_div_right (c := 8) hge64
    have hne : ∀ i < 8, k / 8 ≠ i := fun i hi => Nat.ne_of_gt (Nat.lt_of_lt_of_le hi hge8)
    rw [BitVec.getLsbD_of_ge _ k hge64]
    simp only [hne 0 (by decide), hne 1 (by decide), hne 2 (by decide), hne 3 (by decide),
      hne 4 (by decide), hne 5 (by decide), hne 6 (by decide), hne 7 (by decide),
      decide_false, Bool.and_false, Bool.or_false]

private theorem zext128_beq_iff (a b : BitVec 8) :
    (a.zeroExtend 128 == b.zeroExtend 128) = (a == b) := by
  by_cases h : a = b
  · subst h; rw [beq_self_eq_true, beq_self_eq_true]
  · have hne : a.zeroExtend 128 ≠ b.zeroExtend 128 := by
      intro heq; apply h; apply BitVec.eq_of_toNat_eq
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_setWidth] at this
      have ha : a.toNat < 2 ^ 128 := Nat.lt_trans a.isLt (by decide)
      have hb : b.toNat < 2 ^ 128 := Nat.lt_trans b.isLt (by decide)
      rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr hne]

private theorem ite_ff_and_ff (b : Bool) :
    ((if b then 0xff#128 else 0#128) &&& 0xff#128) = (if b then 0xff#128 else 0#128) := by
  cases b
  · rw [ite_eq_right Bool.false_ne_true, BitVec.zero_and]
  · rw [ite_eq_left rfl, BitVec.and_self]

/-- `CMEQ Vd.8B, Vn.8B, DUP(b32)` produces the expanded byte mask of lanes matching `b32.truncate 8`. -/
theorem evalCmeq8b_dup8b_eq (w : BitVec 64) (b32 : BitVec 32) :
    evalCmeq8b (w.zeroExtend 128) (evalDup8b b32) =
      (expandByteMask (packMask8 (fun i => byteLane64 w i == b32.truncate 8))).zeroExtend 128 := by
  unfold evalCmeq8b
  rw [zipSimdLanes_false_8_unroll, expandByteMask_packMask8_zext128]
  simp only [byteLane64_eq_mask_128 w (by decide : 0 < 8),
    byteLane64_eq_mask_128 w (by decide : 1 < 8), byteLane64_eq_mask_128 w (by decide : 2 < 8),
    byteLane64_eq_mask_128 w (by decide : 3 < 8), byteLane64_eq_mask_128 w (by decide : 4 < 8),
    byteLane64_eq_mask_128 w (by decide : 5 < 8), byteLane64_eq_mask_128 w (by decide : 6 < 8),
    byteLane64_eq_mask_128 w (by decide : 7 < 8),
    evalDup8b_lane b32 (by decide : 0 < 8), evalDup8b_lane b32 (by decide : 1 < 8),
    evalDup8b_lane b32 (by decide : 2 < 8), evalDup8b_lane b32 (by decide : 3 < 8),
    evalDup8b_lane b32 (by decide : 4 < 8), evalDup8b_lane b32 (by decide : 5 < 8),
    evalDup8b_lane b32 (by decide : 6 < 8), evalDup8b_lane b32 (by decide : 7 < 8),
    zext128_beq_iff, ite_ff_and_ff]

/-- `CMEQ Vd.8B, Vn.8B, 0xff..ff` produces the expanded byte mask of `0xff` lanes. -/
theorem evalCmeq8b_allFF_eq (w : BitVec 64) :
    evalCmeq8b (w.zeroExtend 128) 0xffffffffffffffffffffffffffffffff#128 =
      (expandByteMask (packMask8 (fun i => byteLane64 w i == 0xff#8))).zeroExtend 128 := by
  have hall : ∀ i : Fin 8,
      ((0xffffffffffffffffffffffffffffffff#128 : BitVec 128) >>> (i.val * 8)) &&& 0xff#128 =
        (0xff#8).zeroExtend 128 := by decide
  unfold evalCmeq8b
  rw [zipSimdLanes_false_8_unroll, expandByteMask_packMask8_zext128]
  simp only [byteLane64_eq_mask_128 w (by decide : 0 < 8),
    byteLane64_eq_mask_128 w (by decide : 1 < 8), byteLane64_eq_mask_128 w (by decide : 2 < 8),
    byteLane64_eq_mask_128 w (by decide : 3 < 8), byteLane64_eq_mask_128 w (by decide : 4 < 8),
    byteLane64_eq_mask_128 w (by decide : 5 < 8), byteLane64_eq_mask_128 w (by decide : 6 < 8),
    byteLane64_eq_mask_128 w (by decide : 7 < 8),
    hall ⟨0, by decide⟩, hall ⟨1, by decide⟩, hall ⟨2, by decide⟩, hall ⟨3, by decide⟩,
    hall ⟨4, by decide⟩, hall ⟨5, by decide⟩, hall ⟨6, by decide⟩, hall ⟨7, by decide⟩,
    zext128_beq_iff, ite_ff_and_ff]

/-- `CMLT Vd.8B, Vn.8B, #0` produces the expanded byte mask of negative (MSB-set) byte lanes. -/
theorem evalCmltZero8b_eq (w : BitVec 64) :
    evalCmltZero8b (w.zeroExtend 128) =
      (expandByteMask (packMask8 (fun i => (byteLane64 w i).getLsbD 7))).zeroExtend 128 := by
  have hbit7 : ∀ b : BitVec 8, (b.zeroExtend 128).getLsbD 7 = b.getLsbD 7 := fun b => by
    rw [BitVec.getLsbD_setWidth, decide_eq_true (by decide), Bool.true_and]
  unfold evalCmltZero8b
  rw [mapSimdLanes_false_8_unroll, expandByteMask_packMask8_zext128]
  simp only [byteLane64_eq_mask_128 w (by decide : 0 < 8),
    byteLane64_eq_mask_128 w (by decide : 1 < 8), byteLane64_eq_mask_128 w (by decide : 2 < 8),
    byteLane64_eq_mask_128 w (by decide : 3 < 8), byteLane64_eq_mask_128 w (by decide : 4 < 8),
    byteLane64_eq_mask_128 w (by decide : 5 < 8), byteLane64_eq_mask_128 w (by decide : 6 < 8),
    byteLane64_eq_mask_128 w (by decide : 7 < 8),
    hbit7, ite_ff_and_ff]

/-! ## 128-Bit NEON Lane Extraction, `getSimdLane` / `setSimdLane`, & Zipper/Mapper Bridges -/

private theorem laneMask_getLsbD {w : Nat} (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) (m : Nat) :
    (((1#128 <<< w) - 1#128 : BitVec 128)).getLsbD m = decide (m < w) :=
  bitMask_getLsbD (n := 128) (by rcases hw with rfl | rfl | rfl | rfl <;> omega) m

private theorem zext128_and_laneMask {w : Nat} (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64)
    (x : BitVec w) :
    x.zeroExtend 128 &&& ((1#128 <<< w) - 1#128) = x.zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_and, laneMask_getLsbD hw j, BitVec.getLsbD_setWidth]
  by_cases h : j < w
  · simp [hj, h]
  · simp [hj, h, BitVec.getLsbD_of_ge x j (by omega)]

private theorem truncate_and_laneMask {w : Nat} (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64)
    (x : BitVec 128) :
    (x &&& ((1#128 <<< w) - 1#128)).setWidth w = x.setWidth w := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, laneMask_getLsbD hw j, BitVec.getLsbD_setWidth]
  simp [hj]

private theorem setWidth_zeroExtend128_eq {w : Nat} (hw : w ≤ 128) (x : BitVec w) :
    (x.zeroExtend 128).setWidth w = x := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have hj128 : j < 128 := Nat.lt_of_lt_of_le hj hw
  simp [hj, hj128]

/-- `getSimdLane` at width `8` equals zero-extended `AtomSep.Pure.lane8`. -/
theorem getSimdLane_8_eq_lane8 (v : BitVec 128) (i : Nat) :
    getSimdLane v 8 i = (AtomSep.Pure.lane8 v i).zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  unfold getSimdLane AtomSep.Pure.lane8
  rw [BitVec.getLsbD_and, laneMask_getLsbD (Or.inl rfl) j]
  by_cases h8 : j < 8 <;> simp [hj, h8]

/-- `getSimdLane` at width `16` equals zero-extended `AtomSep.Pure.lane16`. -/
theorem getSimdLane_16_eq_lane16 (v : BitVec 128) (i : Nat) :
    getSimdLane v 16 i = (AtomSep.Pure.lane16 v i).zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  unfold getSimdLane AtomSep.Pure.lane16
  rw [BitVec.getLsbD_and, laneMask_getLsbD (Or.inr (Or.inl rfl)) j]
  by_cases h16 : j < 16 <;> simp [hj, h16]

/-- `getSimdLane` at width `32` equals zero-extended `AtomSep.Pure.lane32`. -/
theorem getSimdLane_32_eq_lane32 (v : BitVec 128) (i : Nat) :
    getSimdLane v 32 i = (AtomSep.Pure.lane32 v i).zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  unfold getSimdLane AtomSep.Pure.lane32
  rw [BitVec.getLsbD_and, laneMask_getLsbD (Or.inr (Or.inr (Or.inl rfl))) j]
  by_cases h32 : j < 32 <;> simp [hj, h32]

/-- `getSimdLane` at width `64` equals zero-extended `AtomSep.Pure.lane64`. -/
theorem getSimdLane_64_eq_lane64 (v : BitVec 128) (i : Nat) :
    getSimdLane v 64 i = (AtomSep.Pure.lane64 v i).zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  unfold getSimdLane AtomSep.Pure.lane64
  rw [BitVec.getLsbD_and, laneMask_getLsbD (Or.inr (Or.inr (Or.inr rfl))) j]
  by_cases h64 : j < 64 <;> simp [hj, h64]

/-- `getSimdLane` at standard NEON element width `w ∈ {8, 16, 32, 64}` equals zero-extended `extractLsb'`. -/
theorem getSimdLane_eq_extractLsb'_zext {w : Nat} (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64)
    (v : BitVec 128) (i : Nat) :
    getSimdLane v w i = (v.extractLsb' (i * w) w).zeroExtend 128 := by
  rcases hw with rfl | rfl | rfl | rfl
  · rw [getSimdLane_8_eq_lane8, AtomSep.Pure.lane8_eq_extractLsb']
  · rw [getSimdLane_16_eq_lane16, AtomSep.Pure.lane16_eq_extractLsb']
  · rw [getSimdLane_32_eq_lane32, AtomSep.Pure.lane32_eq_extractLsb']
  · rw [getSimdLane_64_eq_lane64, AtomSep.Pure.lane64_eq_extractLsb']

/-- Truncating `getSimdLane v w i` to `w` bits yields `v.extractLsb' (i * w) w`. -/
theorem truncate_getSimdLane_eq_extractLsb' {w : Nat} (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64)
    (v : BitVec 128) (i : Nat) :
    (getSimdLane v w i).truncate w = v.extractLsb' (i * w) w := by
  rw [getSimdLane_eq_extractLsb'_zext hw]
  exact setWidth_zeroExtend128_eq (by rcases hw with rfl | rfl | rfl | rfl <;> omega) _

/-- `getSimdLane` of `0#128` is `0#128`. -/
@[simp] theorem getSimdLane_zero (esize idx : Nat) :
    getSimdLane 0#128 esize idx = 0#128 := by
  simp [getSimdLane]

/-- `getSimdLane` / `setSimdLane` same-lane round-trip (`esize ∈ {8, 16, 32, 64}`). -/
theorem getSimdLane_setSimdLane_same {esize i : Nat}
    (hes : esize = 8 ∨ esize = 16 ∨ esize = 32 ∨ esize = 64)
    (hi : (i + 1) * esize ≤ 128) (v elem : BitVec 128) :
    getSimdLane (setSimdLane v esize i elem) esize i = elem &&& ((1#128 <<< esize) - 1#128) := by
  have hi' : i * esize + esize ≤ 128 := by rw [← Nat.succ_mul]; exact hi
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  unfold getSimdLane setSimdLane
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and, laneMask_getLsbD hes k]
  by_cases hk_lt : k < esize
  · have hbit : i * esize + k < 128 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk_lt (i * esize)) hi'
    have hge : ¬ (i * esize + k < i * esize) := Nat.not_lt.mpr (Nat.le_add_right _ _)
    have hsub : i * esize + k - i * esize = k := Nat.add_sub_cancel_left _ _
    simp only [hk_lt, decide_true, Bool.and_true, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
      BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, hbit, Bool.true_and,
      hge, hsub, laneMask_getLsbD hes k, decide_false, Bool.not_false, Bool.not_true,
      Bool.and_false, Bool.false_or]
  · rw [decide_eq_false hk_lt, Bool.and_false, Bool.and_false]

/-- `getSimdLane` / `setSimdLane` different-lane preservation (`i ≠ j`, `esize ∈ {8, 16, 32, 64}`). -/
theorem getSimdLane_setSimdLane_ne {esize i j : Nat}
    (hes : esize = 8 ∨ esize = 16 ∨ esize = 32 ∨ esize = 64)
    (hij : i ≠ j) (hi : (i + 1) * esize ≤ 128) (hj : (j + 1) * esize ≤ 128) (v elem : BitVec 128) :
    getSimdLane (setSimdLane v esize i elem) esize j = getSimdLane v esize j := by
  let _ := hi
  have hj' : j * esize + esize ≤ 128 := by rw [← Nat.succ_mul]; exact hj
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  unfold getSimdLane setSimdLane
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and, laneMask_getLsbD hes k]
  by_cases hk_lt : k < esize
  · have hbit : j * esize + k < 128 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk_lt (j * esize)) hj'
    have hmask0 : ((((1#128 <<< esize) - 1#128 : BitVec 128) <<< (i * esize))).getLsbD (j * esize + k) = false := by
      rw [BitVec.getLsbD_shiftLeft]
      by_cases hlt : j < i
      · have hle : j * esize + esize ≤ i * esize := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right esize hlt
        have hlt' : j * esize + k < i * esize :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk_lt (j * esize)) hle
        rw [decide_eq_true hbit, decide_eq_true hlt', Bool.true_and, Bool.not_true, Bool.false_and]
      · have hgt : i < j := Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) hij
        have hle1 : i * esize + esize ≤ j * esize := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right esize hgt
        have hle2 : i * esize + esize ≤ j * esize + k := Nat.le_trans hle1 (Nat.le_add_right _ _)
        have hge : ¬ (j * esize + k < i * esize) :=
          Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right _ _) hle2)
        have hsub : ¬ (j * esize + k - i * esize < esize) :=
          Nat.not_lt.mpr (Nat.le_sub_of_add_le' hle2)
        rw [decide_eq_true hbit, decide_eq_false hge, laneMask_getLsbD hes, decide_eq_false hsub,
          Bool.true_and, Bool.not_false, Bool.true_and]
    simp only [hk_lt, decide_true, Bool.and_true, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
      BitVec.getLsbD_and, BitVec.getLsbD_not, hbit, hmask0, Bool.not_false, Bool.and_false,
      Bool.or_false]
  · rw [decide_eq_false hk_lt, Bool.and_false, Bool.and_false]

private theorem lane_setSimdLane_generic {w : Nat}
    (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) (hw128 : w ≤ 128)
    (L : BitVec 128 → Nat → BitVec w)
    (hgetL : ∀ v idx, getSimdLane v w idx = (L v idx).zeroExtend 128)
    (v elem : BitVec 128) {i j : Nat} (hi : (i + 1) * w ≤ 128) (hj : (j + 1) * w ≤ 128) :
    L (setSimdLane v w i elem) j = if j = i then elem.truncate w else L v j := by
  have hget : getSimdLane (setSimdLane v w i elem) w j =
      if j = i then elem &&& ((1#128 <<< w) - 1#128) else getSimdLane v w j := by
    by_cases hji : j = i
    · subst hji; rw [ite_eq_left rfl]; exact getSimdLane_setSimdLane_same hw hi v elem
    · rw [ite_eq_right hji]; exact getSimdLane_setSimdLane_ne hw (Ne.symm hji) hi hj v elem
  have htr := congrArg (fun x : BitVec 128 => x.setWidth w) hget
  rw [hgetL, setWidth_zeroExtend128_eq hw128] at htr
  by_cases hji : j = i
  · rw [ite_eq_left hji] at htr ⊢
    rw [htr, truncate_and_laneMask hw]
  · rw [ite_eq_right hji] at htr ⊢
    rw [htr, hgetL, setWidth_zeroExtend128_eq hw128]

/-- `lane8` extraction from `setSimdLane` at width `8`. -/
@[simp] theorem lane8_setSimdLane (v elem : BitVec 128) {i j : Nat} (hi : i < 16) (hj : j < 16) :
    AtomSep.Pure.lane8 (setSimdLane v 8 i elem) j =
      if j = i then elem.truncate 8 else AtomSep.Pure.lane8 v j :=
  lane_setSimdLane_generic (Or.inl rfl) (by decide) AtomSep.Pure.lane8
    (fun v idx => getSimdLane_8_eq_lane8 v idx) v elem
    (Nat.mul_le_mul_right 8 hi) (Nat.mul_le_mul_right 8 hj)

/-- `lane16` extraction from `setSimdLane` at width `16`. -/
@[simp] theorem lane16_setSimdLane (v elem : BitVec 128) {i j : Nat} (hi : i < 8) (hj : j < 8) :
    AtomSep.Pure.lane16 (setSimdLane v 16 i elem) j =
      if j = i then elem.truncate 16 else AtomSep.Pure.lane16 v j :=
  lane_setSimdLane_generic (Or.inr (Or.inl rfl)) (by decide) AtomSep.Pure.lane16
    (fun v idx => getSimdLane_16_eq_lane16 v idx) v elem
    (Nat.mul_le_mul_right 16 hi) (Nat.mul_le_mul_right 16 hj)

/-- `lane32` extraction from `setSimdLane` at width `32`. -/
@[simp] theorem lane32_setSimdLane (v elem : BitVec 128) {i j : Nat} (hi : i < 4) (hj : j < 4) :
    AtomSep.Pure.lane32 (setSimdLane v 32 i elem) j =
      if j = i then elem.truncate 32 else AtomSep.Pure.lane32 v j :=
  lane_setSimdLane_generic (Or.inr (Or.inr (Or.inl rfl))) (by decide) AtomSep.Pure.lane32
    (fun v idx => getSimdLane_32_eq_lane32 v idx) v elem
    (Nat.mul_le_mul_right 32 hi) (Nat.mul_le_mul_right 32 hj)

/-- `lane64` extraction from `setSimdLane` at width `64`. -/
@[simp] theorem lane64_setSimdLane (v elem : BitVec 128) {i j : Nat} (hi : i < 2) (hj : j < 2) :
    AtomSep.Pure.lane64 (setSimdLane v 64 i elem) j =
      if j = i then elem.truncate 64 else AtomSep.Pure.lane64 v j :=
  lane_setSimdLane_generic (Or.inr (Or.inr (Or.inr rfl))) (by decide) AtomSep.Pure.lane64
    (fun v idx => getSimdLane_64_eq_lane64 v idx) v elem
    (Nat.mul_le_mul_right 64 hi) (Nat.mul_le_mul_right 64 hj)

/-- Writing a lane back with its existing `getSimdLane` value leaves the vector unchanged. -/
theorem setSimdLane_getSimdLane {esize i : Nat}
    (hes : esize = 8 ∨ esize = 16 ∨ esize = 32 ∨ esize = 64)
    (hi : (i + 1) * esize ≤ 128) (v : BitVec 128) :
    setSimdLane v esize i (getSimdLane v esize i) = v := by
  rcases hes with rfl | rfl | rfl | rfl
  · apply AtomSep.Pure.eq_of_lane8_eq; intro j hj
    rw [lane8_setSimdLane v _ (Nat.le_of_mul_le_mul_right hi (by decide)) hj]
    by_cases hji : j = i
    · subst hji; rw [ite_eq_left rfl, getSimdLane_8_eq_lane8]; exact setWidth_zeroExtend128_eq (by decide) _
    · rw [ite_eq_right hji]
  · apply AtomSep.Pure.eq_of_lane16_eq; intro j hj
    rw [lane16_setSimdLane v _ (Nat.le_of_mul_le_mul_right hi (by decide)) hj]
    by_cases hji : j = i
    · subst hji; rw [ite_eq_left rfl, getSimdLane_16_eq_lane16]; exact setWidth_zeroExtend128_eq (by decide) _
    · rw [ite_eq_right hji]
  · apply AtomSep.Pure.eq_of_lane32_eq; intro j hj
    rw [lane32_setSimdLane v _ (Nat.le_of_mul_le_mul_right hi (by decide)) hj]
    by_cases hji : j = i
    · subst hji; rw [ite_eq_left rfl, getSimdLane_32_eq_lane32]; exact setWidth_zeroExtend128_eq (by decide) _
    · rw [ite_eq_right hji]
  · apply AtomSep.Pure.eq_of_lane64_eq; intro j hj
    rw [lane64_setSimdLane v _ (Nat.le_of_mul_le_mul_right hi (by decide)) hj]
    by_cases hji : j = i
    · subst hji; rw [ite_eq_left rfl, getSimdLane_64_eq_lane64]; exact setWidth_zeroExtend128_eq (by decide) _
    · rw [ite_eq_right hji]

/-- Overwriting the same lane with `setSimdLane` discards the earlier write. -/
theorem setSimdLane_overwrite {esize i : Nat}
    (hes : esize = 8 ∨ esize = 16 ∨ esize = 32 ∨ esize = 64)
    (hi : (i + 1) * esize ≤ 128) (v x y : BitVec 128) :
    setSimdLane (setSimdLane v esize i x) esize i y = setSimdLane v esize i y := by
  rcases hes with rfl | rfl | rfl | rfl
  · apply AtomSep.Pure.eq_of_lane8_eq; intro j hj
    have hi' : i < 16 := Nat.le_of_mul_le_mul_right hi (by decide)
    rw [lane8_setSimdLane _ _ hi' hj, lane8_setSimdLane _ _ hi' hj, lane8_setSimdLane _ _ hi' hj]
    by_cases hji : j = i
    · rw [ite_eq_left hji, ite_eq_left hji]
    · rw [ite_eq_right hji, ite_eq_right hji, ite_eq_right hji]
  · apply AtomSep.Pure.eq_of_lane16_eq; intro j hj
    have hi' : i < 8 := Nat.le_of_mul_le_mul_right hi (by decide)
    rw [lane16_setSimdLane _ _ hi' hj, lane16_setSimdLane _ _ hi' hj, lane16_setSimdLane _ _ hi' hj]
    by_cases hji : j = i
    · rw [ite_eq_left hji, ite_eq_left hji]
    · rw [ite_eq_right hji, ite_eq_right hji, ite_eq_right hji]
  · apply AtomSep.Pure.eq_of_lane32_eq; intro j hj
    have hi' : i < 4 := Nat.le_of_mul_le_mul_right hi (by decide)
    rw [lane32_setSimdLane _ _ hi' hj, lane32_setSimdLane _ _ hi' hj, lane32_setSimdLane _ _ hi' hj]
    by_cases hji : j = i
    · rw [ite_eq_left hji, ite_eq_left hji]
    · rw [ite_eq_right hji, ite_eq_right hji, ite_eq_right hji]
  · apply AtomSep.Pure.eq_of_lane64_eq; intro j hj
    have hi' : i < 2 := Nat.le_of_mul_le_mul_right hi (by decide)
    rw [lane64_setSimdLane _ _ hi' hj, lane64_setSimdLane _ _ hi' hj, lane64_setSimdLane _ _ hi' hj]
    by_cases hji : j = i
    · rw [ite_eq_left hji, ite_eq_left hji]
    · rw [ite_eq_right hji, ite_eq_right hji, ite_eq_right hji]

/-- Extract an 8-bit lane from `zipSimdLanes q 8`. -/
theorem lane8_zipSimdLanes (q : Bool) (vn vm : BitVec 128)
    (f : BitVec 128 → BitVec 128 → BitVec 128) {i : Nat} (hi : i < 16) :
    AtomSep.Pure.lane8 (zipSimdLanes q 8 vn vm f) i =
      if i < (if q then 16 else 8) then
        (f ((AtomSep.Pure.lane8 vn i).zeroExtend 128) ((AtomSep.Pure.lane8 vm i).zeroExtend 128)).truncate 8
      else 0#8 := by
  have hget : ∀ v : BitVec 128, (v >>> (i * 8)) &&& 0xff#128 = (AtomSep.Pure.lane8 v i).zeroExtend 128 := by
    intro v; exact getSimdLane_8_eq_lane8 v i
  cases q
  · rw [AtomSep.zipSimdLanes_false_8, AtomSep.lane8_foldl_range 8 _ hi]
    simp only [Bool.false_eq_true, ↓reduceIte, hget, BitVec.truncate]
  · rw [AtomSep.zipSimdLanes_true_8, AtomSep.lane8_foldl_range 16 _ hi]
    simp only [↓reduceIte, hi, hget, BitVec.truncate]

/-- Extract a 16-bit lane from `zipSimdLanes q 16`. -/
theorem lane16_zipSimdLanes (q : Bool) (vn vm : BitVec 128)
    (f : BitVec 128 → BitVec 128 → BitVec 128) {i : Nat} (hi : i < 8) :
    AtomSep.Pure.lane16 (zipSimdLanes q 16 vn vm f) i =
      if i < (if q then 8 else 4) then
        (f ((AtomSep.Pure.lane16 vn i).zeroExtend 128) ((AtomSep.Pure.lane16 vm i).zeroExtend 128)).truncate 16
      else 0#16 := by
  have hget : ∀ v : BitVec 128, (v >>> (i * 16)) &&& 0xffff#128 = (AtomSep.Pure.lane16 v i).zeroExtend 128 := by
    intro v; exact getSimdLane_16_eq_lane16 v i
  cases q
  · rw [AtomSep.zipSimdLanes_false_16, AtomSep.lane16_foldl_range 4 _ hi]
    simp only [Bool.false_eq_true, ↓reduceIte, hget, BitVec.truncate]
  · rw [AtomSep.zipSimdLanes_true_16, AtomSep.lane16_foldl_range 8 _ hi]
    simp only [↓reduceIte, hi, hget, BitVec.truncate]

/-- Extract a 32-bit lane from `zipSimdLanes q 32`. -/
theorem lane32_zipSimdLanes (q : Bool) (vn vm : BitVec 128)
    (f : BitVec 128 → BitVec 128 → BitVec 128) {i : Nat} (hi : i < 4) :
    AtomSep.Pure.lane32 (zipSimdLanes q 32 vn vm f) i =
      if i < (if q then 4 else 2) then
        (f ((AtomSep.Pure.lane32 vn i).zeroExtend 128) ((AtomSep.Pure.lane32 vm i).zeroExtend 128)).truncate 32
      else 0#32 := by
  have hget : ∀ v : BitVec 128, (v >>> (i * 32)) &&& 0xffffffff#128 = (AtomSep.Pure.lane32 v i).zeroExtend 128 := by
    intro v; exact getSimdLane_32_eq_lane32 v i
  cases q
  · rw [AtomSep.zipSimdLanes_false_32, AtomSep.lane32_foldl_range 2 _ hi]
    simp only [Bool.false_eq_true, ↓reduceIte, hget, BitVec.truncate]
  · rw [AtomSep.zipSimdLanes_true_32, AtomSep.lane32_foldl_range 4 _ hi]
    simp only [↓reduceIte, hi, hget, BitVec.truncate]

/-- Extract a 64-bit lane from `zipSimdLanes true 64`. -/
theorem lane64_zipSimdLanes_true (vn vm : BitVec 128)
    (f : BitVec 128 → BitVec 128 → BitVec 128) {i : Nat} (hi : i < 2) :
    AtomSep.Pure.lane64 (zipSimdLanes true 64 vn vm f) i =
      (f ((AtomSep.Pure.lane64 vn i).zeroExtend 128) ((AtomSep.Pure.lane64 vm i).zeroExtend 128)).truncate 64 := by
  have hget : ∀ v : BitVec 128, (v >>> (i * 64)) &&& 0xffffffffffffffff#128 = (AtomSep.Pure.lane64 v i).zeroExtend 128 := by
    intro v; exact getSimdLane_64_eq_lane64 v i
  rw [AtomSep.zipSimdLanes_true_64, AtomSep.lane64_foldl_range 2 _ hi]
  simp only [hi, ↓reduceIte, hget, BitVec.truncate]

/-- Extract an 8-bit lane from `mapSimdLanes q 8`. -/
theorem lane8_mapSimdLanes (q : Bool) (vn : BitVec 128)
    (f : BitVec 128 → BitVec 128) {i : Nat} (hi : i < 16) :
    AtomSep.Pure.lane8 (mapSimdLanes q 8 vn f) i =
      if i < (if q then 16 else 8) then
        (f ((AtomSep.Pure.lane8 vn i).zeroExtend 128)).truncate 8
      else 0#8 := by
  have hget : (vn >>> (i * 8)) &&& 0xff#128 = (AtomSep.Pure.lane8 vn i).zeroExtend 128 :=
    getSimdLane_8_eq_lane8 vn i
  cases q
  · rw [AtomSep.mapSimdLanes_false_8, AtomSep.lane8_foldl_range 8 _ hi]
    simp only [Bool.false_eq_true, ↓reduceIte, hget, BitVec.truncate]
  · rw [AtomSep.mapSimdLanes_true_8, AtomSep.lane8_foldl_range 16 _ hi]
    simp only [↓reduceIte, hi, hget, BitVec.truncate]

/-- Extract a 16-bit lane from `mapSimdLanes q 16`. -/
theorem lane16_mapSimdLanes (q : Bool) (vn : BitVec 128)
    (f : BitVec 128 → BitVec 128) {i : Nat} (hi : i < 8) :
    AtomSep.Pure.lane16 (mapSimdLanes q 16 vn f) i =
      if i < (if q then 8 else 4) then
        (f ((AtomSep.Pure.lane16 vn i).zeroExtend 128)).truncate 16
      else 0#16 := by
  have hget : (vn >>> (i * 16)) &&& 0xffff#128 = (AtomSep.Pure.lane16 vn i).zeroExtend 128 :=
    getSimdLane_16_eq_lane16 vn i
  cases q
  · rw [AtomSep.mapSimdLanes_false_16, AtomSep.lane16_foldl_range 4 _ hi]
    simp only [Bool.false_eq_true, ↓reduceIte, hget, BitVec.truncate]
  · rw [AtomSep.mapSimdLanes_true_16, AtomSep.lane16_foldl_range 8 _ hi]
    simp only [↓reduceIte, hi, hget, BitVec.truncate]

/-- Extract a 32-bit lane from `mapSimdLanes q 32`. -/
theorem lane32_mapSimdLanes (q : Bool) (vn : BitVec 128)
    (f : BitVec 128 → BitVec 128) {i : Nat} (hi : i < 4) :
    AtomSep.Pure.lane32 (mapSimdLanes q 32 vn f) i =
      if i < (if q then 4 else 2) then
        (f ((AtomSep.Pure.lane32 vn i).zeroExtend 128)).truncate 32
      else 0#32 := by
  have hget : (vn >>> (i * 32)) &&& 0xffffffff#128 = (AtomSep.Pure.lane32 vn i).zeroExtend 128 :=
    getSimdLane_32_eq_lane32 vn i
  cases q
  · rw [AtomSep.mapSimdLanes_false_32, AtomSep.lane32_foldl_range 2 _ hi]
    simp only [Bool.false_eq_true, ↓reduceIte, hget, BitVec.truncate]
  · rw [AtomSep.mapSimdLanes_true_32, AtomSep.lane32_foldl_range 4 _ hi]
    simp only [↓reduceIte, hi, hget, BitVec.truncate]

/-- Extract a 64-bit lane from `mapSimdLanes true 64`. -/
theorem lane64_mapSimdLanes_true (vn : BitVec 128)
    (f : BitVec 128 → BitVec 128) {i : Nat} (hi : i < 2) :
    AtomSep.Pure.lane64 (mapSimdLanes true 64 vn f) i =
      (f ((AtomSep.Pure.lane64 vn i).zeroExtend 128)).truncate 64 := by
  have hget : (vn >>> (i * 64)) &&& 0xffffffffffffffff#128 = (AtomSep.Pure.lane64 vn i).zeroExtend 128 :=
    getSimdLane_64_eq_lane64 vn i
  rw [AtomSep.mapSimdLanes_true_64, AtomSep.lane64_foldl_range 2 _ hi]
  simp only [hi, ↓reduceIte, hget, BitVec.truncate]

/-! ## 1. `evalSimdThreeSameVal` Bitwise, Algebraic, & Arithmetic Bridges -/

/-- 128-bit `AND` (`q = true, u = false, size = 00, opc = 00011`). -/
@[simp] theorem evalSimdThreeSameVal_and_q (vn vm vd : BitVec 128) :
    evalSimdThreeSameVal true false 0b00#2 0b00011#5 vn vm vd = vn &&& vm := rfl

/-- 64-bit zero-extended `AND` (`q = false, u = false, size = 00, opc = 00011`). -/
@[simp] theorem evalSimdThreeSameVal_and_d (vn vm vd : BitVec 128) :
    evalSimdThreeSameVal false false 0b00#2 0b00011#5 vn vm vd =
      ((vn &&& vm).truncate 64).zeroExtend 128 := rfl

/-- 128-bit `BIC` (`q = true, u = false, size = 01, opc = 00011`). -/
@[simp] theorem evalSimdThreeSameVal_bic_q (vn vm vd : BitVec 128) :
    evalSimdThreeSameVal true false 0b01#2 0b00011#5 vn vm vd = vn &&& ~~~vm := rfl

/-- 64-bit zero-extended `BIC` (`q = false, u = false, size = 01, opc = 00011`). -/
@[simp] theorem evalSimdThreeSameVal_bic_d (vn vm vd : BitVec 128) :
    evalSimdThreeSameVal false false 0b01#2 0b00011#5 vn vm vd =
      ((vn &&& ~~~vm).truncate 64).zeroExtend 128 := rfl

/-- 128-bit `ORR` (`q = true, u = false, size = 10, opc = 00011`). -/
@[simp] theorem evalSimdThreeSameVal_orr_q (vn vm vd : BitVec 128) :
    evalSimdThreeSameVal true false 0b10#2 0b00011#5 vn vm vd = vn ||| vm := rfl

/-- 64-bit zero-extended `ORR` (`q = false, u = false, size = 10, opc = 00011`). -/
@[simp] theorem evalSimdThreeSameVal_orr_d (vn vm vd : BitVec 128) :
    evalSimdThreeSameVal false false 0b10#2 0b00011#5 vn vm vd =
      ((vn ||| vm).truncate 64).zeroExtend 128 := rfl

/-- 128-bit `ORN` (`q = true, u = false, size = 11, opc = 00011`). -/
@[simp] theorem evalSimdThreeSameVal_orn_q (vn vm vd : BitVec 128) :
    evalSimdThreeSameVal true false 0b11#2 0b00011#5 vn vm vd = vn ||| ~~~vm := rfl

/-- 64-bit zero-extended `ORN` (`q = false, u = false, size = 11, opc = 00011`). -/
@[simp] theorem evalSimdThreeSameVal_orn_d (vn vm vd : BitVec 128) :
    evalSimdThreeSameVal false false 0b11#2 0b00011#5 vn vm vd =
      ((vn ||| ~~~vm).truncate 64).zeroExtend 128 := rfl

/-- 128-bit `EOR` (`q = true, u = true, size = 00, opc = 00011`). -/
@[simp] theorem evalSimdThreeSameVal_eor_q (vn vm vd : BitVec 128) :
    evalSimdThreeSameVal true true 0b00#2 0b00011#5 vn vm vd = vn ^^^ vm := rfl

/-- 64-bit zero-extended `EOR` (`q = false, u = true, size = 00, opc = 00011`). -/
@[simp] theorem evalSimdThreeSameVal_eor_d (vn vm vd : BitVec 128) :
    evalSimdThreeSameVal false true 0b00#2 0b00011#5 vn vm vd =
      ((vn ^^^ vm).truncate 64).zeroExtend 128 := rfl

/-- 128-bit `BSL` (`q = true, u = true, size = 01, opc = 00011`). -/
@[simp] theorem evalSimdThreeSameVal_bsl_q (vn vm vd : BitVec 128) :
    evalSimdThreeSameVal true true 0b01#2 0b00011#5 vn vm vd =
      (vn &&& vd) ||| (vm &&& ~~~vd) := by
  unfold evalSimdThreeSameVal
  exact AtomSep.Pure.simdBsl_xor_eq vd vn vm

/-- 64-bit zero-extended `BSL` (`q = false, u = true, size = 01, opc = 00011`). -/
@[simp] theorem evalSimdThreeSameVal_bsl_d (vn vm vd : BitVec 128) :
    evalSimdThreeSameVal false true 0b01#2 0b00011#5 vn vm vd =
      (((vn &&& vd) ||| (vm &&& ~~~vd)).truncate 64).zeroExtend 128 := by
  unfold evalSimdThreeSameVal
  simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, AtomSep.Pure.simdBsl_xor_eq,
    AtomSep.Pure.simdBsl]

/-- 128-bit `BIT` (`q = true, u = true, size = 10, opc = 00011`). -/
@[simp] theorem evalSimdThreeSameVal_bit_q (vn vm vd : BitVec 128) :
    evalSimdThreeSameVal true true 0b10#2 0b00011#5 vn vm vd =
      (vn &&& vm) ||| (vd &&& ~~~vm) := by
  unfold evalSimdThreeSameVal
  exact AtomSep.Pure.simdBit_xor_eq vd vn vm

/-- 64-bit zero-extended `BIT` (`q = false, u = true, size = 10, opc = 00011`). -/
@[simp] theorem evalSimdThreeSameVal_bit_d (vn vm vd : BitVec 128) :
    evalSimdThreeSameVal false true 0b10#2 0b00011#5 vn vm vd =
      (((vn &&& vm) ||| (vd &&& ~~~vm)).truncate 64).zeroExtend 128 := by
  unfold evalSimdThreeSameVal
  simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, AtomSep.Pure.simdBit_xor_eq,
    AtomSep.Pure.simdBit]

/-- 128-bit `BIF` (`q = true, u = true, size = 11, opc = 00011`). -/
@[simp] theorem evalSimdThreeSameVal_bif_q (vn vm vd : BitVec 128) :
    evalSimdThreeSameVal true true 0b11#2 0b00011#5 vn vm vd =
      (vn &&& ~~~vm) ||| (vd &&& vm) := by
  unfold evalSimdThreeSameVal
  exact AtomSep.Pure.simdBif_xor_eq vd vn vm

/-- 64-bit zero-extended `BIF` (`q = false, u = true, size = 11, opc = 00011`). -/
@[simp] theorem evalSimdThreeSameVal_bif_d (vn vm vd : BitVec 128) :
    evalSimdThreeSameVal false true 0b11#2 0b00011#5 vn vm vd =
      (((vn &&& ~~~vm) ||| (vd &&& vm)).truncate 64).zeroExtend 128 := by
  unfold evalSimdThreeSameVal
  simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, AtomSep.Pure.simdBif_xor_eq,
    AtomSep.Pure.simdBif]

/-! ### Bitwise Algebraic Laws (`EOR`, `ORR`, `AND`, `BIC`) -/

theorem evalSimdThreeSameVal_eor_self (v vd : BitVec 128) :
    evalSimdThreeSameVal true true 0b00#2 0b00011#5 v v vd = 0#128 := by
  simp

theorem evalSimdThreeSameVal_eor_zero_right (v vd : BitVec 128) :
    evalSimdThreeSameVal true true 0b00#2 0b00011#5 v 0#128 vd = v := by
  simp

theorem evalSimdThreeSameVal_eor_zero_left (v vd : BitVec 128) :
    evalSimdThreeSameVal true true 0b00#2 0b00011#5 0#128 v vd = v := by
  simp

theorem evalSimdThreeSameVal_eor_comm (vn vm vd1 vd2 : BitVec 128) :
    evalSimdThreeSameVal true true 0b00#2 0b00011#5 vn vm vd1 =
      evalSimdThreeSameVal true true 0b00#2 0b00011#5 vm vn vd2 := by
  simp [BitVec.xor_comm]

theorem evalSimdThreeSameVal_eor_cancel_right (a b vd1 vd2 : BitVec 128) :
    evalSimdThreeSameVal true true 0b00#2 0b00011#5
      (evalSimdThreeSameVal true true 0b00#2 0b00011#5 a b vd1) b vd2 = a := by
  simp [BitVec.xor_assoc]

theorem evalSimdThreeSameVal_eor_cancel_left (a b vd1 vd2 : BitVec 128) :
    evalSimdThreeSameVal true true 0b00#2 0b00011#5
      a (evalSimdThreeSameVal true true 0b00#2 0b00011#5 a b vd1) vd2 = b := by
  simp [← BitVec.xor_assoc]

theorem evalSimdThreeSameVal_orr_zero_right (v vd : BitVec 128) :
    evalSimdThreeSameVal true false 0b10#2 0b00011#5 v 0#128 vd = v := by
  simp

theorem evalSimdThreeSameVal_orr_zero_left (v vd : BitVec 128) :
    evalSimdThreeSameVal true false 0b10#2 0b00011#5 0#128 v vd = v := by
  simp

theorem evalSimdThreeSameVal_orr_self (v vd : BitVec 128) :
    evalSimdThreeSameVal true false 0b10#2 0b00011#5 v v vd = v := by
  simp

theorem evalSimdThreeSameVal_and_zero_right (v vd : BitVec 128) :
    evalSimdThreeSameVal true false 0b00#2 0b00011#5 v 0#128 vd = 0#128 := by
  simp

theorem evalSimdThreeSameVal_and_zero_left (v vd : BitVec 128) :
    evalSimdThreeSameVal true false 0b00#2 0b00011#5 0#128 v vd = 0#128 := by
  simp

theorem evalSimdThreeSameVal_and_self (v vd : BitVec 128) :
    evalSimdThreeSameVal true false 0b00#2 0b00011#5 v v vd = v := by
  simp

theorem evalSimdThreeSameVal_bic_zero_right (v vd : BitVec 128) :
    evalSimdThreeSameVal true false 0b01#2 0b00011#5 v 0#128 vd = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [evalSimdThreeSameVal_bic_q, BitVec.getLsbD_and, BitVec.getLsbD_not]
  simp [hj]

theorem evalSimdThreeSameVal_bic_self (v vd : BitVec 128) :
    evalSimdThreeSameVal true false 0b01#2 0b00011#5 v v vd = 0#128 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [hj]

/-- 128-bit `v &&& ~~~0#128 = v`. -/
@[simp] theorem bv128_and_not_zero (v : BitVec 128) : v &&& ~~~0#128 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not]
  simp [hj]

/-- 128-bit `v &&& ~~~v = 0#128`. -/
@[simp] theorem bv128_and_not_self (v : BitVec 128) : v &&& ~~~v = 0#128 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [hj]

/-- 128-bit XOR right cancellation `(a ^^^ b) ^^^ b = a`. -/
@[simp] theorem bv128_xor_cancel_right (a b : BitVec 128) : (a ^^^ b) ^^^ b = a := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- 128-bit XOR left cancellation `a ^^^ (a ^^^ b) = b`. -/
@[simp] theorem bv128_xor_cancel_left (a b : BitVec 128) : a ^^^ (a ^^^ b) = b := by
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-! ### Arithmetic / Lane-Wise Bridges (`ADD`, `SUB`, `MUL`, `MLA`, `MLS`, `SQDMULH`, `SQRDMULH`) -/

private theorem setWidth_add_zext128 {w : Nat} (hw : w ≤ 128) (a b : BitVec w) :
    (a.zeroExtend 128 + b.zeroExtend 128).setWidth w = a + b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add]
  have hdvd : 2 ^ w ∣ 2 ^ 128 := Nat.pow_dvd_pow 2 hw
  rw [Nat.mod_mod_of_dvd _ hdvd]
  have ha : a.toNat < 2 ^ 128 := Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) hw)
  have hb : b.toNat < 2 ^ 128 := Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) hw)
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem setWidth_sub_zext128 {w : Nat} (hw : w ≤ 128) (a b : BitVec w) :
    (a.zeroExtend 128 - b.zeroExtend 128).setWidth w = a - b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub]
  have hdvd : 2 ^ w ∣ 2 ^ 128 := Nat.pow_dvd_pow 2 hw
  rw [Nat.mod_mod_of_dvd _ hdvd]
  have ha : a.toNat < 2 ^ 128 := Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) hw)
  have hb : b.toNat < 2 ^ 128 := Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) hw)
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  obtain ⟨k, hk⟩ := hdvd
  have hkpos : 1 ≤ k := by
    cases k with
    | zero =>
      rw [Nat.mul_zero] at hk
      exact False.elim (Nat.ne_of_gt (Nat.two_pow_pos 128) hk)
    | succ k' => exact Nat.succ_le_succ (Nat.zero_le k')
  have hmul : 2 ^ w + (k - 1) * 2 ^ w = 2 ^ 128 := by
    calc 2 ^ w + (k - 1) * 2 ^ w = (1 + (k - 1)) * 2 ^ w := by rw [Nat.add_mul, Nat.one_mul]
      _ = k * 2 ^ w := by rw [Nat.add_sub_cancel' hkpos]
      _ = 2 ^ 128 := by rw [Nat.mul_comm, ← hk]
  have h1 : 2 ^ 128 - b.toNat + a.toNat = (2 ^ w - b.toNat + a.toNat) + (k - 1) * 2 ^ w := by
    rw [← hmul, Nat.sub_add_comm (Nat.le_of_lt b.isLt), Nat.add_right_comm]
  rw [h1, Nat.add_mul_mod_self_right]

private theorem setWidth_mul_zext128 {w : Nat} (hw : w ≤ 128) (a b : BitVec w) :
    (a.zeroExtend 128 * b.zeroExtend 128).setWidth w = a * b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_mul]
  have hdvd : 2 ^ w ∣ 2 ^ 128 := Nat.pow_dvd_pow 2 hw
  rw [Nat.mod_mod_of_dvd _ hdvd]
  have ha : a.toNat < 2 ^ 128 := Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by omega) hw)
  have hb : b.toNat < 2 ^ 128 := Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by omega) hw)
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- `evalSimdThreeSameVal` for `ADD` (`u = false, opc = 10000`) reduces to `zipSimdLanes`. -/
theorem evalSimdThreeSameVal_add_eq_zip (q : Bool) (size : BitVec 2) (hvalid : !(size == 0b11#2 && !q))
    (vn vm vd : BitVec 128) :
    evalSimdThreeSameVal q false size 0b10000#5 vn vm vd =
      zipSimdLanes q (8 <<< size.toNat) vn vm (fun a b => a + b) := by
  have hcond : (size == 0b11#2 && !q) = false := by
    cases h : (size == 0b11#2 && !q) <;> simp_all
  unfold evalSimdThreeSameVal
  simp [hcond]

/-- `evalSimdThreeSameVal` for `SUB` (`u = true, opc = 10000`) reduces to `zipSimdLanes`. -/
theorem evalSimdThreeSameVal_sub_eq_zip (q : Bool) (size : BitVec 2) (hvalid : !(size == 0b11#2 && !q))
    (vn vm vd : BitVec 128) :
    evalSimdThreeSameVal q true size 0b10000#5 vn vm vd =
      zipSimdLanes q (8 <<< size.toNat) vn vm (fun a b => a - b) := by
  have hcond : (size == 0b11#2 && !q) = false := by
    cases h : (size == 0b11#2 && !q) <;> simp_all
  unfold evalSimdThreeSameVal
  simp [hcond]

/-- `evalSimdThreeSameVal` for `MUL` (`u = false, opc = 10011, size ≠ 11`) reduces to `zipSimdLanes`. -/
theorem evalSimdThreeSameVal_mul_eq_zip (q : Bool) (size : BitVec 2) (hsz : size ≠ 0b11#2)
    (vn vm vd : BitVec 128) :
    evalSimdThreeSameVal q false size 0b10011#5 vn vm vd =
      zipSimdLanes q (8 <<< size.toNat) vn vm (fun a b => a * b) := by
  have hne : (size == 0b11#2) = false := beq_eq_false_iff_ne.mpr hsz
  unfold evalSimdThreeSameVal
  simp [hne, hsz]

/-- `evalSimdThreeSameVal` for `MLA` (`u = false, opc = 10010, size ≠ 11`) reduces to nested `zipSimdLanes`. -/
theorem evalSimdThreeSameVal_mla_eq_zip (q : Bool) (size : BitVec 2) (hsz : size ≠ 0b11#2)
    (vn vm vd : BitVec 128) :
    evalSimdThreeSameVal q false size 0b10010#5 vn vm vd =
      zipSimdLanes q (8 <<< size.toNat) vd
        (zipSimdLanes q (8 <<< size.toNat) vn vm (fun a b => a * b)) (fun acc p => acc + p) := by
  have hne : (size == 0b11#2) = false := beq_eq_false_iff_ne.mpr hsz
  unfold evalSimdThreeSameVal
  simp [hne, hsz]

/-- `evalSimdThreeSameVal` for `MLS` (`u = true, opc = 10010, size ≠ 11`) reduces to nested `zipSimdLanes`. -/
theorem evalSimdThreeSameVal_mls_eq_zip (q : Bool) (size : BitVec 2) (hsz : size ≠ 0b11#2)
    (vn vm vd : BitVec 128) :
    evalSimdThreeSameVal q true size 0b10010#5 vn vm vd =
      zipSimdLanes q (8 <<< size.toNat) vd
        (zipSimdLanes q (8 <<< size.toNat) vn vm (fun a b => a * b)) (fun acc p => acc - p) := by
  have hne : (size == 0b11#2) = false := beq_eq_false_iff_ne.mpr hsz
  unfold evalSimdThreeSameVal
  simp [hne, hsz]

/-- 128-bit `ADD.16B` equals `AtomSep.Pure.simdAdd8`. -/
@[simp] theorem evalSimdThreeSameVal_add_16b (vn vm vd : BitVec 128) :
    evalSimdThreeSameVal true false 0b00#2 0b10000#5 vn vm vd = AtomSep.Pure.simdAdd8 vn vm := by
  rw [evalSimdThreeSameVal_add_eq_zip true 0b00#2 (by decide)]
  change zipSimdLanes true 8 vn vm _ = _
  apply AtomSep.Pure.eq_of_lane8_eq; intro i hi
  rw [AtomSep.Pure.lane8_simdAdd8 _ _ hi, lane8_zipSimdLanes true _ _ _ hi]
  simp only [↓reduceIte, hi, BitVec.truncate]
  exact setWidth_add_zext128 (by omega) _ _

/-- 128-bit `ADD.8H` equals `AtomSep.Pure.simdAdd16`. -/
@[simp] theorem evalSimdThreeSameVal_add_8h (vn vm vd : BitVec 128) :
    evalSimdThreeSameVal true false 0b01#2 0b10000#5 vn vm vd = AtomSep.Pure.simdAdd16 vn vm := by
  rw [evalSimdThreeSameVal_add_eq_zip true 0b01#2 (by decide)]
  change zipSimdLanes true 16 vn vm _ = _
  apply AtomSep.Pure.eq_of_lane16_eq; intro i hi
  rw [AtomSep.Pure.lane16_simdAdd16 _ _ hi, lane16_zipSimdLanes true _ _ _ hi]
  simp only [↓reduceIte, hi, BitVec.truncate]
  exact setWidth_add_zext128 (by omega) _ _

/-- 128-bit `ADD.4S` equals `AtomSep.Pure.simdAdd32`. -/
@[simp] theorem evalSimdThreeSameVal_add_4s (vn vm vd : BitVec 128) :
    evalSimdThreeSameVal true false 0b10#2 0b10000#5 vn vm vd = AtomSep.Pure.simdAdd32 vn vm := by
  rw [evalSimdThreeSameVal_add_eq_zip true 0b10#2 (by decide)]
  change zipSimdLanes true 32 vn vm _ = _
  apply AtomSep.Pure.eq_of_lane32_eq; intro i hi
  rw [AtomSep.Pure.lane32_simdAdd32 _ _ hi, lane32_zipSimdLanes true _ _ _ hi]
  simp only [↓reduceIte, hi, BitVec.truncate]
  exact setWidth_add_zext128 (by omega) _ _

/-- 128-bit `ADD.2D` equals `AtomSep.Pure.simdAdd64`. -/
@[simp] theorem evalSimdThreeSameVal_add_2d (vn vm vd : BitVec 128) :
    evalSimdThreeSameVal true false 0b11#2 0b10000#5 vn vm vd = AtomSep.Pure.simdAdd64 vn vm := by
  rw [evalSimdThreeSameVal_add_eq_zip true 0b11#2 (by decide)]
  change zipSimdLanes true 64 vn vm _ = _
  apply AtomSep.Pure.eq_of_lane64_eq; intro i hi
  rw [AtomSep.Pure.lane64_simdAdd64 _ _ hi, lane64_zipSimdLanes_true _ _ _ hi]
  exact setWidth_add_zext128 (by omega) _ _

/-- 128-bit `SUB.16B` equals `AtomSep.Pure.simdSub8`. -/
@[simp] theorem evalSimdThreeSameVal_sub_16b (vn vm vd : BitVec 128) :
    evalSimdThreeSameVal true true 0b00#2 0b10000#5 vn vm vd = AtomSep.Pure.simdSub8 vn vm := by
  rw [evalSimdThreeSameVal_sub_eq_zip true 0b00#2 (by decide)]
  change zipSimdLanes true 8 vn vm _ = _
  apply AtomSep.Pure.eq_of_lane8_eq; intro i hi
  rw [AtomSep.Pure.lane8_simdSub8 _ _ hi, lane8_zipSimdLanes true _ _ _ hi]
  simp only [↓reduceIte, hi, BitVec.truncate]
  exact setWidth_sub_zext128 (by omega) _ _

/-- 128-bit `SUB.8H` equals `AtomSep.Pure.simdSub16`. -/
@[simp] theorem evalSimdThreeSameVal_sub_8h (vn vm vd : BitVec 128) :
    evalSimdThreeSameVal true true 0b01#2 0b10000#5 vn vm vd = AtomSep.Pure.simdSub16 vn vm := by
  rw [evalSimdThreeSameVal_sub_eq_zip true 0b01#2 (by decide)]
  change zipSimdLanes true 16 vn vm _ = _
  apply AtomSep.Pure.eq_of_lane16_eq; intro i hi
  rw [AtomSep.Pure.lane16_simdSub16 _ _ hi, lane16_zipSimdLanes true _ _ _ hi]
  simp only [↓reduceIte, hi, BitVec.truncate]
  exact setWidth_sub_zext128 (by omega) _ _

/-- 128-bit `SUB.4S` equals `AtomSep.Pure.simdSub32`. -/
@[simp] theorem evalSimdThreeSameVal_sub_4s (vn vm vd : BitVec 128) :
    evalSimdThreeSameVal true true 0b10#2 0b10000#5 vn vm vd = AtomSep.Pure.simdSub32 vn vm := by
  rw [evalSimdThreeSameVal_sub_eq_zip true 0b10#2 (by decide)]
  change zipSimdLanes true 32 vn vm _ = _
  apply AtomSep.Pure.eq_of_lane32_eq; intro i hi
  rw [AtomSep.Pure.lane32_simdSub32 _ _ hi, lane32_zipSimdLanes true _ _ _ hi]
  simp only [↓reduceIte, hi, BitVec.truncate]
  exact setWidth_sub_zext128 (by omega) _ _

/-- 128-bit `SUB.2D` equals `AtomSep.Pure.simdSub64`. -/
@[simp] theorem evalSimdThreeSameVal_sub_2d (vn vm vd : BitVec 128) :
    evalSimdThreeSameVal true true 0b11#2 0b10000#5 vn vm vd = AtomSep.Pure.simdSub64 vn vm := by
  rw [evalSimdThreeSameVal_sub_eq_zip true 0b11#2 (by decide)]
  change zipSimdLanes true 64 vn vm _ = _
  apply AtomSep.Pure.eq_of_lane64_eq; intro i hi
  rw [AtomSep.Pure.lane64_simdSub64 _ _ hi, lane64_zipSimdLanes_true _ _ _ hi]
  exact setWidth_sub_zext128 (by omega) _ _

/-- 128-bit `MUL.16B` equals `AtomSep.Pure.simdMul8`. -/
@[simp] theorem evalSimdThreeSameVal_mul_16b (vn vm vd : BitVec 128) :
    evalSimdThreeSameVal true false 0b00#2 0b10011#5 vn vm vd = AtomSep.Pure.simdMul8 vn vm := by
  rw [evalSimdThreeSameVal_mul_eq_zip true 0b00#2 (by decide)]
  exact AtomSep.zipSimdLanes_mul_16b vn vm

/-- 128-bit `MUL.8H` equals `AtomSep.Pure.simdMul16`. -/
@[simp] theorem evalSimdThreeSameVal_mul_8h (vn vm vd : BitVec 128) :
    evalSimdThreeSameVal true false 0b01#2 0b10011#5 vn vm vd = AtomSep.Pure.simdMul16 vn vm := by
  rw [evalSimdThreeSameVal_mul_eq_zip true 0b01#2 (by decide)]
  exact AtomSep.zipSimdLanes_mul_8h vn vm

/-- 128-bit `MUL.4S` equals `AtomSep.Pure.simdMul32`. -/
@[simp] theorem evalSimdThreeSameVal_mul_4s (vn vm vd : BitVec 128) :
    evalSimdThreeSameVal true false 0b10#2 0b10011#5 vn vm vd = AtomSep.Pure.simdMul32 vn vm := by
  rw [evalSimdThreeSameVal_mul_eq_zip true 0b10#2 (by decide)]
  exact AtomSep.zipSimdLanes_mul_4s vn vm

/-- 128-bit `MLA.16B` equals `AtomSep.Pure.simdMla8`. -/
@[simp] theorem evalSimdThreeSameVal_mla_16b (vn vm vd : BitVec 128) :
    evalSimdThreeSameVal true false 0b00#2 0b10010#5 vn vm vd = AtomSep.Pure.simdMla8 vd vn vm := by
  rw [evalSimdThreeSameVal_mla_eq_zip true 0b00#2 (by decide)]
  change zipSimdLanes true 8 vd (zipSimdLanes true 8 vn vm _) _ = _
  rw [AtomSep.zipSimdLanes_mul_16b]
  exact AtomSep.zipSimdLanes_mla_16b vd vn vm

/-- 128-bit `MLA.8H` equals `AtomSep.Pure.simdMla16`. -/
@[simp] theorem evalSimdThreeSameVal_mla_8h (vn vm vd : BitVec 128) :
    evalSimdThreeSameVal true false 0b01#2 0b10010#5 vn vm vd = AtomSep.Pure.simdMla16 vd vn vm := by
  rw [evalSimdThreeSameVal_mla_eq_zip true 0b01#2 (by decide)]
  change zipSimdLanes true 16 vd (zipSimdLanes true 16 vn vm _) _ = _
  rw [AtomSep.zipSimdLanes_mul_8h]
  exact AtomSep.zipSimdLanes_mla_8h vd vn vm

/-- 128-bit `MLA.4S` equals `AtomSep.Pure.simdMla32`. -/
@[simp] theorem evalSimdThreeSameVal_mla_4s (vn vm vd : BitVec 128) :
    evalSimdThreeSameVal true false 0b10#2 0b10010#5 vn vm vd = AtomSep.Pure.simdMla32 vd vn vm := by
  rw [evalSimdThreeSameVal_mla_eq_zip true 0b10#2 (by decide)]
  change zipSimdLanes true 32 vd (zipSimdLanes true 32 vn vm _) _ = _
  rw [AtomSep.zipSimdLanes_mul_4s]
  exact AtomSep.zipSimdLanes_mla_4s vd vn vm

/-- 128-bit `MLS.16B` equals `AtomSep.Pure.simdMls8`. -/
@[simp] theorem evalSimdThreeSameVal_mls_16b (vn vm vd : BitVec 128) :
    evalSimdThreeSameVal true true 0b00#2 0b10010#5 vn vm vd = AtomSep.Pure.simdMls8 vd vn vm := by
  rw [evalSimdThreeSameVal_mls_eq_zip true 0b00#2 (by decide)]
  change zipSimdLanes true 8 vd (zipSimdLanes true 8 vn vm _) _ = _
  rw [AtomSep.zipSimdLanes_mul_16b]
  exact AtomSep.zipSimdLanes_mls_16b vd vn vm

/-- 128-bit `MLS.8H` equals `AtomSep.Pure.simdMls16`. -/
@[simp] theorem evalSimdThreeSameVal_mls_8h (vn vm vd : BitVec 128) :
    evalSimdThreeSameVal true true 0b01#2 0b10010#5 vn vm vd = AtomSep.Pure.simdMls16 vd vn vm := by
  rw [evalSimdThreeSameVal_mls_eq_zip true 0b01#2 (by decide)]
  change zipSimdLanes true 16 vd (zipSimdLanes true 16 vn vm _) _ = _
  rw [AtomSep.zipSimdLanes_mul_8h]
  exact AtomSep.zipSimdLanes_mls_8h vd vn vm

/-- 128-bit `MLS.4S` equals `AtomSep.Pure.simdMls32`. -/
@[simp] theorem evalSimdThreeSameVal_mls_4s (vn vm vd : BitVec 128) :
    evalSimdThreeSameVal true true 0b10#2 0b10010#5 vn vm vd = AtomSep.Pure.simdMls32 vd vn vm := by
  rw [evalSimdThreeSameVal_mls_eq_zip true 0b10#2 (by decide)]
  change zipSimdLanes true 32 vd (zipSimdLanes true 32 vn vm _) _ = _
  rw [AtomSep.zipSimdLanes_mul_4s]
  exact AtomSep.zipSimdLanes_mls_4s vd vn vm

/-- 128-bit `SQDMULH.8H` equals `AtomSep.Pure.simdSqdmulh16`. -/
@[simp] theorem evalSimdThreeSameVal_sqdmulh_8h (vn vm vd : BitVec 128) :
    evalSimdThreeSameVal true false 0b01#2 0b10110#5 vn vm vd = AtomSep.Pure.simdSqdmulh16 vn vm := by
  unfold evalSimdThreeSameVal
  simp [AtomSep.evalSimdThreeSameExt_sqdmulh_8h]

/-- 128-bit `SQRDMULH.8H` equals `AtomSep.Pure.simdSqrdmulh16`. -/
@[simp] theorem evalSimdThreeSameVal_sqrdmulh_8h (vn vm vd : BitVec 128) :
    evalSimdThreeSameVal true true 0b01#2 0b10110#5 vn vm vd = AtomSep.Pure.simdSqrdmulh16 vn vm := by
  unfold evalSimdThreeSameVal
  simp [AtomSep.evalSimdThreeSameExt_sqrdmulh_8h]

/-- 128-bit `SQDMULH.4S` equals `AtomSep.Pure.simdSqdmulh32`. -/
@[simp] theorem evalSimdThreeSameVal_sqdmulh_4s (vn vm vd : BitVec 128) :
    evalSimdThreeSameVal true false 0b10#2 0b10110#5 vn vm vd = AtomSep.Pure.simdSqdmulh32 vn vm := by
  unfold evalSimdThreeSameVal
  simp [AtomSep.evalSimdThreeSameExt_sqdmulh_4s]

/-- 128-bit `SQRDMULH.4S` equals `AtomSep.Pure.simdSqrdmulh32`. -/
@[simp] theorem evalSimdThreeSameVal_sqrdmulh_4s (vn vm vd : BitVec 128) :
    evalSimdThreeSameVal true true 0b10#2 0b10110#5 vn vm vd = AtomSep.Pure.simdSqrdmulh32 vn vm := by
  unfold evalSimdThreeSameVal
  simp [AtomSep.evalSimdThreeSameExt_sqrdmulh_4s]

/-- Lane extraction for 64-bit `ADD` (`q = false`, `8B` / `4H` / `2S`). -/
theorem lane8_evalSimdThreeSameVal_add_8b (vn vm vd : BitVec 128) {i : Nat} (hi : i < 16) :
    AtomSep.Pure.lane8 (evalSimdThreeSameVal false false 0b00#2 0b10000#5 vn vm vd) i =
      if i < 8 then AtomSep.Pure.lane8 vn i + AtomSep.Pure.lane8 vm i else 0#8 := by
  rw [evalSimdThreeSameVal_add_eq_zip false 0b00#2 (by decide)]
  change AtomSep.Pure.lane8 (zipSimdLanes false 8 vn vm _) i = _
  rw [lane8_zipSimdLanes false _ _ _ hi]
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.truncate, setWidth_add_zext128 (w := 8) (by omega)]

theorem lane16_evalSimdThreeSameVal_add_4h (vn vm vd : BitVec 128) {i : Nat} (hi : i < 8) :
    AtomSep.Pure.lane16 (evalSimdThreeSameVal false false 0b01#2 0b10000#5 vn vm vd) i =
      if i < 4 then AtomSep.Pure.lane16 vn i + AtomSep.Pure.lane16 vm i else 0#16 := by
  rw [evalSimdThreeSameVal_add_eq_zip false 0b01#2 (by decide)]
  change AtomSep.Pure.lane16 (zipSimdLanes false 16 vn vm _) i = _
  rw [lane16_zipSimdLanes false _ _ _ hi]
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.truncate, setWidth_add_zext128 (w := 16) (by omega)]

theorem lane32_evalSimdThreeSameVal_add_2s (vn vm vd : BitVec 128) {i : Nat} (hi : i < 4) :
    AtomSep.Pure.lane32 (evalSimdThreeSameVal false false 0b10#2 0b10000#5 vn vm vd) i =
      if i < 2 then AtomSep.Pure.lane32 vn i + AtomSep.Pure.lane32 vm i else 0#32 := by
  rw [evalSimdThreeSameVal_add_eq_zip false 0b10#2 (by decide)]
  change AtomSep.Pure.lane32 (zipSimdLanes false 32 vn vm _) i = _
  rw [lane32_zipSimdLanes false _ _ _ hi]
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.truncate, setWidth_add_zext128 (w := 32) (by omega)]

/-- Lane extraction for 64-bit `SUB` (`q = false`, `8B` / `4H` / `2S`). -/
theorem lane8_evalSimdThreeSameVal_sub_8b (vn vm vd : BitVec 128) {i : Nat} (hi : i < 16) :
    AtomSep.Pure.lane8 (evalSimdThreeSameVal false true 0b00#2 0b10000#5 vn vm vd) i =
      if i < 8 then AtomSep.Pure.lane8 vn i - AtomSep.Pure.lane8 vm i else 0#8 := by
  rw [evalSimdThreeSameVal_sub_eq_zip false 0b00#2 (by decide)]
  change AtomSep.Pure.lane8 (zipSimdLanes false 8 vn vm _) i = _
  rw [lane8_zipSimdLanes false _ _ _ hi]
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.truncate, setWidth_sub_zext128 (w := 8) (by omega)]

theorem lane16_evalSimdThreeSameVal_sub_4h (vn vm vd : BitVec 128) {i : Nat} (hi : i < 8) :
    AtomSep.Pure.lane16 (evalSimdThreeSameVal false true 0b01#2 0b10000#5 vn vm vd) i =
      if i < 4 then AtomSep.Pure.lane16 vn i - AtomSep.Pure.lane16 vm i else 0#16 := by
  rw [evalSimdThreeSameVal_sub_eq_zip false 0b01#2 (by decide)]
  change AtomSep.Pure.lane16 (zipSimdLanes false 16 vn vm _) i = _
  rw [lane16_zipSimdLanes false _ _ _ hi]
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.truncate, setWidth_sub_zext128 (w := 16) (by omega)]

theorem lane32_evalSimdThreeSameVal_sub_2s (vn vm vd : BitVec 128) {i : Nat} (hi : i < 4) :
    AtomSep.Pure.lane32 (evalSimdThreeSameVal false true 0b10#2 0b10000#5 vn vm vd) i =
      if i < 2 then AtomSep.Pure.lane32 vn i - AtomSep.Pure.lane32 vm i else 0#32 := by
  rw [evalSimdThreeSameVal_sub_eq_zip false 0b10#2 (by decide)]
  change AtomSep.Pure.lane32 (zipSimdLanes false 32 vn vm _) i = _
  rw [lane32_zipSimdLanes false _ _ _ hi]
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.truncate, setWidth_sub_zext128 (w := 32) (by omega)]

/-- Lane extraction for 64-bit `MUL` (`q = false`, `8B` / `4H` / `2S`). -/
theorem lane8_evalSimdThreeSameVal_mul_8b (vn vm vd : BitVec 128) {i : Nat} (hi : i < 16) :
    AtomSep.Pure.lane8 (evalSimdThreeSameVal false false 0b00#2 0b10011#5 vn vm vd) i =
      if i < 8 then AtomSep.Pure.lane8 vn i * AtomSep.Pure.lane8 vm i else 0#8 := by
  rw [evalSimdThreeSameVal_mul_eq_zip false 0b00#2 (by decide)]
  change AtomSep.Pure.lane8 (zipSimdLanes false 8 vn vm _) i = _
  rw [lane8_zipSimdLanes false _ _ _ hi]
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.truncate, setWidth_mul_zext128 (w := 8) (by omega)]

theorem lane16_evalSimdThreeSameVal_mul_4h (vn vm vd : BitVec 128) {i : Nat} (hi : i < 8) :
    AtomSep.Pure.lane16 (evalSimdThreeSameVal false false 0b01#2 0b10011#5 vn vm vd) i =
      if i < 4 then AtomSep.Pure.lane16 vn i * AtomSep.Pure.lane16 vm i else 0#16 := by
  rw [evalSimdThreeSameVal_mul_eq_zip false 0b01#2 (by decide)]
  change AtomSep.Pure.lane16 (zipSimdLanes false 16 vn vm _) i = _
  rw [lane16_zipSimdLanes false _ _ _ hi]
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.truncate, setWidth_mul_zext128 (w := 16) (by omega)]

theorem lane32_evalSimdThreeSameVal_mul_2s (vn vm vd : BitVec 128) {i : Nat} (hi : i < 4) :
    AtomSep.Pure.lane32 (evalSimdThreeSameVal false false 0b10#2 0b10011#5 vn vm vd) i =
      if i < 2 then AtomSep.Pure.lane32 vn i * AtomSep.Pure.lane32 vm i else 0#32 := by
  rw [evalSimdThreeSameVal_mul_eq_zip false 0b10#2 (by decide)]
  change AtomSep.Pure.lane32 (zipSimdLanes false 32 vn vm _) i = _
  rw [lane32_zipSimdLanes false _ _ _ hi]
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.truncate, setWidth_mul_zext128 (w := 32) (by omega)]

/-! ## 2. `evalSimdImmShiftVal` Bridges, Lane Laws, & Shift-by-0 Identities -/

private theorem immhb_toNat (immh : BitVec 4) (immb : BitVec 3) :
    (immh ++ immb).toNat = immh.toNat * 8 + immb.toNat := by
  revert immh immb; decide

private theorem immh_getLsbD_3 (immh : BitVec 4) :
    immh.getLsbD 3 = decide (8 ≤ immh.toNat) := by
  revert immh; decide

private theorem setWidth_shl_zext128 {w : Nat} (hw : w ≤ 128) (x : BitVec w) (s : Nat) :
    (x.zeroExtend 128 <<< s).setWidth w = x <<< s := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have hj128 : j < 128 := Nat.lt_of_lt_of_le hj hw
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, hj, hj128, decide_true, Bool.true_and]
  by_cases hlt : j < s
  · simp [hlt]
  · simp [hlt, show j - s < 128 by omega]

private theorem setWidth_ushr_zext128 {w : Nat} (hw : w ≤ 128) (x : BitVec w) (s : Nat) :
    (x.zeroExtend 128 >>> s).setWidth w = x >>> s := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have hj128 : j < 128 := Nat.lt_of_lt_of_le hj hw
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hj, decide_true, Bool.true_and]
  by_cases h1 : s + j < 128
  · simp [h1]
  · have h2 : ¬ (s + j < w) := by omega
    simp [h1, BitVec.getLsbD_of_ge x (s + j) (by omega)]

private theorem setWidth_sli_lane {w : Nat} (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64)
    (a d : BitVec w) (s : Nat) :
    let m : BitVec 128 := (((1#128 <<< w) - 1#128) <<< s) &&& ((1#128 <<< w) - 1#128)
    let sh : BitVec 128 := (a.zeroExtend 128 <<< s) &&& ((1#128 <<< w) - 1#128)
    ((d.zeroExtend 128 &&& ~~~m) ||| (sh &&& m)).setWidth w =
      (d &&& ~~~(BitVec.allOnes w <<< s)) ||| (a <<< s) := by
  have hw128 : w ≤ 128 := by rcases hw with rfl | rfl | rfl | rfl <;> decide
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have hj128 : j < 128 := Nat.lt_of_lt_of_le hj hw128
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes, hj, hj128, decide_true, Bool.true_and,
    laneMask_getLsbD hw]
  by_cases hlt : j < s
  · simp only [hlt, decide_true, Bool.not_true, Bool.false_and, Bool.not_false, Bool.and_true,
      Bool.or_false]
  · have hsubw : j - s < w := Nat.lt_of_le_of_lt (Nat.sub_le j s) hj
    have hsub128 : j - s < 128 := Nat.lt_of_lt_of_le hsubw hw128
    simp only [hlt, decide_false, Bool.not_false, Bool.true_and, hsubw, hsub128, decide_true,
      Bool.and_true, Bool.not_true, Bool.and_false, Bool.false_or]

private theorem setWidth_sri_lane {w : Nat} (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64)
    (a d : BitVec w) (s : Nat) :
    let m : BitVec 128 := ((1#128 <<< w) - 1#128) >>> s
    let sh : BitVec 128 := a.zeroExtend 128 >>> s
    ((d.zeroExtend 128 &&& ~~~m) ||| (sh &&& m)).setWidth w =
      (d &&& ~~~(BitVec.allOnes w >>> s)) ||| (a >>> s) := by
  have hw128 : w ≤ 128 := by rcases hw with rfl | rfl | rfl | rfl <;> omega
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have hj128 : j < 128 := Nat.lt_of_lt_of_le hj hw128
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes, hj, hj128, decide_true, Bool.true_and,
    laneMask_getLsbD hw]
  by_cases hlt : s + j < w
  · have h128 : s + j < 128 := by omega
    simp [hlt, h128]
  · simp [hlt, BitVec.getLsbD_of_ge a (s + j) (by omega)]

/-- `evalSimdImmShiftVal` for `SHL` (`op = false, opc = 01010`) reduces to `mapSimdLanes`. -/
theorem evalSimdImmShiftVal_shl_eq_map (q : Bool) (immh : BitVec 4) (immb : BitVec 3)
    (hvalid : !(immh.getLsbD 3 && !q)) (vn vd : BitVec 128) :
    let immhb := (immh ++ immb).toNat
    let esize := if immhb >= 64 then 64 else if immhb >= 32 then 32 else if immhb >= 16 then 16 else 8
    evalSimdImmShiftVal q false immh immb 0b01010#5 vn vd =
      mapSimdLanes q esize vn (fun lane => lane <<< (immhb - esize)) := by
  unfold evalSimdImmShiftVal
  dsimp only
  rw [hvalid]
  rfl

/-- `evalSimdImmShiftVal` for `USHR` (`op = true, opc = 00000`) reduces to `mapSimdLanes`. -/
theorem evalSimdImmShiftVal_ushr_eq_map (q : Bool) (immh : BitVec 4) (immb : BitVec 3)
    (hvalid : !(immh.getLsbD 3 && !q)) (vn vd : BitVec 128) :
    let immhb := (immh ++ immb).toNat
    let esize := if immhb >= 64 then 64 else if immhb >= 32 then 32 else if immhb >= 16 then 16 else 8
    evalSimdImmShiftVal q true immh immb 0b00000#5 vn vd =
      mapSimdLanes q esize vn (fun lane => lane >>> (2 * esize - immhb)) := by
  unfold evalSimdImmShiftVal
  dsimp only
  rw [hvalid]
  simp only [Bool.not_true, Bool.false_and, Bool.true_and, Bool.and_true, Bool.false_eq_true,
    show (0b00000#5 == 0b10100#5) = false by decide,
    show (0b00000#5 == 0b00000#5) = true by decide, ↓reduceIte]

/-- `evalSimdImmShiftVal` for `SSHR` (`op = false, opc = 00000`) reduces to `zipSimdLanes`. -/
theorem evalSimdImmShiftVal_sshr_eq_zip (q : Bool) (immh : BitVec 4) (immb : BitVec 3)
    (hvalid : !(immh.getLsbD 3 && !q)) (vn vd : BitVec 128) :
    let immhb := (immh ++ immb).toNat
    let esize := if immhb >= 64 then 64 else if immhb >= 32 then 32 else if immhb >= 16 then 16 else 8
    evalSimdImmShiftVal q false immh immb 0b00000#5 vn vd =
      zipSimdLanes q esize vn vd (fun lane _ =>
        intToSimdLane esize (aslRShr (simdLaneSInt esize lane) (2 * esize - immhb) false)) := by
  unfold evalSimdImmShiftVal
  dsimp only
  rw [hvalid]
  simp only [Bool.not_false, Bool.false_and, Bool.true_and, Bool.and_true, Bool.false_eq_true,
    show (0b00000#5 == 0b01010#5) = false by decide,
    show (0b00000#5 == 0b00000#5) = true by decide,
    show (0b00000#5 == 0b00010#5) = false by decide,
    show (0b00000#5 == 0b00100#5) = false by decide,
    show (0b00000#5 == 0b00110#5) = false by decide,
    Bool.true_or, Bool.false_or, ↓reduceIte]

/-- `evalSimdImmShiftVal` for `SSRA` (`op = false, opc = 00010`) reduces to `zipSimdLanes`. -/
theorem evalSimdImmShiftVal_ssra_eq_zip (q : Bool) (immh : BitVec 4) (immb : BitVec 3)
    (hvalid : !(immh.getLsbD 3 && !q)) (vn vd : BitVec 128) :
    let immhb := (immh ++ immb).toNat
    let esize := if immhb >= 64 then 64 else if immhb >= 32 then 32 else if immhb >= 16 then 16 else 8
    evalSimdImmShiftVal q false immh immb 0b00010#5 vn vd =
      zipSimdLanes q esize vn vd (fun lane acc =>
        acc + intToSimdLane esize (aslRShr (simdLaneSInt esize lane) (2 * esize - immhb) false)) := by
  unfold evalSimdImmShiftVal
  dsimp only
  rw [hvalid]
  simp only [Bool.not_false, Bool.false_and, Bool.true_and, Bool.and_true, Bool.false_eq_true,
    show (0b00010#5 == 0b01010#5) = false by decide,
    show (0b00010#5 == 0b00000#5) = false by decide,
    show (0b00010#5 == 0b00010#5) = true by decide,
    show (0b00010#5 == 0b00100#5) = false by decide,
    show (0b00010#5 == 0b00110#5) = false by decide,
    Bool.true_or, Bool.false_or, ↓reduceIte]

/-- `evalSimdImmShiftVal` for `USRA` (`op = true, opc = 00010`) reduces to `zipSimdLanes`. -/
theorem evalSimdImmShiftVal_usra_eq_zip (q : Bool) (immh : BitVec 4) (immb : BitVec 3)
    (hvalid : !(immh.getLsbD 3 && !q)) (vn vd : BitVec 128) :
    let immhb := (immh ++ immb).toNat
    let esize := if immhb >= 64 then 64 else if immhb >= 32 then 32 else if immhb >= 16 then 16 else 8
    evalSimdImmShiftVal q true immh immb 0b00010#5 vn vd =
      zipSimdLanes q esize vn vd (fun lane acc =>
        acc + intToSimdLane esize (aslRShr (simdLaneUInt esize lane) (2 * esize - immhb) false)) := by
  unfold evalSimdImmShiftVal
  dsimp only
  rw [hvalid]
  simp only [Bool.not_true, Bool.false_and, Bool.true_and, Bool.and_true, Bool.false_eq_true,
    show (0b00010#5 == 0b10100#5) = false by decide,
    show (0b00010#5 == 0b00000#5) = false by decide,
    show (0b00010#5 == 0b01000#5) = false by decide,
    show (0b00010#5 == 0b01010#5) = false by decide,
    show (0b00010#5 == 0b00010#5) = true by decide,
    show (0b00010#5 == 0b00100#5) = false by decide,
    show (0b00010#5 == 0b00110#5) = false by decide,
    Bool.true_or, Bool.false_or, ↓reduceIte]

/-- `evalSimdImmShiftVal` for `SLI` (`op = true, opc = 01010`) reduces to `zipSimdLanes`. -/
theorem evalSimdImmShiftVal_sli_eq_zip (q : Bool) (immh : BitVec 4) (immb : BitVec 3)
    (hvalid : !(immh.getLsbD 3 && !q)) (vn vd : BitVec 128) :
    let immhb := (immh ++ immb).toNat
    let esize := if immhb >= 64 then 64 else if immhb >= 32 then 32 else if immhb >= 16 then 16 else 8
    let laneMask : BitVec 128 := (1#128 <<< esize) - 1#128
    let s := immhb - esize
    evalSimdImmShiftVal q true immh immb 0b01010#5 vn vd =
      zipSimdLanes q esize vn vd (fun a d =>
        let m := (laneMask <<< s) &&& laneMask
        let sh := (a <<< s) &&& laneMask
        (d &&& ~~~m) ||| (sh &&& m)) := by
  unfold evalSimdImmShiftVal
  dsimp only
  rw [hvalid]
  simp only [Bool.not_true, Bool.false_and, Bool.true_and, Bool.and_true, Bool.false_eq_true,
    show (0b01010#5 == 0b10100#5) = false by decide,
    show (0b01010#5 == 0b00000#5) = false by decide,
    show (0b01010#5 == 0b01000#5) = false by decide,
    show (0b01010#5 == 0b01010#5) = true by decide,
    Bool.false_or, ↓reduceIte]

/-- `evalSimdImmShiftVal` for `SRI` (`op = true, opc = 01000`) reduces to `zipSimdLanes`. -/
theorem evalSimdImmShiftVal_sri_eq_zip (q : Bool) (immh : BitVec 4) (immb : BitVec 3)
    (hvalid : !(immh.getLsbD 3 && !q)) (vn vd : BitVec 128) :
    let immhb := (immh ++ immb).toNat
    let esize := if immhb >= 64 then 64 else if immhb >= 32 then 32 else if immhb >= 16 then 16 else 8
    let laneMask : BitVec 128 := (1#128 <<< esize) - 1#128
    let s := 2 * esize - immhb
    evalSimdImmShiftVal q true immh immb 0b01000#5 vn vd =
      zipSimdLanes q esize vn vd (fun a d =>
        let m := laneMask >>> s
        let sh := a >>> s
        (d &&& ~~~m) ||| (sh &&& m)) := by
  unfold evalSimdImmShiftVal
  dsimp only
  rw [hvalid]
  simp only [Bool.not_true, Bool.false_and, Bool.true_and, Bool.and_true,
    show (0b01000#5 == 0b10100#5) = false by decide,
    show (0b01000#5 == 0b00000#5) = false by decide,
    show (0b01000#5 == 0b01000#5) = true by decide,
    show (0b01000#5 == 0b01010#5) = false by decide,
    Bool.true_or, Bool.false_eq_true, ↓reduceIte]

/-- `evalSimdImmShiftVal` for `SHRN`/`SHRN2` (`op = false, opc = 10000`) reduces to `narrowSimdLanes`. -/
theorem evalSimdImmShiftVal_shrn_eq_narrow (q : Bool) (immh : BitVec 4) (immb : BitVec 3)
    (hhi : !immh.getLsbD 3) (vn vd : BitVec 128) :
    let immhb := (immh ++ immb).toNat
    let esize := if immhb >= 64 then 64 else if immhb >= 32 then 32 else if immhb >= 16 then 16 else 8
    evalSimdImmShiftVal q false immh immb 0b10000#5 vn vd =
      narrowSimdLanes q esize vd vn (fun wide =>
        intToSimdLane esize (aslRShr (simdLaneUInt (2 * esize) wide) (2 * esize - immhb) false)) := by
  unfold evalSimdImmShiftVal
  dsimp only
  rw [hhi]
  simp only [Bool.not_false, Bool.false_and, Bool.true_and, Bool.and_true, Bool.false_eq_true,
    show (0b10000#5 == 0b01010#5) = false by decide,
    show (0b10000#5 == 0b00000#5) = false by decide,
    show (0b10000#5 == 0b00010#5) = false by decide,
    show (0b10000#5 == 0b00100#5) = false by decide,
    show (0b10000#5 == 0b00110#5) = false by decide,
    show (0b10000#5 == 0b10000#5) = true by decide,
    show (0b10000#5 == 0b10001#5) = false by decide,
    show (0b10000#5).getLsbD 0 = false by decide,
    Bool.true_or, Bool.false_or, ↓reduceIte]

private theorem esize_of_immh_8 {immh : BitVec 4} (h : immh = 1#4) (immb : BitVec 3) :
    (if (immh ++ immb).toNat >= 64 then 64
     else if (immh ++ immb).toNat >= 32 then 32
     else if (immh ++ immb).toNat >= 16 then 16 else 8) = 8 := by
  subst h; rw [immhb_toNat]
  have h1 : (1#4).toNat = 1 := rfl
  have hlt16 : 1 * 8 + immb.toNat < 16 := mul_add_lt_mul (by decide : 1 < 2) immb.isLt
  rw [h1, ite_eq_right (Nat.not_le.mpr (Nat.lt_trans hlt16 (by decide))),
    ite_eq_right (Nat.not_le.mpr (Nat.lt_trans hlt16 (by decide))),
    ite_eq_right (Nat.not_le.mpr hlt16)]

private theorem esize_of_immh_16 {immh : BitVec 4} (hlo : 2 ≤ immh.toNat) (hhi : immh.toNat < 4)
    (immb : BitVec 3) :
    (if (immh ++ immb).toNat >= 64 then 64
     else if (immh ++ immb).toNat >= 32 then 32
     else if (immh ++ immb).toNat >= 16 then 16 else 8) = 16 := by
  rw [immhb_toNat]
  have hlt32 : immh.toNat * 8 + immb.toNat < 32 := mul_add_lt_mul hhi immb.isLt
  have hge16 : 16 ≤ immh.toNat * 8 + immb.toNat :=
    Nat.le_trans (Nat.mul_le_mul_right 8 hlo) (Nat.le_add_right _ _)
  rw [ite_eq_right (Nat.not_le.mpr (Nat.lt_trans hlt32 (by decide))),
    ite_eq_right (Nat.not_le.mpr hlt32), ite_eq_left hge16]

private theorem esize_of_immh_32 {immh : BitVec 4} (hlo : 4 ≤ immh.toNat) (hhi : immh.toNat < 8)
    (immb : BitVec 3) :
    (if (immh ++ immb).toNat >= 64 then 64
     else if (immh ++ immb).toNat >= 32 then 32
     else if (immh ++ immb).toNat >= 16 then 16 else 8) = 32 := by
  rw [immhb_toNat]
  have hlt64 : immh.toNat * 8 + immb.toNat < 64 := mul_add_lt_mul hhi immb.isLt
  have hge32 : 32 ≤ immh.toNat * 8 + immb.toNat :=
    Nat.le_trans (Nat.mul_le_mul_right 8 hlo) (Nat.le_add_right _ _)
  rw [ite_eq_right (Nat.not_le.mpr hlt64), ite_eq_left hge32]

private theorem esize_of_immh_64 {immh : BitVec 4} (hlo : 8 ≤ immh.toNat) (immb : BitVec 3) :
    (if (immh ++ immb).toNat >= 64 then 64
     else if (immh ++ immb).toNat >= 32 then 32
     else if (immh ++ immb).toNat >= 16 then 16 else 8) = 64 := by
  rw [immhb_toNat, ite_eq_left (Nat.le_trans (Nat.mul_le_mul_right 8 hlo) (Nat.le_add_right _ _))]

private theorem immhb_1_sub_8 (immb : BitVec 3) : (1#4 ++ immb).toNat - 8 = immb.toNat := by
  rw [immhb_toNat]; have h1 : (1#4).toNat = 1 := rfl
  rw [h1, Nat.one_mul, Nat.add_sub_cancel_left]

private theorem immhb_1_rshr (immb : BitVec 3) : 2 * 8 - (1#4 ++ immb).toNat = 8 - immb.toNat := by
  rw [immhb_toNat]; have h1 : (1#4).toNat = 1 := rfl; rw [h1]; omega

/-! ### 128-Bit `SHL`, `USHR`, `SSHR`, `SSRA`, `USRA` Pure Bridges & Shift-by-0 Identities -/

theorem evalSimdImmShiftVal_shl_16b (immb : BitVec 3) (vn vd : BitVec 128) :
    evalSimdImmShiftVal true false 1#4 immb 0b01010#5 vn vd =
      AtomSep.Pure.simdShl8 vn immb.toNat := by
  rw [evalSimdImmShiftVal_shl_eq_map true 1#4 immb (by decide), esize_of_immh_8 rfl immb, immhb_1_sub_8]
  apply AtomSep.Pure.eq_of_lane8_eq; intro i hi
  rw [AtomSep.Pure.lane8_simdShl8 _ _ hi, lane8_mapSimdLanes true _ _ hi]
  simp only [↓reduceIte, hi, BitVec.truncate]
  exact setWidth_shl_zext128 (by omega) _ _

theorem evalSimdImmShiftVal_shl_8h {immh : BitVec 4} (hlo : 2 ≤ immh.toNat) (hhi : immh.toNat < 4)
    (immb : BitVec 3) (vn vd : BitVec 128) :
    evalSimdImmShiftVal true false immh immb 0b01010#5 vn vd =
      AtomSep.Pure.simdShl16 vn ((immh ++ immb).toNat - 16) := by
  rw [evalSimdImmShiftVal_shl_eq_map true immh immb (by simp)]
  simp only [esize_of_immh_16 hlo hhi immb]
  apply AtomSep.Pure.eq_of_lane16_eq; intro i hi
  rw [AtomSep.Pure.lane16_simdShl16 _ _ hi, lane16_mapSimdLanes true _ _ hi]
  simp only [↓reduceIte, hi, BitVec.truncate]
  exact setWidth_shl_zext128 (by omega) _ _

theorem evalSimdImmShiftVal_shl_4s {immh : BitVec 4} (hlo : 4 ≤ immh.toNat) (hhi : immh.toNat < 8)
    (immb : BitVec 3) (vn vd : BitVec 128) :
    evalSimdImmShiftVal true false immh immb 0b01010#5 vn vd =
      AtomSep.Pure.simdShl32 vn ((immh ++ immb).toNat - 32) := by
  rw [evalSimdImmShiftVal_shl_eq_map true immh immb (by simp)]
  simp only [esize_of_immh_32 hlo hhi immb]
  apply AtomSep.Pure.eq_of_lane32_eq; intro i hi
  rw [AtomSep.Pure.lane32_simdShl32 _ _ hi, lane32_mapSimdLanes true _ _ hi]
  simp only [↓reduceIte, hi, BitVec.truncate]
  exact setWidth_shl_zext128 (by omega) _ _

theorem evalSimdImmShiftVal_shl_2d {immh : BitVec 4} (hlo : 8 ≤ immh.toNat)
    (immb : BitVec 3) (vn vd : BitVec 128) :
    evalSimdImmShiftVal true false immh immb 0b01010#5 vn vd =
      AtomSep.Pure.simdShl64 vn ((immh ++ immb).toNat - 64) := by
  rw [evalSimdImmShiftVal_shl_eq_map true immh immb (by simp)]
  simp only [esize_of_immh_64 hlo immb]
  apply AtomSep.Pure.eq_of_lane64_eq; intro i hi
  rw [AtomSep.Pure.lane64_simdShl64 _ _ hi, lane64_mapSimdLanes_true _ _ hi]
  exact setWidth_shl_zext128 (by omega) _ _

/-- `SHL` by 0 is the identity on 128-bit vectors (`16B` / `8H` / `4S` / `2D`). -/
@[simp] theorem evalSimdImmShiftVal_shl_zero_16b (vn vd : BitVec 128) :
    evalSimdImmShiftVal true false 1#4 0#3 0b01010#5 vn vd = vn := by
  rw [evalSimdImmShiftVal_shl_16b]
  apply AtomSep.Pure.eq_of_lane8_eq; intro i hi
  simp [hi]

@[simp] theorem evalSimdImmShiftVal_shl_zero_8h (vn vd : BitVec 128) :
    evalSimdImmShiftVal true false 2#4 0#3 0b01010#5 vn vd = vn := by
  rw [evalSimdImmShiftVal_shl_8h (by decide) (by decide)]
  apply AtomSep.Pure.eq_of_lane16_eq; intro i hi
  simp [hi]

@[simp] theorem evalSimdImmShiftVal_shl_zero_4s (vn vd : BitVec 128) :
    evalSimdImmShiftVal true false 4#4 0#3 0b01010#5 vn vd = vn := by
  rw [evalSimdImmShiftVal_shl_4s (by decide) (by decide)]
  apply AtomSep.Pure.eq_of_lane32_eq; intro i hi
  simp [hi]

@[simp] theorem evalSimdImmShiftVal_shl_zero_2d (vn vd : BitVec 128) :
    evalSimdImmShiftVal true false 8#4 0#3 0b01010#5 vn vd = vn := by
  rw [evalSimdImmShiftVal_shl_2d (by decide)]
  apply AtomSep.Pure.eq_of_lane64_eq; intro i hi
  simp [hi]

theorem evalSimdImmShiftVal_ushr_16b (immb : BitVec 3) (vn vd : BitVec 128) :
    evalSimdImmShiftVal true true 1#4 immb 0b00000#5 vn vd =
      AtomSep.Pure.simdUshr8 vn (8 - immb.toNat) := by
  rw [evalSimdImmShiftVal_ushr_eq_map true 1#4 immb (by decide), esize_of_immh_8 rfl immb, immhb_1_rshr]
  apply AtomSep.Pure.eq_of_lane8_eq; intro i hi
  rw [AtomSep.Pure.lane8_simdUshr8 _ _ hi, lane8_mapSimdLanes true _ _ hi]
  simp only [↓reduceIte, hi, BitVec.truncate]
  exact setWidth_ushr_zext128 (by omega) _ _

theorem evalSimdImmShiftVal_ushr_8h {immh : BitVec 4} (hlo : 2 ≤ immh.toNat) (hhi : immh.toNat < 4)
    (immb : BitVec 3) (vn vd : BitVec 128) :
    evalSimdImmShiftVal true true immh immb 0b00000#5 vn vd =
      AtomSep.Pure.simdUshr16 vn (32 - (immh ++ immb).toNat) := by
  rw [evalSimdImmShiftVal_ushr_eq_map true immh immb (by simp)]
  simp only [esize_of_immh_16 hlo hhi immb]
  apply AtomSep.Pure.eq_of_lane16_eq; intro i hi
  rw [AtomSep.Pure.lane16_simdUshr16 _ _ hi, lane16_mapSimdLanes true _ _ hi]
  simp only [↓reduceIte, hi, BitVec.truncate]
  exact setWidth_ushr_zext128 (by omega) _ _

theorem evalSimdImmShiftVal_ushr_4s {immh : BitVec 4} (hlo : 4 ≤ immh.toNat) (hhi : immh.toNat < 8)
    (immb : BitVec 3) (vn vd : BitVec 128) :
    evalSimdImmShiftVal true true immh immb 0b00000#5 vn vd =
      AtomSep.Pure.simdUshr32 vn (64 - (immh ++ immb).toNat) := by
  rw [evalSimdImmShiftVal_ushr_eq_map true immh immb (by simp)]
  simp only [esize_of_immh_32 hlo hhi immb]
  apply AtomSep.Pure.eq_of_lane32_eq; intro i hi
  rw [AtomSep.Pure.lane32_simdUshr32 _ _ hi, lane32_mapSimdLanes true _ _ hi]
  simp only [↓reduceIte, hi, BitVec.truncate]
  exact setWidth_ushr_zext128 (by omega) _ _

theorem evalSimdImmShiftVal_ushr_2d {immh : BitVec 4} (hlo : 8 ≤ immh.toNat)
    (immb : BitVec 3) (vn vd : BitVec 128) :
    evalSimdImmShiftVal true true immh immb 0b00000#5 vn vd =
      AtomSep.Pure.simdUshr64 vn (128 - (immh ++ immb).toNat) := by
  rw [evalSimdImmShiftVal_ushr_eq_map true immh immb (by simp)]
  simp only [esize_of_immh_64 hlo immb]
  apply AtomSep.Pure.eq_of_lane64_eq; intro i hi
  rw [AtomSep.Pure.lane64_simdUshr64 _ _ hi, lane64_mapSimdLanes_true _ _ hi]
  exact setWidth_ushr_zext128 (by omega) _ _

theorem evalSimdImmShiftVal_sshr_16b (immb : BitVec 3) (vn vd : BitVec 128) :
    evalSimdImmShiftVal true false 1#4 immb 0b00000#5 vn vd =
      AtomSep.Pure.simdSshr8 vn (8 - immb.toNat) := by
  rw [evalSimdImmShiftVal_sshr_eq_zip true 1#4 immb (by decide), esize_of_immh_8 rfl immb, immhb_1_rshr]
  exact AtomSep.zipSimdLanes_sshr_16b vn vd (8 - immb.toNat)

theorem evalSimdImmShiftVal_sshr_8h {immh : BitVec 4} (hlo : 2 ≤ immh.toNat) (hhi : immh.toNat < 4)
    (immb : BitVec 3) (vn vd : BitVec 128) :
    evalSimdImmShiftVal true false immh immb 0b00000#5 vn vd =
      AtomSep.Pure.simdSshr16 vn (32 - (immh ++ immb).toNat) := by
  rw [evalSimdImmShiftVal_sshr_eq_zip true immh immb (by simp)]
  simp only [esize_of_immh_16 hlo hhi immb]
  exact AtomSep.zipSimdLanes_sshr_8h vn vd (32 - (immh ++ immb).toNat)

theorem evalSimdImmShiftVal_sshr_4s {immh : BitVec 4} (hlo : 4 ≤ immh.toNat) (hhi : immh.toNat < 8)
    (immb : BitVec 3) (vn vd : BitVec 128) :
    evalSimdImmShiftVal true false immh immb 0b00000#5 vn vd =
      AtomSep.Pure.simdSshr32 vn (64 - (immh ++ immb).toNat) := by
  rw [evalSimdImmShiftVal_sshr_eq_zip true immh immb (by simp)]
  simp only [esize_of_immh_32 hlo hhi immb]
  exact AtomSep.zipSimdLanes_sshr_4s vn vd (64 - (immh ++ immb).toNat)

theorem evalSimdImmShiftVal_sshr_2d {immh : BitVec 4} (hlo : 8 ≤ immh.toNat)
    (immb : BitVec 3) (vn vd : BitVec 128) :
    evalSimdImmShiftVal true false immh immb 0b00000#5 vn vd =
      AtomSep.Pure.simdSshr64 vn (128 - (immh ++ immb).toNat) := by
  rw [evalSimdImmShiftVal_sshr_eq_zip true immh immb (by simp)]
  simp only [esize_of_immh_64 hlo immb]
  exact AtomSep.zipSimdLanes_sshr_2d vn vd (128 - (immh ++ immb).toNat)

theorem evalSimdImmShiftVal_ssra_16b (immb : BitVec 3) (vn vd : BitVec 128) :
    evalSimdImmShiftVal true false 1#4 immb 0b00010#5 vn vd =
      AtomSep.Pure.simdSsra8 vd vn (8 - immb.toNat) := by
  rw [evalSimdImmShiftVal_ssra_eq_zip true 1#4 immb (by decide), esize_of_immh_8 rfl immb, immhb_1_rshr]
  exact AtomSep.zipSimdLanes_ssra_16b vn vd (8 - immb.toNat)

theorem evalSimdImmShiftVal_ssra_8h {immh : BitVec 4} (hlo : 2 ≤ immh.toNat) (hhi : immh.toNat < 4)
    (immb : BitVec 3) (vn vd : BitVec 128) :
    evalSimdImmShiftVal true false immh immb 0b00010#5 vn vd =
      AtomSep.Pure.simdSsra16 vd vn (32 - (immh ++ immb).toNat) := by
  rw [evalSimdImmShiftVal_ssra_eq_zip true immh immb (by simp)]
  simp only [esize_of_immh_16 hlo hhi immb]
  exact AtomSep.zipSimdLanes_ssra_8h vn vd (32 - (immh ++ immb).toNat)

theorem evalSimdImmShiftVal_ssra_4s {immh : BitVec 4} (hlo : 4 ≤ immh.toNat) (hhi : immh.toNat < 8)
    (immb : BitVec 3) (vn vd : BitVec 128) :
    evalSimdImmShiftVal true false immh immb 0b00010#5 vn vd =
      AtomSep.Pure.simdSsra32 vd vn (64 - (immh ++ immb).toNat) := by
  rw [evalSimdImmShiftVal_ssra_eq_zip true immh immb (by simp)]
  simp only [esize_of_immh_32 hlo hhi immb]
  exact AtomSep.zipSimdLanes_ssra_4s vn vd (64 - (immh ++ immb).toNat)

theorem evalSimdImmShiftVal_ssra_2d {immh : BitVec 4} (hlo : 8 ≤ immh.toNat)
    (immb : BitVec 3) (vn vd : BitVec 128) :
    evalSimdImmShiftVal true false immh immb 0b00010#5 vn vd =
      AtomSep.Pure.simdSsra64 vd vn (128 - (immh ++ immb).toNat) := by
  rw [evalSimdImmShiftVal_ssra_eq_zip true immh immb (by simp)]
  simp only [esize_of_immh_64 hlo immb]
  exact AtomSep.zipSimdLanes_ssra_2d vn vd (128 - (immh ++ immb).toNat)

theorem evalSimdImmShiftVal_usra_16b (immb : BitVec 3) (vn vd : BitVec 128) :
    evalSimdImmShiftVal true true 1#4 immb 0b00010#5 vn vd =
      AtomSep.Pure.simdUsra8 vd vn (8 - immb.toNat) := by
  rw [evalSimdImmShiftVal_usra_eq_zip true 1#4 immb (by decide), esize_of_immh_8 rfl immb, immhb_1_rshr]
  exact AtomSep.zipSimdLanes_usra_16b vn vd (8 - immb.toNat)

theorem evalSimdImmShiftVal_usra_8h {immh : BitVec 4} (hlo : 2 ≤ immh.toNat) (hhi : immh.toNat < 4)
    (immb : BitVec 3) (vn vd : BitVec 128) :
    evalSimdImmShiftVal true true immh immb 0b00010#5 vn vd =
      AtomSep.Pure.simdUsra16 vd vn (32 - (immh ++ immb).toNat) := by
  rw [evalSimdImmShiftVal_usra_eq_zip true immh immb (by simp)]
  simp only [esize_of_immh_16 hlo hhi immb]
  exact AtomSep.zipSimdLanes_usra_8h vn vd (32 - (immh ++ immb).toNat)

theorem evalSimdImmShiftVal_usra_4s {immh : BitVec 4} (hlo : 4 ≤ immh.toNat) (hhi : immh.toNat < 8)
    (immb : BitVec 3) (vn vd : BitVec 128) :
    evalSimdImmShiftVal true true immh immb 0b00010#5 vn vd =
      AtomSep.Pure.simdUsra32 vd vn (64 - (immh ++ immb).toNat) := by
  rw [evalSimdImmShiftVal_usra_eq_zip true immh immb (by simp)]
  simp only [esize_of_immh_32 hlo hhi immb]
  exact AtomSep.zipSimdLanes_usra_4s vn vd (64 - (immh ++ immb).toNat)

theorem evalSimdImmShiftVal_usra_2d {immh : BitVec 4} (hlo : 8 ≤ immh.toNat)
    (immb : BitVec 3) (vn vd : BitVec 128) :
    evalSimdImmShiftVal true true immh immb 0b00010#5 vn vd =
      AtomSep.Pure.simdUsra64 vd vn (128 - (immh ++ immb).toNat) := by
  rw [evalSimdImmShiftVal_usra_eq_zip true immh immb (by simp)]
  simp only [esize_of_immh_64 hlo immb]
  exact AtomSep.zipSimdLanes_usra_2d vn vd (128 - (immh ++ immb).toNat)

/-! ### `SLI`, `SRI`, `SHRN`/`SHRN2`, `SSHLL`/`SSHLL2`, `USHLL`/`USHLL2` Lane Laws -/

theorem lane8_evalSimdImmShiftVal_sli (q : Bool) (immb : BitVec 3) (vn vd : BitVec 128)
    {i : Nat} (hi : i < 16) :
    AtomSep.Pure.lane8 (evalSimdImmShiftVal q true 1#4 immb 0b01010#5 vn vd) i =
      if i < (if q then 16 else 8) then
        (AtomSep.Pure.lane8 vd i &&& ~~~(BitVec.allOnes 8 <<< immb.toNat)) |||
          (AtomSep.Pure.lane8 vn i <<< immb.toNat)
      else 0#8 := by
  rw [evalSimdImmShiftVal_sli_eq_zip q 1#4 immb (by cases q <;> decide)]
  dsimp only
  rw [esize_of_immh_8 rfl immb, immhb_1_sub_8, lane8_zipSimdLanes q _ _ _ hi]
  by_cases hlt : i < (if q then 16 else 8)
  · simp only [hlt, ↓reduceIte, BitVec.truncate]
    exact setWidth_sli_lane (Or.inl rfl) _ _ _
  · simp [hlt]

theorem lane16_evalSimdImmShiftVal_sli (q : Bool) {immh : BitVec 4}
    (hlo : 2 ≤ immh.toNat) (hhi : immh.toNat < 4) (immb : BitVec 3) (vn vd : BitVec 128)
    {i : Nat} (hi : i < 8) :
    let s := (immh ++ immb).toNat - 16
    AtomSep.Pure.lane16 (evalSimdImmShiftVal q true immh immb 0b01010#5 vn vd) i =
      if i < (if q then 8 else 4) then
        (AtomSep.Pure.lane16 vd i &&& ~~~(BitVec.allOnes 16 <<< s)) |||
          (AtomSep.Pure.lane16 vn i <<< s)
      else 0#16 := by
  have h3 : immh.getLsbD 3 = false := by rw [immh_getLsbD_3]; simp; omega
  rw [evalSimdImmShiftVal_sli_eq_zip q immh immb (by rw [h3]; rfl)]
  dsimp only
  rw [esize_of_immh_16 hlo hhi immb, lane16_zipSimdLanes q _ _ _ hi]
  by_cases hlt : i < (if q then 8 else 4)
  · simp only [hlt, ↓reduceIte, BitVec.truncate]
    exact setWidth_sli_lane (Or.inr (Or.inl rfl)) _ _ _
  · simp [hlt]

theorem lane32_evalSimdImmShiftVal_sli (q : Bool) {immh : BitVec 4}
    (hlo : 4 ≤ immh.toNat) (hhi : immh.toNat < 8) (immb : BitVec 3) (vn vd : BitVec 128)
    {i : Nat} (hi : i < 4) :
    let s := (immh ++ immb).toNat - 32
    AtomSep.Pure.lane32 (evalSimdImmShiftVal q true immh immb 0b01010#5 vn vd) i =
      if i < (if q then 4 else 2) then
        (AtomSep.Pure.lane32 vd i &&& ~~~(BitVec.allOnes 32 <<< s)) |||
          (AtomSep.Pure.lane32 vn i <<< s)
      else 0#32 := by
  have h3 : immh.getLsbD 3 = false := by rw [immh_getLsbD_3]; simp; omega
  rw [evalSimdImmShiftVal_sli_eq_zip q immh immb (by rw [h3]; rfl)]
  dsimp only
  rw [esize_of_immh_32 hlo hhi immb, lane32_zipSimdLanes q _ _ _ hi]
  by_cases hlt : i < (if q then 4 else 2)
  · simp only [hlt, ↓reduceIte, BitVec.truncate]
    exact setWidth_sli_lane (Or.inr (Or.inr (Or.inl rfl))) _ _ _
  · simp [hlt]

theorem lane64_evalSimdImmShiftVal_sli {immh : BitVec 4}
    (hlo : 8 ≤ immh.toNat) (immb : BitVec 3) (vn vd : BitVec 128) {i : Nat} (hi : i < 2) :
    let s := (immh ++ immb).toNat - 64
    AtomSep.Pure.lane64 (evalSimdImmShiftVal true true immh immb 0b01010#5 vn vd) i =
      (AtomSep.Pure.lane64 vd i &&& ~~~(BitVec.allOnes 64 <<< s)) |||
        (AtomSep.Pure.lane64 vn i <<< s) := by
  rw [evalSimdImmShiftVal_sli_eq_zip true immh immb (by simp)]
  simp only [esize_of_immh_64 hlo immb]
  rw [lane64_zipSimdLanes_true _ _ _ hi]
  exact setWidth_sli_lane (Or.inr (Or.inr (Or.inr rfl))) _ _ _

/-- `SLI` with shift amount 0 overwrites `vd` with `vn` on 128-bit vectors. -/
@[simp] theorem evalSimdImmShiftVal_sli_zero_16b (vn vd : BitVec 128) :
    evalSimdImmShiftVal true true 1#4 0#3 0b01010#5 vn vd = vn := by
  apply AtomSep.Pure.eq_of_lane8_eq; intro i hi
  rw [lane8_evalSimdImmShiftVal_sli true 0#3 vn vd hi]; simp [hi]

@[simp] theorem evalSimdImmShiftVal_sli_zero_8h (vn vd : BitVec 128) :
    evalSimdImmShiftVal true true 2#4 0#3 0b01010#5 vn vd = vn := by
  apply AtomSep.Pure.eq_of_lane16_eq; intro i hi
  rw [lane16_evalSimdImmShiftVal_sli true (by decide) (by decide) 0#3 vn vd hi]; simp [hi]

@[simp] theorem evalSimdImmShiftVal_sli_zero_4s (vn vd : BitVec 128) :
    evalSimdImmShiftVal true true 4#4 0#3 0b01010#5 vn vd = vn := by
  apply AtomSep.Pure.eq_of_lane32_eq; intro i hi
  rw [lane32_evalSimdImmShiftVal_sli true (by decide) (by decide) 0#3 vn vd hi]; simp [hi]

@[simp] theorem evalSimdImmShiftVal_sli_zero_2d (vn vd : BitVec 128) :
    evalSimdImmShiftVal true true 8#4 0#3 0b01010#5 vn vd = vn := by
  apply AtomSep.Pure.eq_of_lane64_eq; intro i hi
  rw [lane64_evalSimdImmShiftVal_sli (by decide) 0#3 vn vd hi]; simp

theorem lane8_evalSimdImmShiftVal_sri (q : Bool) (immb : BitVec 3) (vn vd : BitVec 128)
    {i : Nat} (hi : i < 16) :
    let s := 8 - immb.toNat
    AtomSep.Pure.lane8 (evalSimdImmShiftVal q true 1#4 immb 0b01000#5 vn vd) i =
      if i < (if q then 16 else 8) then
        (AtomSep.Pure.lane8 vd i &&& ~~~(BitVec.allOnes 8 >>> s)) |||
          (AtomSep.Pure.lane8 vn i >>> s)
      else 0#8 := by
  rw [evalSimdImmShiftVal_sri_eq_zip q 1#4 immb (by cases q <;> decide)]
  dsimp only
  rw [esize_of_immh_8 rfl immb, immhb_1_rshr, lane8_zipSimdLanes q _ _ _ hi]
  by_cases hlt : i < (if q then 16 else 8)
  · simp only [hlt, ↓reduceIte, BitVec.truncate]
    exact setWidth_sri_lane (Or.inl rfl) _ _ _
  · simp [hlt]

theorem lane16_evalSimdImmShiftVal_sri (q : Bool) {immh : BitVec 4}
    (hlo : 2 ≤ immh.toNat) (hhi : immh.toNat < 4) (immb : BitVec 3) (vn vd : BitVec 128)
    {i : Nat} (hi : i < 8) :
    let s := 32 - (immh ++ immb).toNat
    AtomSep.Pure.lane16 (evalSimdImmShiftVal q true immh immb 0b01000#5 vn vd) i =
      if i < (if q then 8 else 4) then
        (AtomSep.Pure.lane16 vd i &&& ~~~(BitVec.allOnes 16 >>> s)) |||
          (AtomSep.Pure.lane16 vn i >>> s)
      else 0#16 := by
  have h3 : immh.getLsbD 3 = false := by rw [immh_getLsbD_3]; simp; omega
  rw [evalSimdImmShiftVal_sri_eq_zip q immh immb (by rw [h3]; rfl)]
  dsimp only
  rw [esize_of_immh_16 hlo hhi immb, lane16_zipSimdLanes q _ _ _ hi]
  by_cases hlt : i < (if q then 8 else 4)
  · simp only [hlt, ↓reduceIte, BitVec.truncate]
    exact setWidth_sri_lane (Or.inr (Or.inl rfl)) _ _ _
  · simp [hlt]

theorem lane32_evalSimdImmShiftVal_sri (q : Bool) {immh : BitVec 4}
    (hlo : 4 ≤ immh.toNat) (hhi : immh.toNat < 8) (immb : BitVec 3) (vn vd : BitVec 128)
    {i : Nat} (hi : i < 4) :
    let s := 64 - (immh ++ immb).toNat
    AtomSep.Pure.lane32 (evalSimdImmShiftVal q true immh immb 0b01000#5 vn vd) i =
      if i < (if q then 4 else 2) then
        (AtomSep.Pure.lane32 vd i &&& ~~~(BitVec.allOnes 32 >>> s)) |||
          (AtomSep.Pure.lane32 vn i >>> s)
      else 0#32 := by
  have h3 : immh.getLsbD 3 = false := by rw [immh_getLsbD_3]; simp; omega
  rw [evalSimdImmShiftVal_sri_eq_zip q immh immb (by rw [h3]; rfl)]
  dsimp only
  rw [esize_of_immh_32 hlo hhi immb, lane32_zipSimdLanes q _ _ _ hi]
  by_cases hlt : i < (if q then 4 else 2)
  · simp only [hlt, ↓reduceIte, BitVec.truncate]
    exact setWidth_sri_lane (Or.inr (Or.inr (Or.inl rfl))) _ _ _
  · simp [hlt]

theorem lane64_evalSimdImmShiftVal_sri {immh : BitVec 4}
    (hlo : 8 ≤ immh.toNat) (immb : BitVec 3) (vn vd : BitVec 128) {i : Nat} (hi : i < 2) :
    let s := 128 - (immh ++ immb).toNat
    AtomSep.Pure.lane64 (evalSimdImmShiftVal true true immh immb 0b01000#5 vn vd) i =
      (AtomSep.Pure.lane64 vd i &&& ~~~(BitVec.allOnes 64 >>> s)) |||
        (AtomSep.Pure.lane64 vn i >>> s) := by
  rw [evalSimdImmShiftVal_sri_eq_zip true immh immb (by simp)]
  dsimp only
  rw [esize_of_immh_64 hlo immb, lane64_zipSimdLanes_true _ _ _ hi]
  exact setWidth_sri_lane (Or.inr (Or.inr (Or.inr rfl))) _ _ _

/-- `SHRN` / `SHRN2` bridges to `AtomSep.Pure.simdShrn*` / `simdShrn2_*`. -/
theorem evalSimdImmShiftVal_shrn_8b (immb : BitVec 3) (vn vd : BitVec 128) :
    evalSimdImmShiftVal false false 1#4 immb 0b10000#5 vn vd =
      AtomSep.Pure.simdShrn8 vn (8 - immb.toNat) := by
  rw [evalSimdImmShiftVal_shrn_eq_narrow false 1#4 immb (by decide), esize_of_immh_8 rfl immb, immhb_1_rshr]
  exact AtomSep.narrowSimdLanes_shrn_8b vd vn (8 - immb.toNat)

theorem evalSimdImmShiftVal_shrn2_16b (immb : BitVec 3) (vn vd : BitVec 128) :
    evalSimdImmShiftVal true false 1#4 immb 0b10000#5 vn vd =
      AtomSep.Pure.simdShrn2_8 vd vn (8 - immb.toNat) := by
  rw [evalSimdImmShiftVal_shrn_eq_narrow true 1#4 immb (by decide), esize_of_immh_8 rfl immb, immhb_1_rshr]
  exact AtomSep.narrowSimdLanes_shrn2_16b vd vn (8 - immb.toNat)

theorem evalSimdImmShiftVal_shrn_4h {immh : BitVec 4} (hlo : 2 ≤ immh.toNat) (hhi : immh.toNat < 4)
    (immb : BitVec 3) (vn vd : BitVec 128) :
    evalSimdImmShiftVal false false immh immb 0b10000#5 vn vd =
      AtomSep.Pure.simdShrn16 vn (32 - (immh ++ immb).toNat) := by
  have h3 : immh.getLsbD 3 = false := by rw [immh_getLsbD_3]; simp; omega
  rw [evalSimdImmShiftVal_shrn_eq_narrow false immh immb (by rw [h3]; rfl), esize_of_immh_16 hlo hhi immb]
  exact AtomSep.narrowSimdLanes_shrn_4h vd vn (32 - (immh ++ immb).toNat)

theorem evalSimdImmShiftVal_shrn2_8h {immh : BitVec 4} (hlo : 2 ≤ immh.toNat) (hhi : immh.toNat < 4)
    (immb : BitVec 3) (vn vd : BitVec 128) :
    evalSimdImmShiftVal true false immh immb 0b10000#5 vn vd =
      AtomSep.Pure.simdShrn2_16 vd vn (32 - (immh ++ immb).toNat) := by
  have h3 : immh.getLsbD 3 = false := by rw [immh_getLsbD_3]; simp; omega
  rw [evalSimdImmShiftVal_shrn_eq_narrow true immh immb (by rw [h3]; rfl), esize_of_immh_16 hlo hhi immb]
  exact AtomSep.narrowSimdLanes_shrn2_8h vd vn (32 - (immh ++ immb).toNat)

theorem evalSimdImmShiftVal_shrn_2s {immh : BitVec 4} (hlo : 4 ≤ immh.toNat) (hhi : immh.toNat < 8)
    (immb : BitVec 3) (vn vd : BitVec 128) :
    evalSimdImmShiftVal false false immh immb 0b10000#5 vn vd =
      AtomSep.Pure.simdShrn32 vn (64 - (immh ++ immb).toNat) := by
  have h3 : immh.getLsbD 3 = false := by rw [immh_getLsbD_3]; simp; omega
  rw [evalSimdImmShiftVal_shrn_eq_narrow false immh immb (by rw [h3]; rfl), esize_of_immh_32 hlo hhi immb]
  exact AtomSep.narrowSimdLanes_shrn_2s vd vn (64 - (immh ++ immb).toNat)

theorem evalSimdImmShiftVal_shrn2_4s {immh : BitVec 4} (hlo : 4 ≤ immh.toNat) (hhi : immh.toNat < 8)
    (immb : BitVec 3) (vn vd : BitVec 128) :
    evalSimdImmShiftVal true false immh immb 0b10000#5 vn vd =
      AtomSep.Pure.simdShrn2_32 vd vn (64 - (immh ++ immb).toNat) := by
  have h3 : immh.getLsbD 3 = false := by rw [immh_getLsbD_3]; simp; omega
  rw [evalSimdImmShiftVal_shrn_eq_narrow true immh immb (by rw [h3]; rfl), esize_of_immh_32 hlo hhi immb]
  exact AtomSep.narrowSimdLanes_shrn2_4s vd vn (64 - (immh ++ immb).toNat)

private theorem setWidth_ofInt_128_eq {d : Nat} (hd : d ≤ 128) (z : Int) :
    (BitVec.ofInt 128 z).setWidth d = BitVec.ofInt d z := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  have hdvd : ((2 ^ d : Nat) : Int) ∣ ((2 ^ 128 : Nat) : Int) :=
    Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 hd)
  have hpos : (0 : Int) < ((2 ^ d : Nat) : Int) := Int.ofNat_lt.mpr (Nat.two_pow_pos d)
  have hmod : (z % ((2 ^ 128 : Nat) : Int)) % ((2 ^ d : Nat) : Int) = z % ((2 ^ d : Nat) : Int) :=
    Int.emod_emod_of_dvd z hdvd
  have hnn1 : 0 ≤ z % ((2 ^ 128 : Nat) : Int) := Int.emod_nonneg z (by decide)
  have hnn2 : 0 ≤ z % ((2 ^ d : Nat) : Int) := Int.emod_nonneg z (Int.ne_of_gt hpos)
  have hcast : (((z % ((2 ^ 128 : Nat) : Int)).toNat % 2 ^ d : Nat) : Int) =
      z % ((2 ^ d : Nat) : Int) := by
    rw [Int.natCast_emod, Int.toNat_of_nonneg hnn1, hmod]
  have h3 : ((z % ((2 ^ d : Nat) : Int)).toNat : Int) = z % ((2 ^ d : Nat) : Int) :=
    Int.toNat_of_nonneg hnn2
  exact Int.ofNat.inj (hcast.trans h3.symm)

private theorem setWidth_intToSimdLane_eq {w : Nat} (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) (z : Int) :
    (intToSimdLane w z).setWidth w = BitVec.ofInt w z := by
  unfold intToSimdLane
  rw [truncate_and_laneMask hw]
  exact setWidth_ofInt_128_eq (by rcases hw with rfl | rfl | rfl | rfl <;> decide) z

private theorem ofInt_mul_pow2 {w : Nat} (z : Int) (s : Nat) :
    BitVec.ofInt w (z * Int.ofNat (1 <<< s)) = BitVec.ofInt w z <<< s := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, BitVec.toNat_shiftLeft]
  have hpow : (1 <<< s : Nat) = 2 ^ s := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hpow, Nat.shiftLeft_eq]
  have hpos : (0 : Int) < ((2 ^ w : Nat) : Int) := Int.ofNat_lt.mpr (Nat.two_pow_pos w)
  have hne : ((2 ^ w : Nat) : Int) ≠ 0 := Int.ne_of_gt hpos
  have hnn1 : 0 ≤ z % ((2 ^ w : Nat) : Int) := Int.emod_nonneg z hne
  have hnn2 : 0 ≤ (z * ((2 ^ s : Nat) : Int)) % ((2 ^ w : Nat) : Int) := Int.emod_nonneg _ hne
  have hmod : (z * ((2 ^ s : Nat) : Int)) % ((2 ^ w : Nat) : Int) =
      ((z % ((2 ^ w : Nat) : Int)) * ((2 ^ s : Nat) : Int)) % ((2 ^ w : Nat) : Int) := by
    calc (z * ((2 ^ s : Nat) : Int)) % ((2 ^ w : Nat) : Int)
      _ = ((z % ((2 ^ w : Nat) : Int)) * (((2 ^ s : Nat) : Int) % ((2 ^ w : Nat) : Int))) % ((2 ^ w : Nat) : Int) :=
          Int.mul_emod _ _ _
      _ = (((z % ((2 ^ w : Nat) : Int)) % ((2 ^ w : Nat) : Int)) * (((2 ^ s : Nat) : Int) % ((2 ^ w : Nat) : Int))) % ((2 ^ w : Nat) : Int) := by
          rw [Int.emod_emod_of_dvd z (Int.dvd_refl _)]
      _ = ((z % ((2 ^ w : Nat) : Int)) * ((2 ^ s : Nat) : Int)) % ((2 ^ w : Nat) : Int) :=
          (Int.mul_emod _ _ _).symm
  have hcast : ((((z % ((2 ^ w : Nat) : Int)).toNat * 2 ^ s) % 2 ^ w : Nat) : Int) =
      ((z % ((2 ^ w : Nat) : Int)) * ((2 ^ s : Nat) : Int)) % ((2 ^ w : Nat) : Int) := by
    rw [Int.natCast_emod, Int.natCast_mul, Int.toNat_of_nonneg hnn1]
  have hcast2 : (((z * ((2 ^ s : Nat) : Int)) % ((2 ^ w : Nat) : Int)).toNat : Int) =
      (z * ((2 ^ s : Nat) : Int)) % ((2 ^ w : Nat) : Int) := Int.toNat_of_nonneg hnn2
  have heq : (((z * Int.ofNat (2 ^ s)) % ((2 ^ w : Nat) : Int)).toNat : Int) =
      ((((z % ((2 ^ w : Nat) : Int)).toNat * 2 ^ s) % 2 ^ w : Nat) : Int) := by
    change (((z * ((2 ^ s : Nat) : Int)) % ((2 ^ w : Nat) : Int)).toNat : Int) = _
    exact hcast2.trans (hmod.trans hcast.symm)
  exact Int.ofNat.inj heq

private theorem ofInt_toInt_signExtend {w d : Nat} (hw : 0 < w) (hwd : w ≤ d) (x : BitVec w) :
    BitVec.ofInt d x.toInt = x.signExtend d := by
  apply BitVec.eq_of_toInt_eq
  have hd : 0 < d := Nat.lt_of_lt_of_le hw hwd
  have hpow : ((2 ^ (w - 1) : Nat) : Int) ≤ ((2 ^ (d - 1) : Nat) : Int) :=
    Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right hwd 1))
  have hpow' : (2 ^ (w - 1) : Int) ≤ (2 ^ (d - 1) : Int) := by
    rw [Int.natCast_pow, Int.natCast_pow] at hpow
    exact hpow
  have h2d_nat : 2 ^ d = 2 * 2 ^ (d - 1) := by
    conv => lhs; rw [← Nat.sub_add_cancel hd]
    rw [Nat.pow_succ']
  have h2d : ((2 ^ d : Nat) : Int) = 2 * (2 ^ (d - 1) : Int) := by
    rw [h2d_nat, Int.natCast_mul, Int.natCast_pow]; rfl
  have hdiv : ((2 ^ d : Nat) : Int) / 2 = (2 ^ (d - 1) : Int) := by
    rw [h2d, Int.mul_ediv_cancel_left _ (by decide)]
  have hdiv1 : (((2 ^ d : Nat) : Int) + 1) / 2 = (2 ^ (d - 1) : Int) := by
    rw [h2d, Int.mul_add_ediv_left _ _ (by decide)]
    exact Int.add_zero _
  have hlo : -(((2 ^ d : Nat) : Int) / 2) ≤ x.toInt := by
    rw [hdiv]
    exact Int.le_trans (Int.neg_le_neg hpow') (BitVec.le_toInt x)
  have hhi : x.toInt < (((2 ^ d : Nat) : Int) + 1) / 2 := by
    rw [hdiv1]
    exact Int.lt_of_lt_of_le (@BitVec.toInt_lt w x) hpow'
  rw [BitVec.toInt_signExtend_of_le hwd, BitVec.toInt_ofInt, Int.bmod_eq_of_le hlo hhi]

private theorem lane_half_eq_generic {w d : Nat} (hwd : d * w = 64)
    (L : BitVec 128 → Nat → BitVec w)
    (hL : ∀ v i k, k < w → (L v i).getLsbD k = v.getLsbD (i * w + k))
    (q : Bool) (vn : BitVec 128) {i : Nat} (hi : i < d) :
    L (if q then vn >>> 64 else (vn.truncate 64).zeroExtend 128) i =
      L vn (i + if q then d else 0) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  cases q
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, Nat.add_zero,
      hL _ i k hk, hL _ i k hk, BitVec.getLsbD_setWidth, BitVec.truncate, BitVec.getLsbD_setWidth]
    have h64 : i * w + k < 64 := Nat.lt_of_lt_of_eq (mul_add_lt_mul hi hk) hwd
    have h128 : i * w + k < 128 := Nat.lt_trans h64 (by decide)
    rw [decide_eq_true h128, decide_eq_true h64, Bool.true_and, Bool.true_and]
  · rw [ite_eq_left rfl, ite_eq_left rfl, hL _ i k hk, hL _ (i + d) k hk,
      BitVec.getLsbD_ushiftRight, Nat.add_mul, hwd, Nat.add_comm (i * w) 64, Nat.add_assoc]

private theorem lane8_half_eq (q : Bool) (vn : BitVec 128) {i : Nat} (hi : i < 8) :
    AtomSep.Pure.lane8 (if q then vn >>> 64 else (vn.truncate 64).zeroExtend 128) i =
      AtomSep.Pure.lane8 vn (i + if q then 8 else 0) :=
  lane_half_eq_generic rfl AtomSep.Pure.lane8 (fun v i k hk => AtomSep.Pure.getLsbD_lane8 v i k hk) q vn hi

private theorem lane16_half_eq (q : Bool) (vn : BitVec 128) {i : Nat} (hi : i < 4) :
    AtomSep.Pure.lane16 (if q then vn >>> 64 else (vn.truncate 64).zeroExtend 128) i =
      AtomSep.Pure.lane16 vn (i + if q then 4 else 0) :=
  lane_half_eq_generic rfl AtomSep.Pure.lane16 (fun v i k hk => AtomSep.Pure.getLsbD_lane16 v i k hk) q vn hi

private theorem lane32_half_eq (q : Bool) (vn : BitVec 128) {i : Nat} (hi : i < 2) :
    AtomSep.Pure.lane32 (if q then vn >>> 64 else (vn.truncate 64).zeroExtend 128) i =
      AtomSep.Pure.lane32 vn (i + if q then 2 else 0) :=
  lane_half_eq_generic rfl AtomSep.Pure.lane32 (fun v i k hk => AtomSep.Pure.getLsbD_lane32 v i k hk) q vn hi

private theorem foldl_intToSimdLane_16 (n : Nat) (g : Nat → Int) :
    (List.range n).foldl (fun acc e => acc ||| (intToSimdLane 16 (g e) <<< (e * 16))) 0#128 =
      (List.range n).foldl (fun acc e =>
        acc ||| (((intToSimdLane 16 (g e)) &&& 0xffff#128) <<< (e * 16))) 0#128 := by
  have hm : ∀ z : Int, intToSimdLane 16 z &&& 0xffff#128 = intToSimdLane 16 z := by
    intro z; unfold intToSimdLane
    have : ((1#128 <<< 16) - 1#128 : BitVec 128) = 0xffff#128 := by decide
    rw [this, BitVec.and_assoc, BitVec.and_self]
  simp only [hm]

private theorem foldl_intToSimdLane_32 (n : Nat) (g : Nat → Int) :
    (List.range n).foldl (fun acc e => acc ||| (intToSimdLane 32 (g e) <<< (e * 32))) 0#128 =
      (List.range n).foldl (fun acc e =>
        acc ||| (((intToSimdLane 32 (g e)) &&& 0xffffffff#128) <<< (e * 32))) 0#128 := by
  have hm : ∀ z : Int, intToSimdLane 32 z &&& 0xffffffff#128 = intToSimdLane 32 z := by
    intro z; unfold intToSimdLane
    have : ((1#128 <<< 32) - 1#128 : BitVec 128) = 0xffffffff#128 := by decide
    rw [this, BitVec.and_assoc, BitVec.and_self]
  simp only [hm]

private theorem foldl_intToSimdLane_64 (n : Nat) (g : Nat → Int) :
    (List.range n).foldl (fun acc e => acc ||| (intToSimdLane 64 (g e) <<< (e * 64))) 0#128 =
      (List.range n).foldl (fun acc e =>
        acc ||| (((intToSimdLane 64 (g e)) &&& 0xffffffffffffffff#128) <<< (e * 64))) 0#128 := by
  have hm : ∀ z : Int, intToSimdLane 64 z &&& 0xffffffffffffffff#128 = intToSimdLane 64 z := by
    intro z; unfold intToSimdLane
    have : ((1#128 <<< 64) - 1#128 : BitVec 128) = 0xffffffffffffffff#128 := by decide
    rw [this, BitVec.and_assoc, BitVec.and_self]
  simp only [hm]

private theorem evalSimdImmShiftVal_sshll_eq_foldl (q : Bool) (immh : BitVec 4) (immb : BitVec 3)
    (hhi : !immh.getLsbD 3) (vn vd : BitVec 128) :
    let immhb := (immh ++ immb).toNat
    let esize := if immhb >= 64 then 64 else if immhb >= 32 then 32 else if immhb >= 16 then 16 else 8
    let half : BitVec 128 := if q then vn >>> 64 else (vn.truncate 64).zeroExtend 128
    evalSimdImmShiftVal q false immh immb 0b10100#5 vn vd =
      (List.range (64 / esize)).foldl (fun acc e =>
        let lane := getSimdLane half esize e
        let sVal := (simdLaneSInt esize lane) * Int.ofNat (1 <<< (immhb - esize))
        let wide := intToSimdLane (2 * esize) sVal
        acc ||| (wide <<< (e * (2 * esize)))) 0#128 := by
  unfold evalSimdImmShiftVal
  dsimp only
  rw [hhi]
  simp only [Bool.not_false, Bool.false_and, Bool.true_and, Bool.and_true, Bool.false_eq_true,
    show (0b10100#5 == 0b01010#5) = false by decide,
    show (0b10100#5 == 0b00000#5) = false by decide,
    show (0b10100#5 == 0b00010#5) = false by decide,
    show (0b10100#5 == 0b00100#5) = false by decide,
    show (0b10100#5 == 0b00110#5) = false by decide,
    show (0b10100#5 == 0b10000#5) = false by decide,
    show (0b10100#5 == 0b10001#5) = false by decide,
    show (0b10100#5 == 0b10100#5) = true by decide,
    Bool.false_or, ↓reduceIte]

/-- `SSHLL` / `SSHLL2` (`8 -> 16`, `op = false, opc = 10100, immh = 1#4`) lane law. -/
theorem lane16_evalSimdImmShiftVal_sshll_8h (q : Bool) (immb : BitVec 3) (vn vd : BitVec 128)
    {i : Nat} (hi : i < 8) :
    AtomSep.Pure.lane16 (evalSimdImmShiftVal q false 1#4 immb 0b10100#5 vn vd) i =
      (AtomSep.Pure.lane8 vn (i + if q then 8 else 0)).signExtend 16 <<< immb.toNat := by
  rw [evalSimdImmShiftVal_sshll_eq_foldl q 1#4 immb (by decide)]
  dsimp only
  rw [esize_of_immh_8 rfl immb, immhb_1_sub_8]
  change AtomSep.Pure.lane16
    ((List.range 8).foldl (fun acc e => acc ||| (intToSimdLane 16 _ <<< (e * 16))) 0#128) i = _
  rw [foldl_intToSimdLane_16, AtomSep.lane16_foldl_range 8 _ hi]
  simp only [hi, ↓reduceIte, setWidth_intToSimdLane_eq (Or.inr (Or.inl rfl)), ofInt_mul_pow2]
  have hlane : getSimdLane (if q then vn >>> 64 else (vn.truncate 64).zeroExtend 128) 8 i =
      (((if q then vn >>> 64 else (vn.truncate 64).zeroExtend 128) >>> (i * 8)) &&& 0xff#128) := by
    unfold getSimdLane; rfl
  rw [hlane, AtomSep.simdLaneSInt8_eq_sLane8]
  unfold AtomSep.Pure.sLane8
  rw [lane8_half_eq q vn hi, ofInt_toInt_signExtend (by omega) (by omega)]

/-- `SSHLL` / `SSHLL2` (`16 -> 32`, `op = false, opc = 10100, 2 ≤ immh < 4`) lane law. -/
theorem lane32_evalSimdImmShiftVal_sshll_4s (q : Bool) {immh : BitVec 4}
    (hlo : 2 ≤ immh.toNat) (hhi : immh.toNat < 4) (immb : BitVec 3) (vn vd : BitVec 128)
    {i : Nat} (hi : i < 4) :
    AtomSep.Pure.lane32 (evalSimdImmShiftVal q false immh immb 0b10100#5 vn vd) i =
      (AtomSep.Pure.lane16 vn (i + if q then 4 else 0)).signExtend 32 <<< ((immh ++ immb).toNat - 16) := by
  have h3 : immh.getLsbD 3 = false := by rw [immh_getLsbD_3]; simp; omega
  rw [evalSimdImmShiftVal_sshll_eq_foldl q immh immb (by rw [h3]; rfl)]
  dsimp only
  rw [esize_of_immh_16 hlo hhi immb]
  change AtomSep.Pure.lane32
    ((List.range 4).foldl (fun acc e => acc ||| (intToSimdLane 32 _ <<< (e * 32))) 0#128) i = _
  rw [foldl_intToSimdLane_32, AtomSep.lane32_foldl_range 4 _ hi]
  simp only [hi, ↓reduceIte, setWidth_intToSimdLane_eq (Or.inr (Or.inr (Or.inl rfl))), ofInt_mul_pow2]
  have hlane : getSimdLane (if q then vn >>> 64 else (vn.truncate 64).zeroExtend 128) 16 i =
      (((if q then vn >>> 64 else (vn.truncate 64).zeroExtend 128) >>> (i * 16)) &&& 0xffff#128) := by
    unfold getSimdLane; rfl
  rw [hlane, AtomSep.simdLaneSInt16_eq_sLane16]
  unfold AtomSep.Pure.sLane16
  rw [lane16_half_eq q vn hi, ofInt_toInt_signExtend (by omega) (by omega)]

/-- `SSHLL` / `SSHLL2` (`32 -> 64`, `op = false, opc = 10100, 4 ≤ immh < 8`) lane law. -/
theorem lane64_evalSimdImmShiftVal_sshll_2d (q : Bool) {immh : BitVec 4}
    (hlo : 4 ≤ immh.toNat) (hhi : immh.toNat < 8) (immb : BitVec 3) (vn vd : BitVec 128)
    {i : Nat} (hi : i < 2) :
    AtomSep.Pure.lane64 (evalSimdImmShiftVal q false immh immb 0b10100#5 vn vd) i =
      (AtomSep.Pure.lane32 vn (i + if q then 2 else 0)).signExtend 64 <<< ((immh ++ immb).toNat - 32) := by
  have h3 : immh.getLsbD 3 = false := by rw [immh_getLsbD_3]; simp; omega
  rw [evalSimdImmShiftVal_sshll_eq_foldl q immh immb (by rw [h3]; rfl)]
  dsimp only
  rw [esize_of_immh_32 hlo hhi immb]
  change AtomSep.Pure.lane64
    ((List.range 2).foldl (fun acc e => acc ||| (intToSimdLane 64 _ <<< (e * 64))) 0#128) i = _
  rw [foldl_intToSimdLane_64, AtomSep.lane64_foldl_range 2 _ hi]
  simp only [hi, ↓reduceIte, setWidth_intToSimdLane_eq (Or.inr (Or.inr (Or.inr rfl))), ofInt_mul_pow2]
  have hlane : getSimdLane (if q then vn >>> 64 else (vn.truncate 64).zeroExtend 128) 32 i =
      (((if q then vn >>> 64 else (vn.truncate 64).zeroExtend 128) >>> (i * 32)) &&& 0xffffffff#128) := by
    unfold getSimdLane; rfl
  rw [hlane, AtomSep.simdLaneSInt32_eq_sLane32]
  unfold AtomSep.Pure.sLane32
  rw [lane32_half_eq q vn hi, ofInt_toInt_signExtend (by omega) (by omega)]

private theorem forIn_range_eq_foldl {α : Type} (n : Nat) (init : α) (step : Nat → α → α) :
    Id.run (forIn (m := Id) [0:n] init (fun i acc => Pure.pure (ForInStep.yield (step i acc)))) =
      (List.range n).foldl (fun acc i => step i acc) init := by
  change forIn (m := Id) [0:n] init (fun i acc => Pure.pure (ForInStep.yield (step i acc))) = _
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hr : List.range' [0:n].start [0:n].size [0:n].step = List.range n := by
    simp [Std.Legacy.Range.size, List.range_eq_range']
  rw [hr]
  generalize List.range n = xs
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forIn_cons, List.foldl_cons]
    exact ih (step x init)

private theorem foldl_congr {α β : Type} (xs : List β) (init : α) (f g : α → β → α)
    (h : ∀ acc x, f acc x = g acc x) :
    xs.foldl f init = xs.foldl g init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, h]; exact ih _

private theorem ushll_wide_mask {w : Nat} (hw : w = 8 ∨ w = 16 ∨ w = 32)
    (half : BitVec 64) (i s : Nat) (hs : s < w) :
    let m64 : BitVec 64 := (1#64 <<< w) - 1#64
    let m128 : BitVec 128 := (1#128 <<< (2 * w)) - 1#128
    ((((half >>> (i * w)) &&& m64).zeroExtend 128) <<< s) &&& m128 =
      (((half >>> (i * w)) &&& m64).zeroExtend 128) <<< s := by
  have hw64 : w < 64 := by rcases hw with rfl | rfl | rfl <;> decide
  have hw2 : 2 * w < 128 := by rcases hw with rfl | rfl | rfl <;> decide
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_and, bitMask_getLsbD (n := 128) hw2 k]
  by_cases hk2 : k < 2 * w
  · rw [decide_eq_true hk2, Bool.and_true]
  · rw [decide_eq_false hk2, Bool.and_false, BitVec.getLsbD_shiftLeft, decide_eq_true hk, Bool.true_and]
    by_cases hks : k < s
    · rw [decide_eq_true hks, Bool.not_true, Bool.false_and]
    · rw [decide_eq_false hks, Bool.not_false, Bool.true_and,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_and, bitMask_getLsbD (n := 64) hw64]
      have hge : ¬ (k - s < w) := fun h => hk2 (by
        rw [← Nat.sub_add_cancel (Nat.not_lt.mp hks), Nat.two_mul]
        exact Nat.add_lt_add h hs)
      rw [decide_eq_false hge, Bool.and_false, Bool.and_false]

private theorem ushll_lane_eq {w : Nat} (hw : w = 8 ∨ w = 16 ∨ w = 32)
    (q : Bool) (vn : BitVec 128) (i s : Nat) (hi : i < 64 / w) :
    let half : BitVec 64 := if q then vn.extractLsb' 64 64 else vn.truncate 64
    let m64 : BitVec 64 := (1#64 <<< w) - 1#64
    ((((half >>> (i * w)) &&& m64).zeroExtend 128) <<< s).setWidth (2 * w) =
      (vn.extractLsb' ((i + if q then 64 / w else 0) * w) w).zeroExtend (2 * w) <<< s := by
  have hw64 : w < 64 := by rcases hw with rfl | rfl | rfl <;> decide
  have hw2 : 2 * w < 128 := by rcases hw with rfl | rfl | rfl <;> decide
  have hm64 : ∀ j : Nat, (((1#64 <<< w) - 1#64 : BitVec 64)).getLsbD j = decide (j < w) :=
    fun j => bitMask_getLsbD (n := 64) hw64 j
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hk128 : k < 128 := Nat.lt_trans hk hw2
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft,
    decide_eq_true hk, decide_eq_true hk128, Bool.true_and, Bool.true_and]
  by_cases hks : k < s
  · rw [decide_eq_true hks, Bool.not_true, Bool.false_and, Bool.false_and]
  · rw [decide_eq_false hks, Bool.not_false, Bool.true_and, Bool.true_and]
    have hsub128 : k - s < 128 := Nat.lt_of_le_of_lt (Nat.sub_le k s) hk128
    by_cases hsubw : k - s < w
    · have hlt2w : k - s < 2 * w := Nat.lt_of_le_of_lt (Nat.sub_le k s) hk
      have hlt64 : i * w + (k - s) < 64 :=
        Nat.lt_of_lt_of_eq (mul_add_lt_mul hi hsubw) (by rcases hw with rfl | rfl | rfl <;> rfl)
      rw [BitVec.getLsbD_setWidth, decide_eq_true hsub128, Bool.true_and,
        BitVec.getLsbD_and, hm64, decide_eq_true hsubw, Bool.and_true,
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, decide_eq_true hlt2w, Bool.true_and,
        BitVec.getLsbD_extractLsb', decide_eq_true hsubw, Bool.true_and]
      cases q
      · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, Nat.add_zero,
          BitVec.truncate, BitVec.getLsbD_setWidth, decide_eq_true hlt64, Bool.true_and]
      · have h64 : (64 / w) * w = 64 := by rcases hw with rfl | rfl | rfl <;> rfl
        have hidx : 64 + (i * w + (k - s)) = (i + 64 / w) * w + (k - s) := by
          rw [Nat.add_mul, h64, Nat.add_comm (i * w) 64, Nat.add_assoc]
        rw [ite_eq_left rfl, ite_eq_left rfl, BitVec.getLsbD_extractLsb', decide_eq_true hlt64,
          Bool.true_and, hidx]
    · rw [BitVec.getLsbD_setWidth, decide_eq_true hsub128, Bool.true_and,
        BitVec.getLsbD_and, hm64, decide_eq_false hsubw, Bool.and_false,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', decide_eq_false hsubw,
        Bool.false_and, Bool.and_false]

private theorem evalSimdImmShiftVal_ushll_eq_foldl (q : Bool) (immh : BitVec 4) (immb : BitVec 3)
    (hhi : !immh.getLsbD 3) (vn vd : BitVec 128) :
    let immhb := (immh ++ immb).toNat
    let esize := if immhb >= 64 then 64 else if immhb >= 32 then 32 else if immhb >= 16 then 16 else 8
    let half : BitVec 64 := if q then vn.extractLsb' 64 64 else vn.truncate 64
    let srcMask : BitVec 64 := (1#64 <<< esize) - 1#64
    evalSimdImmShiftVal q true immh immb 0b10100#5 vn vd =
      (List.range (64 / esize)).foldl (fun acc i =>
        let lane64 := (half >>> (i * esize)) &&& srcMask
        let wide128 := (lane64.zeroExtend 128) <<< (immhb - esize)
        acc ||| (wide128 <<< (i * (2 * esize)))) 0#128 := by
  unfold evalSimdImmShiftVal
  dsimp only
  rw [hhi]
  simp only [Bool.not_true, Bool.false_and, Bool.and_true,
    show (0b10100#5 == 0b10100#5) = true by decide, ↓reduceIte]
  exact forIn_range_eq_foldl _ 0#128 _

/-- `USHLL` / `USHLL2` (`8 -> 16`, `op = true, opc = 10100, immh = 1#4`) lane law. -/
theorem lane16_evalSimdImmShiftVal_ushll_8h (q : Bool) (immb : BitVec 3) (vn vd : BitVec 128)
    {i : Nat} (hi : i < 8) :
    AtomSep.Pure.lane16 (evalSimdImmShiftVal q true 1#4 immb 0b10100#5 vn vd) i =
      (AtomSep.Pure.lane8 vn (i + if q then 8 else 0)).zeroExtend 16 <<< immb.toNat := by
  rw [evalSimdImmShiftVal_ushll_eq_foldl q 1#4 immb (by decide)]
  dsimp only
  rw [esize_of_immh_8 rfl immb, immhb_1_sub_8]
  let half : BitVec 64 := if q then vn.extractLsb' 64 64 else vn.truncate 64
  let g (e : Nat) : BitVec 128 := (((half >>> (e * 8)) &&& ((1#64 <<< 8) - 1#64)).zeroExtend 128) <<< immb.toNat
  rw [foldl_congr (List.range 8) 0#128 _ (fun acc e => acc ||| ((g e &&& 0xffff#128) <<< (e * 16))) (fun acc e => by
    have hm : g e &&& 0xffff#128 = g e :=
      ushll_wide_mask (Or.inl rfl) half e immb.toNat immb.isLt
    change acc ||| (g e <<< (e * 16)) = acc ||| ((g e &&& 0xffff#128) <<< (e * 16))
    rw [hm])]
  rw [AtomSep.lane16_foldl_range 8 g hi]
  simp only [hi, ↓reduceIte, g]
  rw [AtomSep.Pure.lane8_eq_extractLsb']
  exact ushll_lane_eq (Or.inl rfl) q vn i immb.toNat hi

/-- `USHLL` / `USHLL2` (`16 -> 32`, `op = true, opc = 10100, 2 ≤ immh < 4`) lane law. -/
theorem lane32_evalSimdImmShiftVal_ushll_4s (q : Bool) {immh : BitVec 4}
    (hlo : 2 ≤ immh.toNat) (hhi : immh.toNat < 4) (immb : BitVec 3) (vn vd : BitVec 128)
    {i : Nat} (hi : i < 4) :
    AtomSep.Pure.lane32 (evalSimdImmShiftVal q true immh immb 0b10100#5 vn vd) i =
      (AtomSep.Pure.lane16 vn (i + if q then 4 else 0)).zeroExtend 32 <<< ((immh ++ immb).toNat - 16) := by
  have h3 : immh.getLsbD 3 = false := by rw [immh_getLsbD_3]; simp; omega
  have hs : (immh ++ immb).toNat - 16 < 16 := by
    rw [immhb_toNat]; have := immb.isLt; omega
  rw [evalSimdImmShiftVal_ushll_eq_foldl q immh immb (by rw [h3]; rfl)]
  dsimp only
  rw [esize_of_immh_16 hlo hhi immb]
  let half : BitVec 64 := if q then vn.extractLsb' 64 64 else vn.truncate 64
  let s := (immh ++ immb).toNat - 16
  let g (e : Nat) : BitVec 128 := (((half >>> (e * 16)) &&& ((1#64 <<< 16) - 1#64)).zeroExtend 128) <<< s
  rw [foldl_congr (List.range 4) 0#128 _ (fun acc e => acc ||| ((g e &&& 0xffffffff#128) <<< (e * 32))) (fun acc e => by
    have hm : g e &&& 0xffffffff#128 = g e :=
      ushll_wide_mask (Or.inr (Or.inl rfl)) half e s hs
    change acc ||| (g e <<< (e * 32)) = acc ||| ((g e &&& 0xffffffff#128) <<< (e * 32))
    rw [hm])]
  rw [AtomSep.lane32_foldl_range 4 g hi]
  simp only [hi, ↓reduceIte, g]
  rw [AtomSep.Pure.lane16_eq_extractLsb']
  exact ushll_lane_eq (Or.inr (Or.inl rfl)) q vn i s hi

/-- `USHLL` / `USHLL2` (`32 -> 64`, `op = true, opc = 10100, 4 ≤ immh < 8`) lane law. -/
theorem lane64_evalSimdImmShiftVal_ushll_2d (q : Bool) {immh : BitVec 4}
    (hlo : 4 ≤ immh.toNat) (hhi : immh.toNat < 8) (immb : BitVec 3) (vn vd : BitVec 128)
    {i : Nat} (hi : i < 2) :
    AtomSep.Pure.lane64 (evalSimdImmShiftVal q true immh immb 0b10100#5 vn vd) i =
      (AtomSep.Pure.lane32 vn (i + if q then 2 else 0)).zeroExtend 64 <<< ((immh ++ immb).toNat - 32) := by
  have h3 : immh.getLsbD 3 = false := by rw [immh_getLsbD_3]; simp; omega
  have hs : (immh ++ immb).toNat - 32 < 32 := by
    rw [immhb_toNat]; have := immb.isLt; omega
  rw [evalSimdImmShiftVal_ushll_eq_foldl q immh immb (by rw [h3]; rfl)]
  dsimp only
  rw [esize_of_immh_32 hlo hhi immb]
  let half : BitVec 64 := if q then vn.extractLsb' 64 64 else vn.truncate 64
  let s := (immh ++ immb).toNat - 32
  let g (e : Nat) : BitVec 128 := (((half >>> (e * 32)) &&& ((1#64 <<< 32) - 1#64)).zeroExtend 128) <<< s
  rw [foldl_congr (List.range 2) 0#128 _ (fun acc e => acc ||| ((g e &&& 0xffffffffffffffff#128) <<< (e * 64))) (fun acc e => by
    have hm : g e &&& 0xffffffffffffffff#128 = g e :=
      ushll_wide_mask (Or.inr (Or.inr rfl)) half e s hs
    change acc ||| (g e <<< (e * 64)) = acc ||| ((g e &&& 0xffffffffffffffff#128) <<< (e * 64))
    rw [hm])]
  rw [AtomSep.lane64_foldl_range 2 g hi]
  simp only [hi, ↓reduceIte, g]
  rw [AtomSep.Pure.lane32_eq_extractLsb']
  exact ushll_lane_eq (Or.inr (Or.inr rfl)) q vn i s hi

/-! ## 3. `evalSimdInsDupVecVal` & `evalSimdInsDupGprVal` (`DUP`, `INS`, `UMOV`, `SMOV`) -/

private theorem ins_formula_eq_setSimdLane (vd src : BitVec 128) (esize idx : Nat) :
    let mask : BitVec 128 := (1#128 <<< esize) - 1#128
    (vd &&& ~~~(mask <<< (idx * esize))) ||| ((src &&& mask) <<< (idx * esize)) =
      setSimdLane vd esize idx src := by
  unfold setSimdLane
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, hk, decide_true,
    Bool.true_and]
  by_cases hlt : k < idx * esize <;> simp [hlt]

/-- `DUP` general (`op = false, imm4 = 0001`) reduces to `mapSimdLanes`. -/
theorem evalSimdInsDupVecVal_dup_gpr (q : Bool) (imm5 : BitVec 5) (src128 vd : BitVec 128) :
    let esize := simdInsDupEsize imm5
    evalSimdInsDupVecVal q false imm5 0b0001#4 src128 vd =
      mapSimdLanes q esize 0#128 (fun _ => src128 &&& ((1#128 <<< esize) - 1#128)) := rfl

/-- `DUP` element (`op = false, imm4 = 0000`) reduces to `mapSimdLanes`. -/
theorem evalSimdInsDupVecVal_dup_elem (q : Bool) (imm5 : BitVec 5) (src128 vd : BitVec 128) :
    let esize := simdInsDupEsize imm5
    evalSimdInsDupVecVal q false imm5 0b0000#4 src128 vd =
      mapSimdLanes q esize 0#128 (fun _ => getSimdLane src128 esize (simdInsDupDstIdx imm5)) := rfl

/-- `INS` general (`q = true, op = false, imm4 = 0011`) equals `setSimdLane`. -/
@[simp] theorem evalSimdInsDupVecVal_ins_gpr (imm5 : BitVec 5) (src128 vd : BitVec 128) :
    evalSimdInsDupVecVal true false imm5 0b0011#4 src128 vd =
      setSimdLane vd (simdInsDupEsize imm5) (simdInsDupDstIdx imm5) src128 := by
  unfold evalSimdInsDupVecVal
  exact ins_formula_eq_setSimdLane vd src128 (simdInsDupEsize imm5) (simdInsDupDstIdx imm5)

/-- `INS` element (`q = true, op = true`) equals `setSimdLane` of `getSimdLane`. -/
@[simp] theorem evalSimdInsDupVecVal_ins_elem (imm5 : BitVec 5) (imm4 : BitVec 4)
    (src128 vd : BitVec 128) :
    let esize := simdInsDupEsize imm5
    let srcIdx : Nat :=
      if esize == 8 then imm4.toNat
      else if esize == 16 then imm4.toNat >>> 1
      else if esize == 32 then imm4.toNat >>> 2
      else imm4.toNat >>> 3
    evalSimdInsDupVecVal true true imm5 imm4 src128 vd =
      setSimdLane vd esize (simdInsDupDstIdx imm5) (getSimdLane src128 esize srcIdx) := by
  dsimp only [evalSimdInsDupVecVal]
  rw [← ins_formula_eq_setSimdLane]
  have hget : ∀ es idx,
      getSimdLane src128 es idx &&& ((1#128 <<< es) - 1#128) = getSimdLane src128 es idx := by
    intro es idx; unfold getSimdLane; rw [BitVec.and_assoc, BitVec.and_self]
  rw [hget]
  simp only [Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]

/-- `DUP` general lane-broadcast laws (`8`/`16`/`32`/`64`-bit). -/
theorem lane8_evalSimdInsDupVecVal_dup_gpr (q : Bool) {imm5 : BitVec 5}
    (hes : simdInsDupEsize imm5 = 8) (src128 vd : BitVec 128) {i : Nat} (hi : i < 16) :
    AtomSep.Pure.lane8 (evalSimdInsDupVecVal q false imm5 0b0001#4 src128 vd) i =
      if i < (if q then 16 else 8) then src128.truncate 8 else 0#8 := by
  rw [evalSimdInsDupVecVal_dup_gpr, hes, lane8_mapSimdLanes q _ _ hi]
  by_cases hlt : i < (if q then 16 else 8)
  · simp only [hlt, ↓reduceIte, BitVec.truncate]
    exact truncate_and_laneMask (Or.inl rfl) src128
  · simp [hlt]

theorem lane16_evalSimdInsDupVecVal_dup_gpr (q : Bool) {imm5 : BitVec 5}
    (hes : simdInsDupEsize imm5 = 16) (src128 vd : BitVec 128) {i : Nat} (hi : i < 8) :
    AtomSep.Pure.lane16 (evalSimdInsDupVecVal q false imm5 0b0001#4 src128 vd) i =
      if i < (if q then 8 else 4) then src128.truncate 16 else 0#16 := by
  rw [evalSimdInsDupVecVal_dup_gpr, hes, lane16_mapSimdLanes q _ _ hi]
  by_cases hlt : i < (if q then 8 else 4)
  · simp only [hlt, ↓reduceIte, BitVec.truncate]
    exact truncate_and_laneMask (Or.inr (Or.inl rfl)) src128
  · simp [hlt]

theorem lane32_evalSimdInsDupVecVal_dup_gpr (q : Bool) {imm5 : BitVec 5}
    (hes : simdInsDupEsize imm5 = 32) (src128 vd : BitVec 128) {i : Nat} (hi : i < 4) :
    AtomSep.Pure.lane32 (evalSimdInsDupVecVal q false imm5 0b0001#4 src128 vd) i =
      if i < (if q then 4 else 2) then src128.truncate 32 else 0#32 := by
  rw [evalSimdInsDupVecVal_dup_gpr, hes, lane32_mapSimdLanes q _ _ hi]
  by_cases hlt : i < (if q then 4 else 2)
  · simp only [hlt, ↓reduceIte, BitVec.truncate]
    exact truncate_and_laneMask (Or.inr (Or.inr (Or.inl rfl))) src128
  · simp [hlt]

theorem lane64_evalSimdInsDupVecVal_dup_gpr {imm5 : BitVec 5}
    (hes : simdInsDupEsize imm5 = 64) (src128 vd : BitVec 128) {i : Nat} (hi : i < 2) :
    AtomSep.Pure.lane64 (evalSimdInsDupVecVal true false imm5 0b0001#4 src128 vd) i =
      src128.truncate 64 := by
  rw [evalSimdInsDupVecVal_dup_gpr, hes, lane64_mapSimdLanes_true _ _ hi]
  exact truncate_and_laneMask (Or.inr (Or.inr (Or.inr rfl))) src128

/-- `DUP` element lane-broadcast laws (`8`/`16`/`32`/`64`-bit). -/
theorem lane8_evalSimdInsDupVecVal_dup_elem (q : Bool) {imm5 : BitVec 5}
    (hes : simdInsDupEsize imm5 = 8) (src128 vd : BitVec 128) {i : Nat} (hi : i < 16) :
    AtomSep.Pure.lane8 (evalSimdInsDupVecVal q false imm5 0b0000#4 src128 vd) i =
      if i < (if q then 16 else 8) then AtomSep.Pure.lane8 src128 (simdInsDupDstIdx imm5) else 0#8 := by
  rw [evalSimdInsDupVecVal_dup_elem, hes, lane8_mapSimdLanes q _ _ hi, getSimdLane_8_eq_lane8]
  by_cases hlt : i < (if q then 16 else 8)
  · simp only [hlt, ↓reduceIte, BitVec.truncate, setWidth_zeroExtend128_eq (w := 8) (by omega)]
  · simp [hlt]

theorem lane16_evalSimdInsDupVecVal_dup_elem (q : Bool) {imm5 : BitVec 5}
    (hes : simdInsDupEsize imm5 = 16) (src128 vd : BitVec 128) {i : Nat} (hi : i < 8) :
    AtomSep.Pure.lane16 (evalSimdInsDupVecVal q false imm5 0b0000#4 src128 vd) i =
      if i < (if q then 8 else 4) then AtomSep.Pure.lane16 src128 (simdInsDupDstIdx imm5) else 0#16 := by
  rw [evalSimdInsDupVecVal_dup_elem, hes, lane16_mapSimdLanes q _ _ hi, getSimdLane_16_eq_lane16]
  by_cases hlt : i < (if q then 8 else 4)
  · simp only [hlt, ↓reduceIte, BitVec.truncate, setWidth_zeroExtend128_eq (w := 16) (by omega)]
  · simp [hlt]

theorem lane32_evalSimdInsDupVecVal_dup_elem (q : Bool) {imm5 : BitVec 5}
    (hes : simdInsDupEsize imm5 = 32) (src128 vd : BitVec 128) {i : Nat} (hi : i < 4) :
    AtomSep.Pure.lane32 (evalSimdInsDupVecVal q false imm5 0b0000#4 src128 vd) i =
      if i < (if q then 4 else 2) then AtomSep.Pure.lane32 src128 (simdInsDupDstIdx imm5) else 0#32 := by
  rw [evalSimdInsDupVecVal_dup_elem, hes, lane32_mapSimdLanes q _ _ hi, getSimdLane_32_eq_lane32]
  by_cases hlt : i < (if q then 4 else 2)
  · simp only [hlt, ↓reduceIte, BitVec.truncate, setWidth_zeroExtend128_eq (w := 32) (by omega)]
  · simp [hlt]

theorem lane64_evalSimdInsDupVecVal_dup_elem {imm5 : BitVec 5}
    (hes : simdInsDupEsize imm5 = 64) (src128 vd : BitVec 128) {i : Nat} (hi : i < 2) :
    AtomSep.Pure.lane64 (evalSimdInsDupVecVal true false imm5 0b0000#4 src128 vd) i =
      AtomSep.Pure.lane64 src128 (simdInsDupDstIdx imm5) := by
  rw [evalSimdInsDupVecVal_dup_elem, hes, lane64_mapSimdLanes_true _ _ hi, getSimdLane_64_eq_lane64]
  exact setWidth_zeroExtend128_eq (by omega) _

/-- `UMOV` (`imm4 = 0111`) extracts lane `simdInsDupDstIdx imm5` zero-extended to 64 bits. -/
theorem evalSimdInsDupGprVal_umov (imm5 : BitVec 5) (vn : BitVec 128) :
    evalSimdInsDupGprVal imm5 0b0111#4 vn =
      (getSimdLane vn (simdInsDupEsize imm5) (simdInsDupDstIdx imm5)).truncate 64 := rfl

theorem evalSimdInsDupGprVal_umov_8 {imm5 : BitVec 5} (hes : simdInsDupEsize imm5 = 8) (vn : BitVec 128) :
    evalSimdInsDupGprVal imm5 0b0111#4 vn =
      (AtomSep.Pure.lane8 vn (simdInsDupDstIdx imm5)).zeroExtend 64 := by
  rw [evalSimdInsDupGprVal_umov, hes, getSimdLane_8_eq_lane8]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hk,
    show k < 128 by omega, decide_true, Bool.true_and]

theorem evalSimdInsDupGprVal_umov_16 {imm5 : BitVec 5} (hes : simdInsDupEsize imm5 = 16) (vn : BitVec 128) :
    evalSimdInsDupGprVal imm5 0b0111#4 vn =
      (AtomSep.Pure.lane16 vn (simdInsDupDstIdx imm5)).zeroExtend 64 := by
  rw [evalSimdInsDupGprVal_umov, hes, getSimdLane_16_eq_lane16]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hk,
    show k < 128 by omega, decide_true, Bool.true_and]

theorem evalSimdInsDupGprVal_umov_32 {imm5 : BitVec 5} (hes : simdInsDupEsize imm5 = 32) (vn : BitVec 128) :
    evalSimdInsDupGprVal imm5 0b0111#4 vn =
      (AtomSep.Pure.lane32 vn (simdInsDupDstIdx imm5)).zeroExtend 64 := by
  rw [evalSimdInsDupGprVal_umov, hes, getSimdLane_32_eq_lane32]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hk,
    show k < 128 by omega, decide_true, Bool.true_and]

theorem evalSimdInsDupGprVal_umov_64 {imm5 : BitVec 5} (hes : simdInsDupEsize imm5 = 64) (vn : BitVec 128) :
    evalSimdInsDupGprVal imm5 0b0111#4 vn =
      AtomSep.Pure.lane64 vn (simdInsDupDstIdx imm5) := by
  rw [evalSimdInsDupGprVal_umov, hes, getSimdLane_64_eq_lane64]
  exact setWidth_zeroExtend128_eq (by decide) _

private theorem smov_sext64 {w : Nat} (hw : w = 8 ∨ w = 16 ∨ w = 32) (x : BitVec w) :
    let e := x.zeroExtend 64
    (if e.getLsbD (w - 1) then e ||| ~~~((1#64 <<< w) - 1#64) else e) = x.signExtend 64 := by
  have hw64 : w < 64 := by rcases hw with rfl | rfl | rfl <;> decide
  have hm64 : ∀ j : Nat, (((1#64 <<< w) - 1#64 : BitVec 64)).getLsbD j = decide (j < w) :=
    fun j => bitMask_getLsbD (n := 64) hw64 j
  have hw64' : w - 1 < 64 := Nat.lt_of_le_of_lt (Nat.sub_le w 1) hw64
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_signExtend, decide_eq_true hk, Bool.true_and, BitVec.msb_eq_getLsbD_last,
    BitVec.getLsbD_setWidth, decide_eq_true hw64', Bool.true_and]
  by_cases hmsb : x.getLsbD (w - 1) = true
  · rw [ite_eq_left hmsb, BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_setWidth,
      decide_eq_true hk, Bool.true_and, hm64]
    by_cases hkw : k < w
    · rw [decide_eq_true hkw, Bool.not_true, Bool.true_and, Bool.or_false, ite_eq_left hkw]
    · rw [decide_eq_false hkw, Bool.not_false, Bool.true_and, Bool.or_true, ite_eq_right hkw, hmsb]
  · rw [ite_eq_right hmsb, BitVec.getLsbD_setWidth, decide_eq_true hk, Bool.true_and]
    by_cases hkw : k < w
    · rw [ite_eq_left hkw]
    · rw [ite_eq_right hkw, BitVec.getLsbD_of_ge x k (Nat.not_lt.mp hkw),
        Bool.eq_false_iff.mpr hmsb]

/-- `SMOV` (`imm4 = 0101`) extracts lane `simdInsDupDstIdx imm5` sign-extended to 64 bits (`8`/`16`/`32`-bit). -/
theorem evalSimdInsDupGprVal_smov_8 {imm5 : BitVec 5} (hes : simdInsDupEsize imm5 = 8) (vn : BitVec 128) :
    evalSimdInsDupGprVal imm5 0b0101#4 vn =
      (AtomSep.Pure.lane8 vn (simdInsDupDstIdx imm5)).signExtend 64 := by
  unfold evalSimdInsDupGprVal
  simp only [hes, beq_self_eq_true, ↓reduceIte, getSimdLane_8_eq_lane8]
  have he : ((AtomSep.Pure.lane8 vn (simdInsDupDstIdx imm5)).zeroExtend 128).truncate 64 =
      (AtomSep.Pure.lane8 vn (simdInsDupDstIdx imm5)).zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [BitVec.truncate, BitVec.zeroExtend, hk]
  rw [he]
  exact smov_sext64 (Or.inl rfl) _

theorem evalSimdInsDupGprVal_smov_16 {imm5 : BitVec 5} (hes : simdInsDupEsize imm5 = 16) (vn : BitVec 128) :
    evalSimdInsDupGprVal imm5 0b0101#4 vn =
      (AtomSep.Pure.lane16 vn (simdInsDupDstIdx imm5)).signExtend 64 := by
  unfold evalSimdInsDupGprVal
  simp only [hes, beq_self_eq_true, ↓reduceIte, getSimdLane_16_eq_lane16]
  have he : ((AtomSep.Pure.lane16 vn (simdInsDupDstIdx imm5)).zeroExtend 128).truncate 64 =
      (AtomSep.Pure.lane16 vn (simdInsDupDstIdx imm5)).zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [BitVec.truncate, BitVec.zeroExtend, hk]
  rw [he]
  exact smov_sext64 (Or.inr (Or.inl rfl)) _

theorem evalSimdInsDupGprVal_smov_32 {imm5 : BitVec 5} (hes : simdInsDupEsize imm5 = 32) (vn : BitVec 128) :
    evalSimdInsDupGprVal imm5 0b0101#4 vn =
      (AtomSep.Pure.lane32 vn (simdInsDupDstIdx imm5)).signExtend 64 := by
  unfold evalSimdInsDupGprVal
  simp only [hes, beq_self_eq_true, ↓reduceIte, getSimdLane_32_eq_lane32]
  have he : ((AtomSep.Pure.lane32 vn (simdInsDupDstIdx imm5)).zeroExtend 128).truncate 64 =
      (AtomSep.Pure.lane32 vn (simdInsDupDstIdx imm5)).zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [BitVec.truncate, BitVec.zeroExtend, hk]
  rw [he]
  exact smov_sext64 (Or.inr (Or.inr rfl)) _

/-! ## 4. `evalSimdPermuteVal` & `evalSimdExtVal` Bridges, Lane Laws, & Structural Identities -/

private theorem lane_orr_zext_shift_generic {w : Nat} (hw : w ≤ 128)
    (L : BitVec 128 → Nat → BitVec w)
    (hL : ∀ v i k, k < w → (L v i).getLsbD k = v.getLsbD (i * w + k))
    (acc : BitVec 128) (x : BitVec w) (j : Nat) {i : Nat} (hi : (i + 1) * w ≤ 128) :
    L (acc ||| (x.zeroExtend 128 <<< (j * w))) i =
      if i = j then L acc i ||| x else L acc i := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hi' : i * w + w ≤ 128 := by rw [← Nat.succ_mul]; exact hi
  have hik : i * w + k < 128 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk (i * w)) hi'
  rw [hL _ i k hk, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, decide_eq_true hik, Bool.true_and]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, BitVec.getLsbD_or, hL acc i k hk, BitVec.getLsbD_setWidth,
      decide_eq_false (Nat.not_lt.mpr (Nat.le_add_right _ _)), Bool.not_false, Bool.true_and,
      Nat.add_sub_cancel_left, decide_eq_true (Nat.lt_of_lt_of_le hk hw), Bool.true_and]
  · rw [ite_eq_right hij, hL acc i k hk]
    by_cases hlt : i < j
    · have hle : i * w + w ≤ j * w := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right w hlt
      have hlt' : i * w + k < j * w := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk (i * w)) hle
      rw [decide_eq_true hlt', Bool.not_true, Bool.false_and, Bool.or_false]
    · have hgt : j < i := Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (Ne.symm hij)
      have hle : j * w + w ≤ i * w := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right w hgt
      have hle2 : j * w + w ≤ i * w + k := Nat.le_trans hle (Nat.le_add_right _ _)
      have hge : ¬ (i * w + k < j * w) := Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right _ _) hle2)
      have hgew : w ≤ i * w + k - j * w := Nat.le_sub_of_add_le' hle2
      rw [decide_eq_false hge, Bool.not_false, Bool.true_and, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_of_ge x _ hgew, Bool.and_false, Bool.or_false]

private theorem lane8_orr_zext_shift (acc : BitVec 128) (x : BitVec 8) (j : Nat) {i : Nat} (hi : i < 16) :
    AtomSep.Pure.lane8 (acc ||| (x.zeroExtend 128 <<< (j * 8))) i =
      if i = j then AtomSep.Pure.lane8 acc i ||| x else AtomSep.Pure.lane8 acc i :=
  lane_orr_zext_shift_generic (by decide) AtomSep.Pure.lane8
    (fun v i k hk => AtomSep.Pure.getLsbD_lane8 v i k hk) acc x j (Nat.mul_le_mul_right 8 hi)

private theorem lane16_orr_zext_shift (acc : BitVec 128) (x : BitVec 16) (j : Nat) {i : Nat} (hi : i < 8) :
    AtomSep.Pure.lane16 (acc ||| (x.zeroExtend 128 <<< (j * 16))) i =
      if i = j then AtomSep.Pure.lane16 acc i ||| x else AtomSep.Pure.lane16 acc i :=
  lane_orr_zext_shift_generic (by decide) AtomSep.Pure.lane16
    (fun v i k hk => AtomSep.Pure.getLsbD_lane16 v i k hk) acc x j (Nat.mul_le_mul_right 16 hi)

private theorem lane32_orr_zext_shift (acc : BitVec 128) (x : BitVec 32) (j : Nat) {i : Nat} (hi : i < 4) :
    AtomSep.Pure.lane32 (acc ||| (x.zeroExtend 128 <<< (j * 32))) i =
      if i = j then AtomSep.Pure.lane32 acc i ||| x else AtomSep.Pure.lane32 acc i :=
  lane_orr_zext_shift_generic (by decide) AtomSep.Pure.lane32
    (fun v i k hk => AtomSep.Pure.getLsbD_lane32 v i k hk) acc x j (Nat.mul_le_mul_right 32 hi)

private theorem lane64_orr_zext_shift (acc : BitVec 128) (x : BitVec 64) (j : Nat) {i : Nat} (hi : i < 2) :
    AtomSep.Pure.lane64 (acc ||| (x.zeroExtend 128 <<< (j * 64))) i =
      if i = j then AtomSep.Pure.lane64 acc i ||| x else AtomSep.Pure.lane64 acc i :=
  lane_orr_zext_shift_generic (by decide) AtomSep.Pure.lane64
    (fun v i k hk => AtomSep.Pure.getLsbD_lane64 v i k hk) acc x j (Nat.mul_le_mul_right 64 hi)

private theorem lane_foldl_uzp_generic {w : Nat} (L : BitVec 128 → Nat → BitVec w) {i : Nat}
    (hL0 : L 0#128 i = 0#w)
    (hLorr : ∀ acc (x : BitVec w) j,
      L (acc ||| (x.zeroExtend 128 <<< (j * w))) i = if i = j then L acc i ||| x else L acc i)
    (n half : Nat) (hn : n ≤ half) (f g : Nat → BitVec w) :
    L ((List.range n).foldl (fun acc j =>
      (acc ||| ((f j).zeroExtend 128 <<< (j * w))) ||| ((g j).zeroExtend 128 <<< ((half + j) * w))) 0#128) i =
      if i < n then f i else if half ≤ i ∧ i < half + n then g (i - half) else 0#w := by
  induction n with
  | zero =>
    rw [List.range_zero, List.foldl_nil, hL0, ite_eq_right (Nat.not_lt_zero i),
      ite_eq_right (fun ⟨h1, h2⟩ => Nat.not_lt.mpr h1 h2)]
  | succ m ih =>
    have hpos : 0 < half := Nat.lt_of_lt_of_le (Nat.zero_lt_succ m) hn
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      hLorr _ _ (half + m), hLorr _ _ m, ih (Nat.le_of_succ_le hn)]
    by_cases h1 : i = half + m
    · subst h1
      have hne : half + m ≠ m := fun h =>
        Nat.ne_of_gt hpos (Nat.add_right_cancel (h.trans (Nat.zero_add m).symm))
      rw [ite_eq_left rfl, ite_eq_right hne,
        ite_eq_right (Nat.not_lt.mpr (Nat.le_add_left m half)),
        ite_eq_right (fun h => Nat.lt_irrefl _ h.2),
        BitVec.zero_or, ite_eq_right (Nat.not_lt.mpr (Nat.le_trans hn (Nat.le_add_right half m))),
        ite_eq_left ⟨Nat.le_add_right half m, Nat.add_lt_add_left (Nat.lt_succ_self m) half⟩,
        Nat.add_sub_cancel_left]
    · by_cases h2 : i = m
      · subst h2
        rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_right (Nat.lt_irrefl i),
          ite_eq_right (fun h => Nat.not_lt.mpr h.1 hn),
          BitVec.zero_or, ite_eq_left (Nat.lt_succ_self i)]
      · rw [ite_eq_right h1, ite_eq_right h2]
        by_cases hlt : i < m
        · rw [ite_eq_left hlt, ite_eq_left (Nat.lt_succ_of_lt hlt)]
        · rw [ite_eq_right hlt, ite_eq_right (fun h => hlt (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) h2))]
          by_cases hmid : half ≤ i ∧ i < half + m
          · rw [ite_eq_left hmid, ite_eq_left ⟨hmid.1, Nat.lt_succ_of_lt hmid.2⟩]
          · rw [ite_eq_right hmid,
              ite_eq_right (fun h => hmid ⟨h.1, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h.2) h1⟩)]

private theorem lane8_foldl_uzp (n half : Nat) (hn : n ≤ half) (f g : Nat → BitVec 8)
    {i : Nat} (hi : i < 16) :
    AtomSep.Pure.lane8 ((List.range n).foldl (fun acc j =>
      (acc ||| ((f j).zeroExtend 128 <<< (j * 8))) ||| ((g j).zeroExtend 128 <<< ((half + j) * 8))) 0#128) i =
      if i < n then f i else if half ≤ i ∧ i < half + n then g (i - half) else 0#8 :=
  lane_foldl_uzp_generic AtomSep.Pure.lane8 (AtomSep.Pure.lane8_zero i)
    (fun acc x j => lane8_orr_zext_shift acc x j hi) n half hn f g

private theorem lane16_foldl_uzp (n half : Nat) (hn : n ≤ half) (f g : Nat → BitVec 16)
    {i : Nat} (hi : i < 8) :
    AtomSep.Pure.lane16 ((List.range n).foldl (fun acc j =>
      (acc ||| ((f j).zeroExtend 128 <<< (j * 16))) ||| ((g j).zeroExtend 128 <<< ((half + j) * 16))) 0#128) i =
      if i < n then f i else if half ≤ i ∧ i < half + n then g (i - half) else 0#16 :=
  lane_foldl_uzp_generic AtomSep.Pure.lane16 (AtomSep.Pure.lane16_zero i)
    (fun acc x j => lane16_orr_zext_shift acc x j hi) n half hn f g

private theorem lane32_foldl_uzp (n half : Nat) (hn : n ≤ half) (f g : Nat → BitVec 32)
    {i : Nat} (hi : i < 4) :
    AtomSep.Pure.lane32 ((List.range n).foldl (fun acc j =>
      (acc ||| ((f j).zeroExtend 128 <<< (j * 32))) ||| ((g j).zeroExtend 128 <<< ((half + j) * 32))) 0#128) i =
      if i < n then f i else if half ≤ i ∧ i < half + n then g (i - half) else 0#32 :=
  lane_foldl_uzp_generic AtomSep.Pure.lane32 (AtomSep.Pure.lane32_zero i)
    (fun acc x j => lane32_orr_zext_shift acc x j hi) n half hn f g

private theorem lane_foldl_zip_generic {w : Nat} (L : BitVec 128 → Nat → BitVec w) {i : Nat}
    (hL0 : L 0#128 i = 0#w)
    (hLorr : ∀ acc (x : BitVec w) j,
      L (acc ||| (x.zeroExtend 128 <<< (j * w))) i = if i = j then L acc i ||| x else L acc i)
    (n : Nat) (f g : Nat → BitVec w) :
    L ((List.range n).foldl (fun acc j =>
      (acc ||| ((f j).zeroExtend 128 <<< ((2 * j) * w))) ||| ((g j).zeroExtend 128 <<< ((2 * j + 1) * w))) 0#128) i =
      if i < 2 * n then (if i % 2 = 0 then f (i / 2) else g (i / 2)) else 0#w := by
  induction n with
  | zero =>
    rw [List.range_zero, List.foldl_nil, hL0, ite_eq_right (Nat.not_lt_zero i)]
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      hLorr _ _ (2 * m + 1), hLorr _ _ (2 * m), ih, Nat.mul_succ]
    by_cases h1 : i = 2 * m + 1
    · subst h1
      rw [ite_eq_left rfl, ite_eq_right (Nat.succ_ne_self (2 * m)),
        ite_eq_right (Nat.not_lt.mpr (Nat.le_succ (2 * m))), BitVec.zero_or,
        ite_eq_left (Nat.lt_succ_self (2 * m + 1)),
        ite_eq_right (by rw [Nat.mul_add_mod]; decide),
        show (2 * m + 1) / 2 = m by rw [Nat.mul_add_div (by decide)]; rfl]
    · by_cases h2 : i = 2 * m
      · subst h2
        rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_right (Nat.lt_irrefl _),
          BitVec.zero_or, ite_eq_left (Nat.lt_succ_of_lt (Nat.lt_succ_self (2 * m))),
          ite_eq_left (Nat.mul_mod_right 2 m),
          show (2 * m) / 2 = m by rw [Nat.mul_div_right m (by decide)]]
      · rw [ite_eq_right h1, ite_eq_right h2]
        by_cases hlt : i < 2 * m
        · rw [ite_eq_left hlt, ite_eq_left (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hlt))]
        · rw [ite_eq_right hlt,
            ite_eq_right (fun h => hlt (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ
              (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) h1)) h2))]

private theorem lane8_foldl_zip (n : Nat) (f g : Nat → BitVec 8) {i : Nat} (hi : i < 16) :
    AtomSep.Pure.lane8 ((List.range n).foldl (fun acc j =>
      (acc ||| ((f j).zeroExtend 128 <<< ((2 * j) * 8))) ||| ((g j).zeroExtend 128 <<< ((2 * j + 1) * 8))) 0#128) i =
      if i < 2 * n then (if i % 2 = 0 then f (i / 2) else g (i / 2)) else 0#8 :=
  lane_foldl_zip_generic AtomSep.Pure.lane8 (AtomSep.Pure.lane8_zero i)
    (fun acc x j => lane8_orr_zext_shift acc x j hi) n f g

private theorem lane16_foldl_zip (n : Nat) (f g : Nat → BitVec 16) {i : Nat} (hi : i < 8) :
    AtomSep.Pure.lane16 ((List.range n).foldl (fun acc j =>
      (acc ||| ((f j).zeroExtend 128 <<< ((2 * j) * 16))) ||| ((g j).zeroExtend 128 <<< ((2 * j + 1) * 16))) 0#128) i =
      if i < 2 * n then (if i % 2 = 0 then f (i / 2) else g (i / 2)) else 0#16 :=
  lane_foldl_zip_generic AtomSep.Pure.lane16 (AtomSep.Pure.lane16_zero i)
    (fun acc x j => lane16_orr_zext_shift acc x j hi) n f g

private theorem lane32_foldl_zip (n : Nat) (f g : Nat → BitVec 32) {i : Nat} (hi : i < 4) :
    AtomSep.Pure.lane32 ((List.range n).foldl (fun acc j =>
      (acc ||| ((f j).zeroExtend 128 <<< ((2 * j) * 32))) ||| ((g j).zeroExtend 128 <<< ((2 * j + 1) * 32))) 0#128) i =
      if i < 2 * n then (if i % 2 = 0 then f (i / 2) else g (i / 2)) else 0#32 :=
  lane_foldl_zip_generic AtomSep.Pure.lane32 (AtomSep.Pure.lane32_zero i)
    (fun acc x j => lane32_orr_zext_shift acc x j hi) n f g

private theorem lane64_pair_eq (a b : BitVec 64) {i : Nat} (hi : i < 2) :
    AtomSep.Pure.lane64 ((0#128 ||| (a.zeroExtend 128 <<< (0 * 64))) ||| (b.zeroExtend 128 <<< (1 * 64))) i =
      if i = 0 then a else b := by
  rw [lane64_orr_zext_shift _ _ 1 hi, lane64_orr_zext_shift _ _ 0 hi, AtomSep.Pure.lane64_zero]
  rcases lt2_cases hi with rfl | rfl
  · rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_left rfl, BitVec.zero_or]
  · rw [ite_eq_left rfl, ite_eq_right (by decide), ite_eq_right (by decide), BitVec.zero_or]

private theorem two_mul_div2_of_even {i : Nat} (h : i % 2 = 0) : 2 * (i / 2) = i := by
  have := Nat.div_add_mod i 2; rw [h, Nat.add_zero] at this; exact this

private theorem two_mul_div2_of_odd {i : Nat} (h : i % 2 ≠ 0) : 2 * (i / 2) + 1 = i := by
  have hlt : i % 2 < 2 := Nat.mod_lt i (by decide)
  have hm : i % 2 = 1 := by
    rcases lt2_cases hlt with h0 | h1
    · exact False.elim (h h0)
    · exact h1
  have := Nat.div_add_mod i 2; rw [hm] at this; exact this

private theorem two_mul_div2_eq_sub1 {i : Nat} (h : i % 2 ≠ 0) : 2 * (i / 2) = i - 1 := by
  conv => rhs; rw [← two_mul_div2_of_odd h]
  rw [Nat.add_sub_cancel]

/-- 128-bit `UZP1` bridges (`16B` / `8H` / `4S` / `2D`). -/
@[simp] theorem evalSimdPermuteVal_uzp1_16b (vn vm : BitVec 128) :
    evalSimdPermuteVal true 0b00#2 0b001#3 vn vm = AtomSep.Pure.simdUzp1_8 vn vm := by
  apply AtomSep.Pure.eq_of_lane8_eq; intro i hi
  rw [AtomSep.Pure.lane8_uzp1 _ _ hi]
  change AtomSep.Pure.lane8 ((List.range 8).foldl (fun acc j =>
    (acc ||| (getSimdLane vn 8 (2 * j) <<< (j * 8))) ||| (getSimdLane vm 8 (2 * j) <<< ((8 + j) * 8))) 0#128) i = _
  simp only [getSimdLane_8_eq_lane8]
  rw [lane8_foldl_uzp 8 8 (Nat.le_refl 8) _ _ hi]
  by_cases h8 : i < 8
  · rw [ite_eq_left h8, ite_eq_left h8]
  · rw [ite_eq_right h8, ite_eq_right h8, ite_eq_left ⟨Nat.not_lt.mp h8, hi⟩]

@[simp] theorem evalSimdPermuteVal_uzp1_8h (vn vm : BitVec 128) :
    evalSimdPermuteVal true 0b01#2 0b001#3 vn vm = AtomSep.Pure.simdUzp1_16 vn vm := by
  apply AtomSep.Pure.eq_of_lane16_eq; intro i hi
  rw [AtomSep.Pure.lane16_uzp1 _ _ hi]
  change AtomSep.Pure.lane16 ((List.range 4).foldl (fun acc j =>
    (acc ||| (getSimdLane vn 16 (2 * j) <<< (j * 16))) ||| (getSimdLane vm 16 (2 * j) <<< ((4 + j) * 16))) 0#128) i = _
  simp only [getSimdLane_16_eq_lane16]
  rw [lane16_foldl_uzp 4 4 (Nat.le_refl 4) _ _ hi]
  by_cases h4 : i < 4
  · rw [ite_eq_left h4, ite_eq_left h4]
  · rw [ite_eq_right h4, ite_eq_right h4, ite_eq_left ⟨Nat.not_lt.mp h4, hi⟩]

@[simp] theorem evalSimdPermuteVal_uzp1_4s (vn vm : BitVec 128) :
    evalSimdPermuteVal true 0b10#2 0b001#3 vn vm = AtomSep.Pure.simdUzp1_32 vn vm := by
  apply AtomSep.Pure.eq_of_lane32_eq; intro i hi
  rw [AtomSep.Pure.lane32_uzp1 _ _ hi]
  change AtomSep.Pure.lane32 ((List.range 2).foldl (fun acc j =>
    (acc ||| (getSimdLane vn 32 (2 * j) <<< (j * 32))) ||| (getSimdLane vm 32 (2 * j) <<< ((2 + j) * 32))) 0#128) i = _
  simp only [getSimdLane_32_eq_lane32]
  rw [lane32_foldl_uzp 2 2 (Nat.le_refl 2) _ _ hi]
  by_cases h2 : i < 2
  · rw [ite_eq_left h2, ite_eq_left h2]
  · rw [ite_eq_right h2, ite_eq_right h2, ite_eq_left ⟨Nat.not_lt.mp h2, hi⟩]

@[simp] theorem evalSimdPermuteVal_uzp1_2d (vn vm : BitVec 128) :
    evalSimdPermuteVal true 0b11#2 0b001#3 vn vm = AtomSep.Pure.simdUzp1_64 vn vm := by
  apply AtomSep.Pure.eq_of_lane64_eq; intro i hi
  rw [AtomSep.Pure.lane64_uzp1 _ _ hi]
  change AtomSep.Pure.lane64
    ((0#128 ||| (getSimdLane vn 64 0 <<< (0 * 64))) ||| (getSimdLane vm 64 0 <<< (1 * 64))) i = _
  rw [getSimdLane_64_eq_lane64, getSimdLane_64_eq_lane64, lane64_pair_eq _ _ hi]
  rcases lt2_cases hi with rfl | rfl <;> rfl

/-- 128-bit `UZP2` bridges (`16B` / `8H` / `4S` / `2D`). -/
@[simp] theorem evalSimdPermuteVal_uzp2_16b (vn vm : BitVec 128) :
    evalSimdPermuteVal true 0b00#2 0b101#3 vn vm = AtomSep.Pure.simdUzp2_8 vn vm := by
  apply AtomSep.Pure.eq_of_lane8_eq; intro i hi
  rw [AtomSep.Pure.lane8_uzp2 _ _ hi]
  change AtomSep.Pure.lane8 ((List.range 8).foldl (fun acc j =>
    (acc ||| (getSimdLane vn 8 (2 * j + 1) <<< (j * 8))) ||| (getSimdLane vm 8 (2 * j + 1) <<< ((8 + j) * 8))) 0#128) i = _
  simp only [getSimdLane_8_eq_lane8]
  rw [lane8_foldl_uzp 8 8 (Nat.le_refl 8) _ _ hi]
  by_cases h8 : i < 8
  · rw [ite_eq_left h8, ite_eq_left h8]
  · rw [ite_eq_right h8, ite_eq_right h8, ite_eq_left ⟨Nat.not_lt.mp h8, hi⟩]

@[simp] theorem evalSimdPermuteVal_uzp2_8h (vn vm : BitVec 128) :
    evalSimdPermuteVal true 0b01#2 0b101#3 vn vm = AtomSep.Pure.simdUzp2_16 vn vm := by
  apply AtomSep.Pure.eq_of_lane16_eq; intro i hi
  rw [AtomSep.Pure.lane16_uzp2 _ _ hi]
  change AtomSep.Pure.lane16 ((List.range 4).foldl (fun acc j =>
    (acc ||| (getSimdLane vn 16 (2 * j + 1) <<< (j * 16))) ||| (getSimdLane vm 16 (2 * j + 1) <<< ((4 + j) * 16))) 0#128) i = _
  simp only [getSimdLane_16_eq_lane16]
  rw [lane16_foldl_uzp 4 4 (Nat.le_refl 4) _ _ hi]
  by_cases h4 : i < 4
  · rw [ite_eq_left h4, ite_eq_left h4]
  · rw [ite_eq_right h4, ite_eq_right h4, ite_eq_left ⟨Nat.not_lt.mp h4, hi⟩]

@[simp] theorem evalSimdPermuteVal_uzp2_4s (vn vm : BitVec 128) :
    evalSimdPermuteVal true 0b10#2 0b101#3 vn vm = AtomSep.Pure.simdUzp2_32 vn vm := by
  apply AtomSep.Pure.eq_of_lane32_eq; intro i hi
  rw [AtomSep.Pure.lane32_uzp2 _ _ hi]
  change AtomSep.Pure.lane32 ((List.range 2).foldl (fun acc j =>
    (acc ||| (getSimdLane vn 32 (2 * j + 1) <<< (j * 32))) ||| (getSimdLane vm 32 (2 * j + 1) <<< ((2 + j) * 32))) 0#128) i = _
  simp only [getSimdLane_32_eq_lane32]
  rw [lane32_foldl_uzp 2 2 (Nat.le_refl 2) _ _ hi]
  by_cases h2 : i < 2
  · rw [ite_eq_left h2, ite_eq_left h2]
  · rw [ite_eq_right h2, ite_eq_right h2, ite_eq_left ⟨Nat.not_lt.mp h2, hi⟩]

@[simp] theorem evalSimdPermuteVal_uzp2_2d (vn vm : BitVec 128) :
    evalSimdPermuteVal true 0b11#2 0b101#3 vn vm = AtomSep.Pure.simdUzp2_64 vn vm := by
  apply AtomSep.Pure.eq_of_lane64_eq; intro i hi
  rw [AtomSep.Pure.lane64_uzp2 _ _ hi]
  change AtomSep.Pure.lane64
    ((0#128 ||| (getSimdLane vn 64 1 <<< (0 * 64))) ||| (getSimdLane vm 64 1 <<< (1 * 64))) i = _
  rw [getSimdLane_64_eq_lane64, getSimdLane_64_eq_lane64, lane64_pair_eq _ _ hi]
  rcases lt2_cases hi with rfl | rfl
  · rw [show 2 * 0 + 1 = 1 from rfl, ite_eq_left rfl, ite_eq_left (by decide)]
  · rw [show 2 * (1 - 1) + 1 = 1 from rfl, ite_eq_right (by decide), ite_eq_right (by decide)]

/-- 128-bit `ZIP1` bridges (`16B` / `8H` / `4S` / `2D`). -/
@[simp] theorem evalSimdPermuteVal_zip1_16b (vn vm : BitVec 128) :
    evalSimdPermuteVal true 0b00#2 0b011#3 vn vm = AtomSep.Pure.simdZip1_8 vn vm := by
  apply AtomSep.Pure.eq_of_lane8_eq; intro i hi
  rw [AtomSep.Pure.lane8_zip1 _ _ hi]
  change AtomSep.Pure.lane8 ((List.range 8).foldl (fun acc j =>
    (acc ||| (getSimdLane vn 8 j <<< ((2 * j) * 8))) ||| (getSimdLane vm 8 j <<< ((2 * j + 1) * 8))) 0#128) i = _
  simp only [getSimdLane_8_eq_lane8]
  rw [lane8_foldl_zip 8 _ _ hi, ite_eq_left hi]

@[simp] theorem evalSimdPermuteVal_zip1_8h (vn vm : BitVec 128) :
    evalSimdPermuteVal true 0b01#2 0b011#3 vn vm = AtomSep.Pure.simdZip1_16 vn vm := by
  apply AtomSep.Pure.eq_of_lane16_eq; intro i hi
  rw [AtomSep.Pure.lane16_zip1 _ _ hi]
  change AtomSep.Pure.lane16 ((List.range 4).foldl (fun acc j =>
    (acc ||| (getSimdLane vn 16 j <<< ((2 * j) * 16))) ||| (getSimdLane vm 16 j <<< ((2 * j + 1) * 16))) 0#128) i = _
  simp only [getSimdLane_16_eq_lane16]
  rw [lane16_foldl_zip 4 _ _ hi, ite_eq_left hi]

@[simp] theorem evalSimdPermuteVal_zip1_4s (vn vm : BitVec 128) :
    evalSimdPermuteVal true 0b10#2 0b011#3 vn vm = AtomSep.Pure.simdZip1_32 vn vm := by
  apply AtomSep.Pure.eq_of_lane32_eq; intro i hi
  rw [AtomSep.Pure.lane32_zip1 _ _ hi]
  change AtomSep.Pure.lane32 ((List.range 2).foldl (fun acc j =>
    (acc ||| (getSimdLane vn 32 j <<< ((2 * j) * 32))) ||| (getSimdLane vm 32 j <<< ((2 * j + 1) * 32))) 0#128) i = _
  simp only [getSimdLane_32_eq_lane32]
  rw [lane32_foldl_zip 2 _ _ hi, ite_eq_left hi]

@[simp] theorem evalSimdPermuteVal_zip1_2d (vn vm : BitVec 128) :
    evalSimdPermuteVal true 0b11#2 0b011#3 vn vm = AtomSep.Pure.simdZip1_64 vn vm := by
  apply AtomSep.Pure.eq_of_lane64_eq; intro i hi
  rw [AtomSep.Pure.lane64_zip1 _ _ hi]
  change AtomSep.Pure.lane64
    ((0#128 ||| (getSimdLane vn 64 0 <<< (0 * 64))) ||| (getSimdLane vm 64 0 <<< (1 * 64))) i = _
  rw [getSimdLane_64_eq_lane64, getSimdLane_64_eq_lane64, lane64_pair_eq _ _ hi]
  rcases lt2_cases hi with rfl | rfl <;> rfl

/-- 128-bit `ZIP2` bridges (`16B` / `8H` / `4S` / `2D`). -/
@[simp] theorem evalSimdPermuteVal_zip2_16b (vn vm : BitVec 128) :
    evalSimdPermuteVal true 0b00#2 0b111#3 vn vm = AtomSep.Pure.simdZip2_8 vn vm := by
  apply AtomSep.Pure.eq_of_lane8_eq; intro i hi
  rw [AtomSep.Pure.lane8_zip2 _ _ hi]
  change AtomSep.Pure.lane8 ((List.range 8).foldl (fun acc j =>
    (acc ||| (getSimdLane vn 8 (8 + j) <<< ((2 * j) * 8))) ||| (getSimdLane vm 8 (8 + j) <<< ((2 * j + 1) * 8))) 0#128) i = _
  simp only [getSimdLane_8_eq_lane8]
  rw [lane8_foldl_zip 8 _ _ hi, ite_eq_left hi]

@[simp] theorem evalSimdPermuteVal_zip2_8h (vn vm : BitVec 128) :
    evalSimdPermuteVal true 0b01#2 0b111#3 vn vm = AtomSep.Pure.simdZip2_16 vn vm := by
  apply AtomSep.Pure.eq_of_lane16_eq; intro i hi
  rw [AtomSep.Pure.lane16_zip2 _ _ hi]
  change AtomSep.Pure.lane16 ((List.range 4).foldl (fun acc j =>
    (acc ||| (getSimdLane vn 16 (4 + j) <<< ((2 * j) * 16))) ||| (getSimdLane vm 16 (4 + j) <<< ((2 * j + 1) * 16))) 0#128) i = _
  simp only [getSimdLane_16_eq_lane16]
  rw [lane16_foldl_zip 4 _ _ hi, ite_eq_left hi]

@[simp] theorem evalSimdPermuteVal_zip2_4s (vn vm : BitVec 128) :
    evalSimdPermuteVal true 0b10#2 0b111#3 vn vm = AtomSep.Pure.simdZip2_32 vn vm := by
  apply AtomSep.Pure.eq_of_lane32_eq; intro i hi
  rw [AtomSep.Pure.lane32_zip2 _ _ hi]
  change AtomSep.Pure.lane32 ((List.range 2).foldl (fun acc j =>
    (acc ||| (getSimdLane vn 32 (2 + j) <<< ((2 * j) * 32))) ||| (getSimdLane vm 32 (2 + j) <<< ((2 * j + 1) * 32))) 0#128) i = _
  simp only [getSimdLane_32_eq_lane32]
  rw [lane32_foldl_zip 2 _ _ hi, ite_eq_left hi]

@[simp] theorem evalSimdPermuteVal_zip2_2d (vn vm : BitVec 128) :
    evalSimdPermuteVal true 0b11#2 0b111#3 vn vm = AtomSep.Pure.simdZip2_64 vn vm := by
  apply AtomSep.Pure.eq_of_lane64_eq; intro i hi
  rw [AtomSep.Pure.lane64_zip2 _ _ hi]
  change AtomSep.Pure.lane64
    ((0#128 ||| (getSimdLane vn 64 1 <<< (0 * 64))) ||| (getSimdLane vm 64 1 <<< (1 * 64))) i = _
  rw [getSimdLane_64_eq_lane64, getSimdLane_64_eq_lane64, lane64_pair_eq _ _ hi]
  rcases lt2_cases hi with rfl | rfl <;> rfl

/-- 128-bit `TRN1` bridges (`16B` / `8H` / `4S` / `2D`). -/
@[simp] theorem evalSimdPermuteVal_trn1_16b (vn vm : BitVec 128) :
    evalSimdPermuteVal true 0b00#2 0b010#3 vn vm = AtomSep.Pure.simdTrn1_8 vn vm := by
  apply AtomSep.Pure.eq_of_lane8_eq; intro i hi
  rw [AtomSep.Pure.lane8_trn1 _ _ hi]
  change AtomSep.Pure.lane8 ((List.range 8).foldl (fun acc p =>
    (acc ||| (getSimdLane vn 8 (2 * p + 0) <<< ((2 * p) * 8))) ||| (getSimdLane vm 8 (2 * p + 0) <<< ((2 * p + 1) * 8))) 0#128) i = _
  simp only [getSimdLane_8_eq_lane8]
  rw [lane8_foldl_zip 8 _ _ hi, ite_eq_left hi]
  by_cases hev : i % 2 = 0
  · rw [ite_eq_left hev, ite_eq_left hev, Nat.add_zero, two_mul_div2_of_even hev]
  · rw [ite_eq_right hev, ite_eq_right hev, Nat.add_zero, two_mul_div2_eq_sub1 hev]

@[simp] theorem evalSimdPermuteVal_trn1_8h (vn vm : BitVec 128) :
    evalSimdPermuteVal true 0b01#2 0b010#3 vn vm = AtomSep.Pure.simdTrn1_16 vn vm := by
  apply AtomSep.Pure.eq_of_lane16_eq; intro i hi
  rw [AtomSep.Pure.lane16_trn1 _ _ hi]
  change AtomSep.Pure.lane16 ((List.range 4).foldl (fun acc p =>
    (acc ||| (getSimdLane vn 16 (2 * p + 0) <<< ((2 * p) * 16))) ||| (getSimdLane vm 16 (2 * p + 0) <<< ((2 * p + 1) * 16))) 0#128) i = _
  simp only [getSimdLane_16_eq_lane16]
  rw [lane16_foldl_zip 4 _ _ hi, ite_eq_left hi]
  by_cases hev : i % 2 = 0
  · rw [ite_eq_left hev, ite_eq_left hev, Nat.add_zero, two_mul_div2_of_even hev]
  · rw [ite_eq_right hev, ite_eq_right hev, Nat.add_zero, two_mul_div2_eq_sub1 hev]

@[simp] theorem evalSimdPermuteVal_trn1_4s (vn vm : BitVec 128) :
    evalSimdPermuteVal true 0b10#2 0b010#3 vn vm = AtomSep.Pure.simdTrn1_32 vn vm := by
  apply AtomSep.Pure.eq_of_lane32_eq; intro i hi
  rw [AtomSep.Pure.lane32_trn1 _ _ hi]
  change AtomSep.Pure.lane32 ((List.range 2).foldl (fun acc p =>
    (acc ||| (getSimdLane vn 32 (2 * p + 0) <<< ((2 * p) * 32))) ||| (getSimdLane vm 32 (2 * p + 0) <<< ((2 * p + 1) * 32))) 0#128) i = _
  simp only [getSimdLane_32_eq_lane32]
  rw [lane32_foldl_zip 2 _ _ hi, ite_eq_left hi]
  by_cases hev : i % 2 = 0
  · rw [ite_eq_left hev, ite_eq_left hev, Nat.add_zero, two_mul_div2_of_even hev]
  · rw [ite_eq_right hev, ite_eq_right hev, Nat.add_zero, two_mul_div2_eq_sub1 hev]

@[simp] theorem evalSimdPermuteVal_trn1_2d (vn vm : BitVec 128) :
    evalSimdPermuteVal true 0b11#2 0b010#3 vn vm = AtomSep.Pure.simdTrn1_64 vn vm := by
  apply AtomSep.Pure.eq_of_lane64_eq; intro i hi
  rw [AtomSep.Pure.lane64_trn1 _ _ hi]
  change AtomSep.Pure.lane64
    ((0#128 ||| (getSimdLane vn 64 0 <<< (0 * 64))) ||| (getSimdLane vm 64 0 <<< (1 * 64))) i = _
  rw [getSimdLane_64_eq_lane64, getSimdLane_64_eq_lane64, lane64_pair_eq _ _ hi]
  rcases lt2_cases hi with rfl | rfl <;> rfl

/-- 128-bit `TRN2` bridges (`16B` / `8H` / `4S` / `2D`). -/
@[simp] theorem evalSimdPermuteVal_trn2_16b (vn vm : BitVec 128) :
    evalSimdPermuteVal true 0b00#2 0b110#3 vn vm = AtomSep.Pure.simdTrn2_8 vn vm := by
  apply AtomSep.Pure.eq_of_lane8_eq; intro i hi
  rw [AtomSep.Pure.lane8_trn2 _ _ hi]
  change AtomSep.Pure.lane8 ((List.range 8).foldl (fun acc p =>
    (acc ||| (getSimdLane vn 8 (2 * p + 1) <<< ((2 * p) * 8))) ||| (getSimdLane vm 8 (2 * p + 1) <<< ((2 * p + 1) * 8))) 0#128) i = _
  simp only [getSimdLane_8_eq_lane8]
  rw [lane8_foldl_zip 8 _ _ hi, ite_eq_left hi]
  by_cases hev : i % 2 = 0
  · rw [ite_eq_left hev, ite_eq_left hev, two_mul_div2_of_even hev]
  · rw [ite_eq_right hev, ite_eq_right hev, two_mul_div2_of_odd hev]

@[simp] theorem evalSimdPermuteVal_trn2_8h (vn vm : BitVec 128) :
    evalSimdPermuteVal true 0b01#2 0b110#3 vn vm = AtomSep.Pure.simdTrn2_16 vn vm := by
  apply AtomSep.Pure.eq_of_lane16_eq; intro i hi
  rw [AtomSep.Pure.lane16_trn2 _ _ hi]
  change AtomSep.Pure.lane16 ((List.range 4).foldl (fun acc p =>
    (acc ||| (getSimdLane vn 16 (2 * p + 1) <<< ((2 * p) * 16))) ||| (getSimdLane vm 16 (2 * p + 1) <<< ((2 * p + 1) * 16))) 0#128) i = _
  simp only [getSimdLane_16_eq_lane16]
  rw [lane16_foldl_zip 4 _ _ hi, ite_eq_left hi]
  by_cases hev : i % 2 = 0
  · rw [ite_eq_left hev, ite_eq_left hev, two_mul_div2_of_even hev]
  · rw [ite_eq_right hev, ite_eq_right hev, two_mul_div2_of_odd hev]

@[simp] theorem evalSimdPermuteVal_trn2_4s (vn vm : BitVec 128) :
    evalSimdPermuteVal true 0b10#2 0b110#3 vn vm = AtomSep.Pure.simdTrn2_32 vn vm := by
  apply AtomSep.Pure.eq_of_lane32_eq; intro i hi
  rw [AtomSep.Pure.lane32_trn2 _ _ hi]
  change AtomSep.Pure.lane32 ((List.range 2).foldl (fun acc p =>
    (acc ||| (getSimdLane vn 32 (2 * p + 1) <<< ((2 * p) * 32))) ||| (getSimdLane vm 32 (2 * p + 1) <<< ((2 * p + 1) * 32))) 0#128) i = _
  simp only [getSimdLane_32_eq_lane32]
  rw [lane32_foldl_zip 2 _ _ hi, ite_eq_left hi]
  by_cases hev : i % 2 = 0
  · rw [ite_eq_left hev, ite_eq_left hev, two_mul_div2_of_even hev]
  · rw [ite_eq_right hev, ite_eq_right hev, two_mul_div2_of_odd hev]

@[simp] theorem evalSimdPermuteVal_trn2_2d (vn vm : BitVec 128) :
    evalSimdPermuteVal true 0b11#2 0b110#3 vn vm = AtomSep.Pure.simdTrn2_64 vn vm := by
  apply AtomSep.Pure.eq_of_lane64_eq; intro i hi
  rw [AtomSep.Pure.lane64_trn2 _ _ hi]
  change AtomSep.Pure.lane64
    ((0#128 ||| (getSimdLane vn 64 1 <<< (0 * 64))) ||| (getSimdLane vm 64 1 <<< (1 * 64))) i = _
  rw [getSimdLane_64_eq_lane64, getSimdLane_64_eq_lane64, lane64_pair_eq _ _ hi]
  rcases lt2_cases hi with rfl | rfl
  · rw [Nat.zero_add, ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right (by decide), ite_eq_right (by decide)]

/-! ### `TRN` / `ZIP` / `UZP` Structural Identities -/

private theorem odd_sub_one_lt {i n : Nat} (hi : i < n) : i - 1 < n :=
  Nat.lt_of_le_of_lt (Nat.sub_le i 1) hi

private theorem odd_pos {i : Nat} (h : i % 2 ≠ 0) : 1 ≤ i :=
  Nat.pos_of_ne_zero (fun h0 => h (by rw [h0]))

private theorem odd_sub_one_add {i : Nat} (h : i % 2 ≠ 0) : i - 1 + 1 = i :=
  Nat.sub_add_cancel (odd_pos h)

private theorem odd_sub_one_mod2 {i : Nat} (h : i % 2 ≠ 0) : (i - 1) % 2 = 0 := by
  have hm : i % 2 = 1 := by
    have hlt := Nat.mod_lt i (by decide : 0 < 2)
    rcases lt2_cases hlt with h0 | h1
    · exact False.elim (h h0)
    · exact h1
  have hd := Nat.div_add_mod i 2
  rw [hm] at hd
  have hsub : i - 1 = 2 * (i / 2) := by conv => lhs; rw [← hd]; rw [Nat.add_sub_cancel]
  rw [hsub, Nat.mul_mod_right]

private theorem even_add_one_lt {i n : Nat} (hn : n % 2 = 0) (hi : i < n) (hev : i % 2 = 0) :
    i + 1 < n :=
  Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hi) (fun heq => by
    have h1 : (i + 1) % 2 = 1 := by
      have hd := Nat.div_add_mod i 2; rw [hev, Nat.add_zero] at hd
      rw [← hd, Nat.mul_add_mod]
    rw [heq, hn] at h1; exact Nat.noConfusion h1)

private theorem even_add_one_mod2 {i : Nat} (hev : i % 2 = 0) : (i + 1) % 2 ≠ 0 := by
  have hd := Nat.div_add_mod i 2; rw [hev, Nat.add_zero] at hd
  rw [← hd, Nat.mul_add_mod]; decide

private theorem two_mul_mod2 (i : Nat) : (2 * i) % 2 = 0 := Nat.mul_mod_right 2 i
private theorem two_mul_div2 (i : Nat) : 2 * i / 2 = i := Nat.mul_div_right i (by decide)
private theorem two_mul_add1_mod2 (i : Nat) : (2 * i + 1) % 2 ≠ 0 := by rw [Nat.mul_add_mod]; decide
private theorem two_mul_add1_div2 (i : Nat) : (2 * i + 1) / 2 = i := by
  rw [Nat.mul_add_div (by decide : 0 < 2)]; rfl

private theorem even_two_mul_div2 {i : Nat} (hev : i % 2 = 0) : 2 * (i / 2) = i := by
  have := Nat.div_add_mod i 2; rw [hev, Nat.add_zero] at this; exact this

private theorem odd_two_mul_div2 {i : Nat} (hodd : i % 2 ≠ 0) : 2 * (i / 2) + 1 = i := by
  have hm : i % 2 = 1 := by
    rcases lt2_cases (Nat.mod_lt i (by decide : 0 < 2)) with h0 | h1
    · exact False.elim (hodd h0)
    · exact h1
  have := Nat.div_add_mod i 2; rw [hm] at this; exact this

private theorem two_mul_lt_double {i n : Nat} (h : i < n) : 2 * i < 2 * n :=
  Nat.mul_lt_mul_of_pos_left h (by decide)

private theorem two_mul_add1_lt_double {i n : Nat} (h : i < n) : 2 * i + 1 < 2 * n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) (2 * i))
    (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 2 h)

private theorem sub_lt_of_lt_double {i n : Nat} (hge : ¬ (i < n)) (hi : i < 2 * n) : i - n < n := by
  have h1 : n ≤ i := Nat.not_lt.mp hge
  rw [Nat.two_mul] at hi
  exact Nat.sub_lt_left_of_lt_add h1 hi

@[simp] theorem simdTrn1_8_trn1_trn2 (u v : BitVec 128) :
    AtomSep.Pure.simdTrn1_8 (AtomSep.Pure.simdTrn1_8 u v) (AtomSep.Pure.simdTrn2_8 u v) = u := by
  apply AtomSep.Pure.eq_of_lane8_eq; intro i hi
  rw [AtomSep.Pure.lane8_trn1 _ _ hi]
  by_cases hev : i % 2 = 0
  · rw [ite_eq_left hev, AtomSep.Pure.lane8_trn1 _ _ hi, ite_eq_left hev]
  · rw [ite_eq_right hev, AtomSep.Pure.lane8_trn2 _ _ (odd_sub_one_lt hi),
      ite_eq_left (odd_sub_one_mod2 hev), odd_sub_one_add hev]

@[simp] theorem simdTrn2_8_trn1_trn2 (u v : BitVec 128) :
    AtomSep.Pure.simdTrn2_8 (AtomSep.Pure.simdTrn1_8 u v) (AtomSep.Pure.simdTrn2_8 u v) = v := by
  apply AtomSep.Pure.eq_of_lane8_eq; intro i hi
  rw [AtomSep.Pure.lane8_trn2 _ _ hi]
  by_cases hev : i % 2 = 0
  · rw [ite_eq_left hev, AtomSep.Pure.lane8_trn1 _ _ (even_add_one_lt rfl hi hev),
      ite_eq_right (even_add_one_mod2 hev), Nat.add_sub_cancel]
  · rw [ite_eq_right hev, AtomSep.Pure.lane8_trn2 _ _ hi, ite_eq_right hev]

@[simp] theorem simdTrn1_16_trn1_trn2 (u v : BitVec 128) :
    AtomSep.Pure.simdTrn1_16 (AtomSep.Pure.simdTrn1_16 u v) (AtomSep.Pure.simdTrn2_16 u v) = u := by
  apply AtomSep.Pure.eq_of_lane16_eq; intro i hi
  rw [AtomSep.Pure.lane16_trn1 _ _ hi]
  by_cases hev : i % 2 = 0
  · rw [ite_eq_left hev, AtomSep.Pure.lane16_trn1 _ _ hi, ite_eq_left hev]
  · rw [ite_eq_right hev, AtomSep.Pure.lane16_trn2 _ _ (odd_sub_one_lt hi),
      ite_eq_left (odd_sub_one_mod2 hev), odd_sub_one_add hev]

@[simp] theorem simdTrn2_16_trn1_trn2 (u v : BitVec 128) :
    AtomSep.Pure.simdTrn2_16 (AtomSep.Pure.simdTrn1_16 u v) (AtomSep.Pure.simdTrn2_16 u v) = v := by
  apply AtomSep.Pure.eq_of_lane16_eq; intro i hi
  rw [AtomSep.Pure.lane16_trn2 _ _ hi]
  by_cases hev : i % 2 = 0
  · rw [ite_eq_left hev, AtomSep.Pure.lane16_trn1 _ _ (even_add_one_lt rfl hi hev),
      ite_eq_right (even_add_one_mod2 hev), Nat.add_sub_cancel]
  · rw [ite_eq_right hev, AtomSep.Pure.lane16_trn2 _ _ hi, ite_eq_right hev]

@[simp] theorem simdTrn1_32_trn1_trn2 (u v : BitVec 128) :
    AtomSep.Pure.simdTrn1_32 (AtomSep.Pure.simdTrn1_32 u v) (AtomSep.Pure.simdTrn2_32 u v) = u := by
  apply AtomSep.Pure.eq_of_lane32_eq; intro i hi
  rw [AtomSep.Pure.lane32_trn1 _ _ hi]
  by_cases hev : i % 2 = 0
  · rw [ite_eq_left hev, AtomSep.Pure.lane32_trn1 _ _ hi, ite_eq_left hev]
  · rw [ite_eq_right hev, AtomSep.Pure.lane32_trn2 _ _ (odd_sub_one_lt hi),
      ite_eq_left (odd_sub_one_mod2 hev), odd_sub_one_add hev]

@[simp] theorem simdTrn2_32_trn1_trn2 (u v : BitVec 128) :
    AtomSep.Pure.simdTrn2_32 (AtomSep.Pure.simdTrn1_32 u v) (AtomSep.Pure.simdTrn2_32 u v) = v := by
  apply AtomSep.Pure.eq_of_lane32_eq; intro i hi
  rw [AtomSep.Pure.lane32_trn2 _ _ hi]
  by_cases hev : i % 2 = 0
  · rw [ite_eq_left hev, AtomSep.Pure.lane32_trn1 _ _ (even_add_one_lt rfl hi hev),
      ite_eq_right (even_add_one_mod2 hev), Nat.add_sub_cancel]
  · rw [ite_eq_right hev, AtomSep.Pure.lane32_trn2 _ _ hi, ite_eq_right hev]

@[simp] theorem simdTrn1_64_trn1_trn2 (u v : BitVec 128) :
    AtomSep.Pure.simdTrn1_64 (AtomSep.Pure.simdTrn1_64 u v) (AtomSep.Pure.simdTrn2_64 u v) = u := by
  apply AtomSep.Pure.eq_of_lane64_eq; intro i hi
  rcases lt2_cases hi with rfl | rfl
  · rw [AtomSep.Pure.lane64_trn1 _ _ (by decide), ite_eq_left rfl,
      AtomSep.Pure.lane64_trn1 _ _ (by decide), ite_eq_left rfl]
  · rw [AtomSep.Pure.lane64_trn1 _ _ (by decide), ite_eq_right (by decide),
      AtomSep.Pure.lane64_trn2 _ _ (by decide), ite_eq_left rfl]

@[simp] theorem simdTrn2_64_trn1_trn2 (u v : BitVec 128) :
    AtomSep.Pure.simdTrn2_64 (AtomSep.Pure.simdTrn1_64 u v) (AtomSep.Pure.simdTrn2_64 u v) = v := by
  apply AtomSep.Pure.eq_of_lane64_eq; intro i hi
  rcases lt2_cases hi with rfl | rfl
  · rw [AtomSep.Pure.lane64_trn2 _ _ (by decide), ite_eq_left rfl,
      AtomSep.Pure.lane64_trn1 _ _ (by decide), ite_eq_right (by decide)]
  · rw [AtomSep.Pure.lane64_trn2 _ _ (by decide), ite_eq_right (by decide),
      AtomSep.Pure.lane64_trn2 _ _ (by decide), ite_eq_right (by decide)]

@[simp] theorem simdUzp1_8_zip1_zip2 (u v : BitVec 128) :
    AtomSep.Pure.simdUzp1_8 (AtomSep.Pure.simdZip1_8 u v) (AtomSep.Pure.simdZip2_8 u v) = u := by
  apply AtomSep.Pure.eq_of_lane8_eq; intro i hi
  rw [AtomSep.Pure.lane8_uzp1 _ _ hi]
  by_cases h8 : i < 8
  · rw [ite_eq_left h8, AtomSep.Pure.lane8_zip1 _ _ (two_mul_lt_double h8),
      ite_eq_left (two_mul_mod2 i), two_mul_div2]
  · rw [ite_eq_right h8, AtomSep.Pure.lane8_zip2 _ _ (two_mul_lt_double (sub_lt_of_lt_double h8 hi)),
      ite_eq_left (two_mul_mod2 _), two_mul_div2, Nat.add_sub_cancel' (Nat.not_lt.mp h8)]

@[simp] theorem simdUzp2_8_zip1_zip2 (u v : BitVec 128) :
    AtomSep.Pure.simdUzp2_8 (AtomSep.Pure.simdZip1_8 u v) (AtomSep.Pure.simdZip2_8 u v) = v := by
  apply AtomSep.Pure.eq_of_lane8_eq; intro i hi
  rw [AtomSep.Pure.lane8_uzp2 _ _ hi]
  by_cases h8 : i < 8
  · rw [ite_eq_left h8, AtomSep.Pure.lane8_zip1 _ _ (two_mul_add1_lt_double h8),
      ite_eq_right (two_mul_add1_mod2 i), two_mul_add1_div2]
  · rw [ite_eq_right h8, AtomSep.Pure.lane8_zip2 _ _ (two_mul_add1_lt_double (sub_lt_of_lt_double h8 hi)),
      ite_eq_right (two_mul_add1_mod2 _), two_mul_add1_div2, Nat.add_sub_cancel' (Nat.not_lt.mp h8)]

@[simp] theorem simdZip1_8_uzp1_uzp2 (u v : BitVec 128) :
    AtomSep.Pure.simdZip1_8 (AtomSep.Pure.simdUzp1_8 u v) (AtomSep.Pure.simdUzp2_8 u v) = u := by
  apply AtomSep.Pure.eq_of_lane8_eq; intro i hi
  have hd8 : i / 2 < 8 := Nat.div_lt_of_lt_mul hi
  have hd16 : i / 2 < 16 := Nat.lt_trans hd8 (by decide)
  rw [AtomSep.Pure.lane8_zip1 _ _ hi]
  by_cases hev : i % 2 = 0
  · rw [ite_eq_left hev, AtomSep.Pure.lane8_uzp1 _ _ hd16, ite_eq_left hd8, even_two_mul_div2 hev]
  · rw [ite_eq_right hev, AtomSep.Pure.lane8_uzp2 _ _ hd16, ite_eq_left hd8, odd_two_mul_div2 hev]

@[simp] theorem simdZip2_8_uzp1_uzp2 (u v : BitVec 128) :
    AtomSep.Pure.simdZip2_8 (AtomSep.Pure.simdUzp1_8 u v) (AtomSep.Pure.simdUzp2_8 u v) = v := by
  apply AtomSep.Pure.eq_of_lane8_eq; intro i hi
  have hd8 : i / 2 < 8 := Nat.div_lt_of_lt_mul hi
  have hd16 : 8 + i / 2 < 16 := Nat.add_lt_add_left hd8 8
  have hnd8 : ¬ (8 + i / 2 < 8) := Nat.not_lt.mpr (Nat.le_add_right 8 _)
  rw [AtomSep.Pure.lane8_zip2 _ _ hi]
  by_cases hev : i % 2 = 0
  · rw [ite_eq_left hev, AtomSep.Pure.lane8_uzp1 _ _ hd16, ite_eq_right hnd8,
      Nat.add_sub_cancel_left, even_two_mul_div2 hev]
  · rw [ite_eq_right hev, AtomSep.Pure.lane8_uzp2 _ _ hd16, ite_eq_right hnd8,
      Nat.add_sub_cancel_left, odd_two_mul_div2 hev]

@[simp] theorem simdUzp1_32_zip1_zip2 (u v : BitVec 128) :
    AtomSep.Pure.simdUzp1_32 (AtomSep.Pure.simdZip1_32 u v) (AtomSep.Pure.simdZip2_32 u v) = u := by
  apply AtomSep.Pure.eq_of_lane32_eq; intro i hi
  rw [AtomSep.Pure.lane32_uzp1 _ _ hi]
  by_cases h2 : i < 2
  · rw [ite_eq_left h2, AtomSep.Pure.lane32_zip1 _ _ (two_mul_lt_double h2),
      ite_eq_left (two_mul_mod2 i), two_mul_div2]
  · rw [ite_eq_right h2, AtomSep.Pure.lane32_zip2 _ _ (two_mul_lt_double (sub_lt_of_lt_double h2 hi)),
      ite_eq_left (two_mul_mod2 _), two_mul_div2, Nat.add_sub_cancel' (Nat.not_lt.mp h2)]

@[simp] theorem simdUzp2_32_zip1_zip2 (u v : BitVec 128) :
    AtomSep.Pure.simdUzp2_32 (AtomSep.Pure.simdZip1_32 u v) (AtomSep.Pure.simdZip2_32 u v) = v := by
  apply AtomSep.Pure.eq_of_lane32_eq; intro i hi
  rw [AtomSep.Pure.lane32_uzp2 _ _ hi]
  by_cases h2 : i < 2
  · rw [ite_eq_left h2, AtomSep.Pure.lane32_zip1 _ _ (two_mul_add1_lt_double h2),
      ite_eq_right (two_mul_add1_mod2 i), two_mul_add1_div2]
  · rw [ite_eq_right h2, AtomSep.Pure.lane32_zip2 _ _ (two_mul_add1_lt_double (sub_lt_of_lt_double h2 hi)),
      ite_eq_right (two_mul_add1_mod2 _), two_mul_add1_div2, Nat.add_sub_cancel' (Nat.not_lt.mp h2)]

@[simp] theorem simdZip1_32_uzp1_uzp2 (u v : BitVec 128) :
    AtomSep.Pure.simdZip1_32 (AtomSep.Pure.simdUzp1_32 u v) (AtomSep.Pure.simdUzp2_32 u v) = u := by
  apply AtomSep.Pure.eq_of_lane32_eq; intro i hi
  have hd2 : i / 2 < 2 := Nat.div_lt_of_lt_mul hi
  have hd4 : i / 2 < 4 := Nat.lt_trans hd2 (by decide)
  rw [AtomSep.Pure.lane32_zip1 _ _ hi]
  by_cases hev : i % 2 = 0
  · rw [ite_eq_left hev, AtomSep.Pure.lane32_uzp1 _ _ hd4, ite_eq_left hd2, even_two_mul_div2 hev]
  · rw [ite_eq_right hev, AtomSep.Pure.lane32_uzp2 _ _ hd4, ite_eq_left hd2, odd_two_mul_div2 hev]

@[simp] theorem simdZip2_32_uzp1_uzp2 (u v : BitVec 128) :
    AtomSep.Pure.simdZip2_32 (AtomSep.Pure.simdUzp1_32 u v) (AtomSep.Pure.simdUzp2_32 u v) = v := by
  apply AtomSep.Pure.eq_of_lane32_eq; intro i hi
  have hd2 : i / 2 < 2 := Nat.div_lt_of_lt_mul hi
  have hd4 : 2 + i / 2 < 4 := Nat.add_lt_add_left hd2 2
  have hnd2 : ¬ (2 + i / 2 < 2) := Nat.not_lt.mpr (Nat.le_add_right 2 _)
  rw [AtomSep.Pure.lane32_zip2 _ _ hi]
  by_cases hev : i % 2 = 0
  · rw [ite_eq_left hev, AtomSep.Pure.lane32_uzp1 _ _ hd4, ite_eq_right hnd2,
      Nat.add_sub_cancel_left, even_two_mul_div2 hev]
  · rw [ite_eq_right hev, AtomSep.Pure.lane32_uzp2 _ _ hd4, ite_eq_right hnd2,
      Nat.add_sub_cancel_left, odd_two_mul_div2 hev]

/-- For 64-bit lanes (`2D`), `ZIP1`, `UZP1`, and `TRN1` coincide (likewise `ZIP2`/`UZP2`/`TRN2`). -/
theorem simdZip1_64_eq_uzp1_64 (u v : BitVec 128) :
    AtomSep.Pure.simdZip1_64 u v = AtomSep.Pure.simdUzp1_64 u v := by
  apply AtomSep.Pure.eq_of_lane64_eq; intro i hi
  have hi_cases : i = 0 ∨ i = 1 := by omega
  rcases hi_cases with rfl | rfl <;> simp

theorem simdZip1_64_eq_trn1_64 (u v : BitVec 128) :
    AtomSep.Pure.simdZip1_64 u v = AtomSep.Pure.simdTrn1_64 u v := by
  apply AtomSep.Pure.eq_of_lane64_eq; intro i hi
  have hi_cases : i = 0 ∨ i = 1 := by omega
  rcases hi_cases with rfl | rfl <;> simp

theorem simdZip2_64_eq_uzp2_64 (u v : BitVec 128) :
    AtomSep.Pure.simdZip2_64 u v = AtomSep.Pure.simdUzp2_64 u v := by
  apply AtomSep.Pure.eq_of_lane64_eq; intro i hi
  have hi_cases : i = 0 ∨ i = 1 := by omega
  rcases hi_cases with rfl | rfl <;> simp

theorem simdZip2_64_eq_trn2_64 (u v : BitVec 128) :
    AtomSep.Pure.simdZip2_64 u v = AtomSep.Pure.simdTrn2_64 u v := by
  apply AtomSep.Pure.eq_of_lane64_eq; intro i hi
  have hi_cases : i = 0 ∨ i = 1 := by omega
  rcases hi_cases with rfl | rfl <;> simp

/-! ### `evalSimdExtVal` Bridges, Byte-Lane Indexing, `imm4 = 0`, & Self-Extract Rotation -/

/-- 128-bit `EXT` equals `AtomSep.Pure.simdExt`. -/
@[simp] theorem evalSimdExtVal_true_eq_simdExt (imm4 : BitVec 4) (vn vm : BitVec 128) :
    evalSimdExtVal true imm4 vn vm = AtomSep.Pure.simdExt vn vm imm4.toNat := rfl

/-- 128-bit `EXT` with `imm4 = 0` returns `vn`. -/
@[simp] theorem evalSimdExtVal_true_zero (vn vm : BitVec 128) :
    evalSimdExtVal true 0#4 vn vm = vn := by
  apply AtomSep.Pure.eq_of_lane8_eq; intro i hi
  rw [evalSimdExtVal_true_eq_simdExt, AtomSep.Pure.lane8_simdExt _ _ _ hi]
  simp [hi]

/-- 64-bit `EXT` with `imm4 = 0` returns zero-extended low 64 bits of `vn`. -/
@[simp] theorem evalSimdExtVal_false_zero (vn vm : BitVec 128) :
    evalSimdExtVal false 0#4 vn vm = (vn.truncate 64).zeroExtend 128 := by
  unfold evalSimdExtVal
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul,
    BitVec.ushiftRight_zero, BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_append, hk, decide_true, Bool.true_and]
  by_cases h64 : k < 64 <;> simp [h64]

/-- Byte-lane indexing for 64-bit `EXT` (`q = false`, `imm4.toNat < 8`). -/
theorem lane8_evalSimdExtVal_false {imm4 : BitVec 4} (himm : imm4.toNat < 8)
    (vn vm : BitVec 128) {i : Nat} (hi : i < 16) :
    AtomSep.Pure.lane8 (evalSimdExtVal false imm4 vn vm) i =
      if i < 8 then
        if i + imm4.toNat < 8 then AtomSep.Pure.lane8 vn (i + imm4.toNat)
        else AtomSep.Pure.lane8 vm (i + imm4.toNat - 8)
      else 0#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [AtomSep.Pure.getLsbD_lane8 _ i k hk]
  unfold evalSimdExtVal
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zeroExtend, BitVec.truncate,
    BitVec.getLsbD_setWidth, decide_eq_true (mul_add_lt_mul hi hk), Bool.true_and]
  by_cases hi8 : i < 8
  · have h64 : i * 8 + k < 64 := mul_add_lt_mul hi8 hk
    rw [ite_eq_left hi8, decide_eq_true h64, Bool.true_and, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_append]
    have hidx : imm4.toNat * 8 + (i * 8 + k) = (i + imm4.toNat) * 8 + k := by
      rw [← Nat.add_assoc, ← Nat.add_mul, Nat.add_comm imm4.toNat i]
    by_cases hsum : i + imm4.toNat < 8
    · have hbit : imm4.toNat * 8 + (i * 8 + k) < 64 := by rw [hidx]; exact mul_add_lt_mul hsum hk
      rw [ite_eq_left hsum, ite_eq_left hbit, BitVec.getLsbD_setWidth, decide_eq_true hbit,
        Bool.true_and, hidx, AtomSep.Pure.getLsbD_lane8 vn (i + imm4.toNat) k hk]
    · have hge8 : 8 ≤ i + imm4.toNat := Nat.not_lt.mp hsum
      have hge64 : 64 ≤ imm4.toNat * 8 + (i * 8 + k) := by
        rw [hidx]; exact Nat.le_trans (Nat.mul_le_mul_right 8 hge8) (Nat.le_add_right _ k)
      have hnbit : ¬ (imm4.toNat * 8 + (i * 8 + k) < 64) := Nat.not_lt.mpr hge64
      have hsublt : i + imm4.toNat - 8 < 8 := Nat.sub_lt_left_of_lt_add hge8 (Nat.add_lt_add hi8 himm)
      have hidx2 : imm4.toNat * 8 + (i * 8 + k) - 64 = (i + imm4.toNat - 8) * 8 + k := by
        rw [hidx, Nat.sub_add_comm (Nat.mul_le_mul_right 8 hge8), ← Nat.sub_mul]
      have hbit2 : imm4.toNat * 8 + (i * 8 + k) - 64 < 64 := by rw [hidx2]; exact mul_add_lt_mul hsublt hk
      rw [ite_eq_right hsum, ite_eq_right hnbit, BitVec.getLsbD_setWidth, decide_eq_true hbit2,
        Bool.true_and, hidx2, AtomSep.Pure.getLsbD_lane8 vm (i + imm4.toNat - 8) k hk]
  · have hn64 : ¬ (i * 8 + k < 64) :=
      Nat.not_lt.mpr (Nat.le_trans (Nat.mul_le_mul_right 8 (Nat.not_lt.mp hi8)) (Nat.le_add_right _ k))
    rw [ite_eq_right hi8, decide_eq_false hn64, Bool.false_and, BitVec.getLsbD_zero]

/-- Self-extract byte-lane rotation law (`EXT Vd.16B, Vn.16B, Vn.16B, #imm4`). -/
theorem lane8_evalSimdExtVal_true_self (imm4 : BitVec 4) (v : BitVec 128) {i : Nat} (hi : i < 16) :
    AtomSep.Pure.lane8 (evalSimdExtVal true imm4 v v) i =
      AtomSep.Pure.lane8 v ((i + imm4.toNat) % 16) := by
  rw [evalSimdExtVal_true_eq_simdExt, AtomSep.Pure.lane8_simdExt _ _ _ hi]
  have himm : imm4.toNat < 16 := imm4.isLt
  by_cases hlt : i + imm4.toNat < 16
  · rw [ite_eq_left hlt, Nat.mod_eq_of_lt hlt]
  · have hge : 16 ≤ i + imm4.toNat := Nat.not_lt.mp hlt
    have hsub : i + imm4.toNat - 16 < 16 := Nat.sub_lt_left_of_lt_add hge (Nat.add_lt_add hi himm)
    have hmod : (i + imm4.toNat) % 16 = i + imm4.toNat - 16 := by
      conv => lhs; rw [← Nat.add_sub_cancel' hge]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt hsub]
    rw [ite_eq_right hlt, hmod]

/-- Self-extract `EXT Vd.16B, Vn.16B, Vn.16B, #imm4` equals `v.rotateRight (imm4.toNat * 8)`. -/
theorem evalSimdExtVal_true_self_eq_rotateRight (imm4 : BitVec 4) (v : BitVec 128) :
    evalSimdExtVal true imm4 v v = v.rotateRight (imm4.toNat * 8) := by
  have himm : imm4.toNat < 16 := imm4.isLt
  have hmod128 : imm4.toNat * 8 % 128 = imm4.toNat * 8 :=
    Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right himm (by decide))
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_rotateRight]
  have hi : k / 8 < 16 := Nat.div_lt_of_lt_mul hk
  have hr : k % 8 < 8 := Nat.mod_lt k (by decide)
  have hdecomp : (k / 8) * 8 + k % 8 = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k 8
  have hlane := congrArg (fun b : BitVec 8 => b.getLsbD (k % 8))
    (lane8_evalSimdExtVal_true_self imm4 v hi)
  rw [AtomSep.Pure.getLsbD_lane8 _ (k / 8) (k % 8) hr,
      AtomSep.Pure.getLsbD_lane8 _ ((k / 8 + imm4.toNat) % 16) (k % 8) hr, hdecomp] at hlane
  rw [hlane, decide_eq_true hk, Bool.true_and, hmod128]
  by_cases hlt : k / 8 + imm4.toNat < 16
  · have hlt128 : k < 128 - imm4.toNat * 8 := by
      have h1 : k + imm4.toNat * 8 < 128 := by
        rw [← hdecomp, Nat.add_right_comm, ← Nat.add_mul]
        exact mul_add_lt_mul hlt hr
      exact Nat.lt_sub_of_add_lt h1
    rw [ite_eq_left hlt128, Nat.mod_eq_of_lt hlt, Nat.add_mul, Nat.add_right_comm, hdecomp,
      Nat.add_comm k]
  · have hge16 : 16 ≤ k / 8 + imm4.toNat := Nat.not_lt.mp hlt
    have hge128 : 128 ≤ k + imm4.toNat * 8 := by
      rw [← hdecomp, Nat.add_right_comm, ← Nat.add_mul]
      exact Nat.le_trans (Nat.mul_le_mul_right 8 hge16) (Nat.le_add_right _ (k % 8))
    have hle128 : imm4.toNat * 8 ≤ 128 := Nat.le_of_lt (Nat.mul_lt_mul_of_pos_right himm (by decide))
    have hge_sub : 128 - imm4.toNat * 8 ≤ k := Nat.sub_le_of_le_add hge128
    have hnotlt : ¬ (k < 128 - imm4.toNat * 8) := Nat.not_lt.mpr hge_sub
    have hsub16 : k / 8 + imm4.toNat - 16 < 16 := Nat.sub_lt_left_of_lt_add hge16 (Nat.add_lt_add hi himm)
    have hmod16 : (k / 8 + imm4.toNat) % 16 = k / 8 + imm4.toNat - 16 := by
      conv => lhs; rw [← Nat.add_sub_cancel' hge16]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt hsub16]
    rw [ite_eq_right hnotlt, hmod16]
    congr 1
    have h1 : (k / 8 + imm4.toNat - 16) * 8 + k % 8 = k + imm4.toNat * 8 - 128 := by
      rw [Nat.sub_mul, ← Nat.sub_add_comm (Nat.mul_le_mul_right 8 hge16), Nat.add_mul,
        Nat.add_right_comm, hdecomp]
    rw [h1]
    have h2 : k - (128 - imm4.toNat * 8) + 128 = k + imm4.toNat * 8 := by
      calc k - (128 - imm4.toNat * 8) + 128
          = k - (128 - imm4.toNat * 8) + ((128 - imm4.toNat * 8) + imm4.toNat * 8) := by
            rw [Nat.sub_add_cancel hle128]
        _ = k - (128 - imm4.toNat * 8) + (128 - imm4.toNat * 8) + imm4.toNat * 8 := by
            rw [Nat.add_assoc]
        _ = k + imm4.toNat * 8 := by rw [Nat.sub_add_cancel hge_sub]
    rw [← h2, Nat.add_sub_cancel]

/-! ## 5. `evalSimdTblVal` (`TBL` / `TBX`) Byte-Lane Lookup & Pure Bridges -/

/-- General byte-lane lookup lemma for `evalSimdTblVal` (both `q = true`/`false` and `TBL`/`TBX`). -/
theorem lane8_evalSimdTblVal (q : Bool) (len : BitVec 2) (isTbx : Bool)
    (t0 t1 t2 t3 idxV vd : BitVec 128) {i : Nat} (hi : i < 16) :
    AtomSep.Pure.lane8 (evalSimdTblVal q len isTbx t0 t1 t2 t3 idxV vd) i =
      if i < (if q then 16 else 8) then
        let k := (AtomSep.Pure.lane8 idxV i).toNat
        if k < 16 * (len.toNat + 1) then
          AtomSep.Pure.lane8
            (match k / 16 with | 0 => t0 | 1 => t1 | 2 => t2 | _ => t3)
            (k % 16)
        else if isTbx then AtomSep.Pure.lane8 vd i
        else 0#8
      else 0#8 := by
  unfold evalSimdTblVal
  dsimp only
  let tblReg (k : Nat) : BitVec 128 := match k with | 0 => t0 | 1 => t1 | 2 => t2 | _ => t3
  let g (j : Nat) : BitVec 128 :=
    let idx := ((idxV >>> (j * 8)) &&& 0xff#128).toNat
    if idx < 16 * (len.toNat + 1) then
      ((tblReg (idx / 16)) >>> ((idx % 16) * 8)) &&& 0xff#128
    else if isTbx then
      (vd >>> (j * 8)) &&& 0xff#128
    else 0#128
  have hmask : ∀ j, g j &&& 0xff#128 = g j := by
    intro j; dsimp only [g]
    split
    · rw [BitVec.and_assoc, BitVec.and_self]
    · split
      · rw [BitVec.and_assoc, BitVec.and_self]
      · exact BitVec.zero_and
  rw [foldl_congr (List.range (if q then 16 else 8)) 0#128 _
    (fun acc j => acc ||| ((g j &&& 0xff#128) <<< (j * 8)))
    (fun acc j => by rw [hmask j]; rfl)]
  rw [AtomSep.lane8_foldl_range (if q then 16 else 8) g hi]
  by_cases hlt : i < (if q then 16 else 8)
  · rw [ite_eq_left hlt, ite_eq_left hlt]
    have hand8 : ∀ (v : BitVec 128) (idx : Nat),
        ((v >>> (idx * 8)) &&& 0xff#128) = (AtomSep.Pure.lane8 v idx).zeroExtend 128 := by
      intro v idx
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, ff_getLsbD (by decide),
        BitVec.getLsbD_setWidth, decide_eq_true hk, Bool.true_and]
      by_cases hk8 : k < 8
      · rw [decide_eq_true hk8, Bool.and_true, AtomSep.Pure.getLsbD_lane8 v idx k hk8]
      · rw [decide_eq_false hk8, Bool.and_false, BitVec.getLsbD_of_ge _ _ (Nat.not_lt.mp hk8)]
    have hidx : ((idxV >>> (i * 8)) &&& 0xff#128).toNat = (AtomSep.Pure.lane8 idxV i).toNat := by
      rw [hand8 idxV i, BitVec.zeroExtend, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (Nat.lt_trans (AtomSep.Pure.lane8 idxV i).isLt (by decide))
    dsimp only [g]
    rw [hidx]
    split
    · rw [hand8, setWidth_zeroExtend128_eq (by decide)]
    · split
      · rw [hand8, setWidth_zeroExtend128_eq (by decide)]
      · rfl
  · rw [ite_eq_right hlt, ite_eq_right hlt]

private theorem div_mod_16_band {k n : Nat} (hlo : ¬ (k < 16 * n)) (hhi : k < 16 * (n + 1)) :
    k / 16 = n ∧ k % 16 = k - 16 * n := by
  have h1 : 16 * n ≤ k := Nat.not_lt.mp hlo
  have hsub : k = 16 * n + (k - 16 * n) := (Nat.add_sub_cancel' h1).symm
  have hlt : k - 16 * n < 16 := by
    rw [Nat.mul_add, Nat.mul_one] at hhi
    exact Nat.sub_lt_left_of_lt_add h1 hhi
  exact ⟨by conv => lhs; rw [hsub]; rw [Nat.mul_add_div (by decide : 0 < 16), Nat.div_eq_of_lt hlt, Nat.add_zero],
         by conv => lhs; rw [hsub]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]⟩

/-- 128-bit `TBL` 1–4 register bridges to `AtomSep.Pure.simdTbl1..4`. -/
@[simp] theorem evalSimdTblVal_tbl1_16b (t0 t1 t2 t3 idxV vd : BitVec 128) :
    evalSimdTblVal true 0#2 false t0 t1 t2 t3 idxV vd = AtomSep.Pure.simdTbl1 t0 idxV := by
  apply AtomSep.Pure.eq_of_lane8_eq; intro i hi
  rw [lane8_evalSimdTblVal true 0#2 false _ _ _ _ _ _ hi, AtomSep.Pure.lane8_tbl1 _ _ hi]
  simp only [hi, ↓reduceIte, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add, Nat.mul_one,
    Bool.false_eq_true]
  by_cases hk : (AtomSep.Pure.lane8 idxV i).toNat < 16
  · simp only [hk, ↓reduceIte, Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]
  · simp only [hk, ↓reduceIte]

@[simp] theorem evalSimdTblVal_tbl2_16b (t0 t1 t2 t3 idxV vd : BitVec 128) :
    evalSimdTblVal true 1#2 false t0 t1 t2 t3 idxV vd = AtomSep.Pure.simdTbl2 t0 t1 idxV := by
  apply AtomSep.Pure.eq_of_lane8_eq; intro i hi
  rw [lane8_evalSimdTblVal true 1#2 false _ _ _ _ _ _ hi, AtomSep.Pure.lane8_tbl2 _ _ _ hi]
  simp only [hi, ↓reduceIte, show (1#2).toNat = 1 by decide, Bool.false_eq_true]
  generalize (AtomSep.Pure.lane8 idxV i).toNat = k
  by_cases h16 : k < 16
  · simp only [h16, Nat.lt_trans h16 (by decide : 16 < 16 * (1 + 1)), ↓reduceIte,
      Nat.div_eq_of_lt h16, Nat.mod_eq_of_lt h16]
  · by_cases h32 : k < 32
    · obtain ⟨hd, hm⟩ := div_mod_16_band (n := 1) h16 h32
      simp only [h16, h32, ↓reduceIte, hd, hm]
    · simp only [h16, h32, ↓reduceIte]

@[simp] theorem evalSimdTblVal_tbl3_16b (t0 t1 t2 t3 idxV vd : BitVec 128) :
    evalSimdTblVal true 2#2 false t0 t1 t2 t3 idxV vd = AtomSep.Pure.simdTbl3 t0 t1 t2 idxV := by
  apply AtomSep.Pure.eq_of_lane8_eq; intro i hi
  rw [lane8_evalSimdTblVal true 2#2 false _ _ _ _ _ _ hi, AtomSep.Pure.lane8_tbl3 _ _ _ _ hi]
  simp only [hi, ↓reduceIte, show (2#2).toNat = 2 by decide, Bool.false_eq_true]
  generalize (AtomSep.Pure.lane8 idxV i).toNat = k
  by_cases h16 : k < 16
  · simp only [h16, Nat.lt_trans h16 (by decide : 16 < 16 * (2 + 1)), ↓reduceIte,
      Nat.div_eq_of_lt h16, Nat.mod_eq_of_lt h16]
  · by_cases h32 : k < 32
    · obtain ⟨hd, hm⟩ := div_mod_16_band (n := 1) h16 h32
      simp only [h16, h32, Nat.lt_trans h32 (by decide : 32 < 16 * (2 + 1)), ↓reduceIte, hd, hm]
    · by_cases h48 : k < 48
      · obtain ⟨hd, hm⟩ := div_mod_16_band (n := 2) h32 h48
        simp only [h16, h32, h48, ↓reduceIte, hd, hm]
      · simp only [h16, h32, h48, ↓reduceIte]

@[simp] theorem evalSimdTblVal_tbl4_16b (t0 t1 t2 t3 idxV vd : BitVec 128) :
    evalSimdTblVal true 3#2 false t0 t1 t2 t3 idxV vd = AtomSep.Pure.simdTbl4 t0 t1 t2 t3 idxV := by
  apply AtomSep.Pure.eq_of_lane8_eq; intro i hi
  rw [lane8_evalSimdTblVal true 3#2 false _ _ _ _ _ _ hi, AtomSep.Pure.lane8_tbl4 _ _ _ _ _ hi]
  simp only [hi, ↓reduceIte, show (3#2).toNat = 3 by decide, Bool.false_eq_true]
  generalize (AtomSep.Pure.lane8 idxV i).toNat = k
  by_cases h16 : k < 16
  · simp only [h16, Nat.lt_trans h16 (by decide : 16 < 16 * (3 + 1)), ↓reduceIte,
      Nat.div_eq_of_lt h16, Nat.mod_eq_of_lt h16]
  · by_cases h32 : k < 32
    · obtain ⟨hd, hm⟩ := div_mod_16_band (n := 1) h16 h32
      simp only [h16, h32, Nat.lt_trans h32 (by decide : 32 < 16 * (3 + 1)), ↓reduceIte, hd, hm]
    · by_cases h48 : k < 48
      · obtain ⟨hd, hm⟩ := div_mod_16_band (n := 2) h32 h48
        simp only [h16, h32, h48, Nat.lt_trans h48 (by decide : 48 < 16 * (3 + 1)), ↓reduceIte, hd, hm]
      · by_cases h64 : k < 64
        · obtain ⟨hd, hm⟩ := div_mod_16_band (n := 3) h48 h64
          simp only [h16, h32, h48, h64, ↓reduceIte, hd, hm]
        · simp only [h16, h32, h48, h64, ↓reduceIte]

/-- 128-bit `TBX` 1–4 register bridges to `AtomSep.Pure.simdTbx1..4`. -/
@[simp] theorem evalSimdTblVal_tbx1_16b (t0 t1 t2 t3 idxV vd : BitVec 128) :
    evalSimdTblVal true 0#2 true t0 t1 t2 t3 idxV vd = AtomSep.Pure.simdTbx1 vd t0 idxV := by
  apply AtomSep.Pure.eq_of_lane8_eq; intro i hi
  rw [lane8_evalSimdTblVal true 0#2 true _ _ _ _ _ _ hi, AtomSep.Pure.lane8_tbx1 _ _ _ hi]
  simp only [hi, ↓reduceIte, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add, Nat.mul_one]
  by_cases hk : (AtomSep.Pure.lane8 idxV i).toNat < 16
  · simp only [hk, ↓reduceIte, Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]
  · simp only [hk, ↓reduceIte]

@[simp] theorem evalSimdTblVal_tbx2_16b (t0 t1 t2 t3 idxV vd : BitVec 128) :
    evalSimdTblVal true 1#2 true t0 t1 t2 t3 idxV vd = AtomSep.Pure.simdTbx2 vd t0 t1 idxV := by
  apply AtomSep.Pure.eq_of_lane8_eq; intro i hi
  rw [lane8_evalSimdTblVal true 1#2 true _ _ _ _ _ _ hi, AtomSep.Pure.lane8_tbx2 _ _ _ _ hi]
  simp only [hi, ↓reduceIte, show (1#2).toNat = 1 by decide]
  generalize (AtomSep.Pure.lane8 idxV i).toNat = k
  by_cases h16 : k < 16
  · simp only [h16, Nat.lt_trans h16 (by decide : 16 < 16 * (1 + 1)), ↓reduceIte,
      Nat.div_eq_of_lt h16, Nat.mod_eq_of_lt h16]
  · by_cases h32 : k < 32
    · obtain ⟨hd, hm⟩ := div_mod_16_band (n := 1) h16 h32
      simp only [h16, h32, ↓reduceIte, hd, hm]
    · simp only [h16, h32, ↓reduceIte]

@[simp] theorem evalSimdTblVal_tbx3_16b (t0 t1 t2 t3 idxV vd : BitVec 128) :
    evalSimdTblVal true 2#2 true t0 t1 t2 t3 idxV vd = AtomSep.Pure.simdTbx3 vd t0 t1 t2 idxV := by
  apply AtomSep.Pure.eq_of_lane8_eq; intro i hi
  rw [lane8_evalSimdTblVal true 2#2 true _ _ _ _ _ _ hi, AtomSep.Pure.lane8_tbx3 _ _ _ _ _ hi]
  simp only [hi, ↓reduceIte, show (2#2).toNat = 2 by decide]
  generalize (AtomSep.Pure.lane8 idxV i).toNat = k
  by_cases h16 : k < 16
  · simp only [h16, Nat.lt_trans h16 (by decide : 16 < 16 * (2 + 1)), ↓reduceIte,
      Nat.div_eq_of_lt h16, Nat.mod_eq_of_lt h16]
  · by_cases h32 : k < 32
    · obtain ⟨hd, hm⟩ := div_mod_16_band (n := 1) h16 h32
      simp only [h16, h32, Nat.lt_trans h32 (by decide : 32 < 16 * (2 + 1)), ↓reduceIte, hd, hm]
    · by_cases h48 : k < 48
      · obtain ⟨hd, hm⟩ := div_mod_16_band (n := 2) h32 h48
        simp only [h16, h32, h48, ↓reduceIte, hd, hm]
      · simp only [h16, h32, h48, ↓reduceIte]

@[simp] theorem evalSimdTblVal_tbx4_16b (t0 t1 t2 t3 idxV vd : BitVec 128) :
    evalSimdTblVal true 3#2 true t0 t1 t2 t3 idxV vd = AtomSep.Pure.simdTbx4 vd t0 t1 t2 t3 idxV := by
  apply AtomSep.Pure.eq_of_lane8_eq; intro i hi
  rw [lane8_evalSimdTblVal true 3#2 true _ _ _ _ _ _ hi, AtomSep.Pure.lane8_tbx4 _ _ _ _ _ _ hi]
  simp only [hi, ↓reduceIte, show (3#2).toNat = 3 by decide]
  generalize (AtomSep.Pure.lane8 idxV i).toNat = k
  by_cases h16 : k < 16
  · simp only [h16, Nat.lt_trans h16 (by decide : 16 < 16 * (3 + 1)), ↓reduceIte,
      Nat.div_eq_of_lt h16, Nat.mod_eq_of_lt h16]
  · by_cases h32 : k < 32
    · obtain ⟨hd, hm⟩ := div_mod_16_band (n := 1) h16 h32
      simp only [h16, h32, Nat.lt_trans h32 (by decide : 32 < 16 * (3 + 1)), ↓reduceIte, hd, hm]
    · by_cases h48 : k < 48
      · obtain ⟨hd, hm⟩ := div_mod_16_band (n := 2) h32 h48
        simp only [h16, h32, h48, Nat.lt_trans h48 (by decide : 48 < 16 * (3 + 1)), ↓reduceIte, hd, hm]
      · by_cases h64 : k < 64
        · obtain ⟨hd, hm⟩ := div_mod_16_band (n := 3) h48 h64
          simp only [h16, h32, h48, h64, ↓reduceIte, hd, hm]
        · simp only [h16, h32, h48, h64, ↓reduceIte]

/-! ## 6. `evalSimdModImmRmwVal` (`ORR` / `BIC` Immediate) -/

private theorem validModImmRmw_not_movi (opc : BitVec 5) (h : validSimdModImmRmw opc = true) :
    opc.getLsbD 0 = false ∧
    let cmode := opc.extractLsb' 1 4
    ((cmode &&& 0b1001#4) == 0b0000#4 || (cmode &&& 0b1101#4) == 0b1000#4 ||
     (cmode &&& 0b1110#4) == 0b1100#4 || cmode == 0b1110#4 || cmode == 0b1111#4) = false ∧
    ((cmode &&& 0b1001#4) == 0b0001#4 || (cmode &&& 0b1101#4) == 0b1001#4) = true := by
  revert opc h; decide

private theorem not_append_64 (x : BitVec 64) : (~~~x) ++ (~~~x) = ~~~(x ++ x) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_not, BitVec.getLsbD_append, BitVec.getLsbD_append]
  by_cases h64 : k < 64
  · simp [h64, hk]
  · simp [h64, hk, show k - 64 < 64 by omega]

/-- 128-bit `ORR` modified immediate (`op = false, q = true`). -/
theorem evalSimdModImmRmwVal_orr_q (immb : BitVec 3) {opc : BitVec 5}
    (hvalid : validSimdModImmRmw opc = true) (rn : BitVec 5) (vd : BitVec 128) :
    let imm64 := advSimdExpandImm false (opc.extractLsb' 1 4) (immb ++ rn)
    evalSimdModImmRmwVal true false immb opc rn vd = vd ||| (imm64 ++ imm64) := by
  obtain ⟨ho2, hnotmovi, hrmw⟩ := validModImmRmw_not_movi opc hvalid
  unfold evalSimdModImmRmwVal evalSimdModImmExt
  dsimp only
  rw [ho2, hnotmovi, hrmw]
  rfl

/-- 64-bit zero-extended `ORR` modified immediate (`op = false, q = false`). -/
theorem evalSimdModImmRmwVal_orr_d (immb : BitVec 3) {opc : BitVec 5}
    (hvalid : validSimdModImmRmw opc = true) (rn : BitVec 5) (vd : BitVec 128) :
    let imm64 := advSimdExpandImm false (opc.extractLsb' 1 4) (immb ++ rn)
    evalSimdModImmRmwVal false false immb opc rn vd =
      ((vd.truncate 64) ||| imm64).zeroExtend 128 := by
  obtain ⟨ho2, hnotmovi, hrmw⟩ := validModImmRmw_not_movi opc hvalid
  unfold evalSimdModImmRmwVal evalSimdModImmExt
  dsimp only
  rw [ho2, hnotmovi, hrmw]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and,
    BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
    hk, decide_true]

/-- 128-bit `BIC` modified immediate (`op = true, q = true`). -/
theorem evalSimdModImmRmwVal_bic_q (immb : BitVec 3) {opc : BitVec 5}
    (hvalid : validSimdModImmRmw opc = true) (rn : BitVec 5) (vd : BitVec 128) :
    let imm64 := advSimdExpandImm true (opc.extractLsb' 1 4) (immb ++ rn)
    evalSimdModImmRmwVal true true immb opc rn vd = vd &&& ~~~(imm64 ++ imm64) := by
  obtain ⟨ho2, _, hrmw⟩ := validModImmRmw_not_movi opc hvalid
  have hnotmvni :
      let cmode := opc.extractLsb' 1 4
      ((cmode &&& 0b1001#4) == 0b0000#4 || (cmode &&& 0b1101#4) == 0b1000#4 ||
       (cmode &&& 0b1110#4) == 0b1100#4) = false := by
    revert opc hvalid; decide
  unfold evalSimdModImmRmwVal evalSimdModImmExt
  dsimp only
  rw [ho2, hnotmvni, hrmw]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_and, Bool.true_and]
  rw [not_append_64]

/-- 64-bit zero-extended `BIC` modified immediate (`op = true, q = false`). -/
theorem evalSimdModImmRmwVal_bic_d (immb : BitVec 3) {opc : BitVec 5}
    (hvalid : validSimdModImmRmw opc = true) (rn : BitVec 5) (vd : BitVec 128) :
    let imm64 := advSimdExpandImm true (opc.extractLsb' 1 4) (immb ++ rn)
    evalSimdModImmRmwVal false true immb opc rn vd =
      ((vd.truncate 64) &&& ~~~imm64).zeroExtend 128 := by
  obtain ⟨ho2, _, hrmw⟩ := validModImmRmw_not_movi opc hvalid
  have hnotmvni :
      let cmode := opc.extractLsb' 1 4
      ((cmode &&& 0b1001#4) == 0b0000#4 || (cmode &&& 0b1101#4) == 0b1000#4 ||
       (cmode &&& 0b1110#4) == 0b1100#4) = false := by
    revert opc hvalid; decide
  unfold evalSimdModImmRmwVal evalSimdModImmExt
  dsimp only
  rw [ho2, hnotmvni, hrmw]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_and, Bool.true_and]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_not, hk, decide_true, Bool.true_and]

/-! ## 7. `evalSimdTwoRegMiscVal` (`NOT`, `REV64`, `REV32`, `REV16`, `NEG`, `ABS`, `CNT`, `XTN`/`XTN2`) -/

/-- 128-bit `NOT` (`q = true, u = true, size = 00, opc = 00101`). -/
@[simp] theorem evalSimdTwoRegMiscVal_not_q (vn vd : BitVec 128) :
    evalSimdTwoRegMiscVal true true 0b00#2 0b00101#5 vn vd = ~~~vn := rfl

/-- 64-bit zero-extended `NOT` (`q = false, u = true, size = 00, opc = 00101`). -/
@[simp] theorem evalSimdTwoRegMiscVal_not_d (vn vd : BitVec 128) :
    evalSimdTwoRegMiscVal false true 0b00#2 0b00101#5 vn vd =
      ((~~~vn).truncate 64).zeroExtend 128 := rfl

/-- `NOT` on 128-bit vectors is an involution. -/
theorem evalSimdTwoRegMiscVal_not_involutive (vn vd1 vd2 : BitVec 128) :
    evalSimdTwoRegMiscVal true true 0b00#2 0b00101#5
      (evalSimdTwoRegMiscVal true true 0b00#2 0b00101#5 vn vd1) vd2 = vn := by
  simp

private theorem getLsbD_append_block_zero {n W : Nat} (a : BitVec n) (b : BitVec W) {r : Nat}
    (hr : r < W) : (a ++ b).getLsbD r = b.getLsbD r := by
  rw [BitVec.getLsbD_append, ite_eq_left hr]

private theorem getLsbD_append_block_succ {n W : Nat} (a : BitVec n) (b : BitVec W) (q r : Nat) :
    (a ++ b).getLsbD ((q + 1) * W + r) = a.getLsbD (q * W + r) := by
  have h : ¬ ((q + 1) * W + r < W) := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_left W (q * W)) (Nat.le_add_right _ r))
  rw [BitVec.getLsbD_append, ite_eq_right h]
  congr 1
  rw [Nat.add_mul, Nat.one_mul, Nat.add_right_comm, Nat.add_sub_cancel]

private theorem rev_block_lt {b m i : Nat} (hb : 0 < b) (hi : i < m * b) :
    (i / b) * b + (b - 1 - i % b) < m * b :=
  mul_add_lt_mul (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi))
    (Nat.lt_of_le_of_lt (Nat.sub_le (b - 1) _) (Nat.sub_lt hb Nat.zero_lt_one))

private theorem rev_block_inv {b i : Nat} (hb : 0 < b) :
    let j := (i / b) * b + (b - 1 - i % b)
    (j / b) * b + (b - 1 - j % b) = i := by
  dsimp only
  have hlt : b - 1 - i % b < b :=
    Nat.lt_of_le_of_lt (Nat.sub_le (b - 1) _) (Nat.sub_lt hb Nat.zero_lt_one)
  rw [mul_add_div_eq hb hlt, mul_add_mod_eq hlt,
    Nat.sub_sub_self (Nat.le_sub_one_of_lt (Nat.mod_lt i hb)), Nat.mul_comm]
  exact Nat.div_add_mod i b

private theorem rev_lanes_bit {N w : Nat} (hdvd : (N / w) * w = N)
    (word mask : BitVec N) (hmask : ∀ m, mask.getLsbD m = decide (m < w))
    {j k : Nat} (hj : j < N / w) (hk : k < w) :
    let subLanes := N / w
    let rev := (List.range subLanes).foldl (fun acc i =>
      acc ||| (((word >>> (i * w)) &&& mask) <<< ((subLanes - 1 - i) * w))) 0#N
    rev.getLsbD (j * w + k) = word.getLsbD ((subLanes - 1 - j) * w + k) := by
  have hbit : j * w + k < N := by rw [← hdvd]; exact mul_add_lt_mul hj hk
  have hnw_pos : 0 < N / w := Nat.lt_of_le_of_lt (Nat.zero_le j) hj
  have hrev_lt : N / w - 1 - j < N / w :=
    Nat.lt_of_le_of_lt (Nat.sub_le (N / w - 1) j) (Nat.sub_lt hnw_pos Nat.zero_lt_one)
  have hfold : ∀ n : Nat, n ≤ N / w →
      ((List.range n).foldl (fun acc i =>
        acc ||| (((word >>> (i * w)) &&& mask) <<< ((N / w - 1 - i) * w))) 0#N).getLsbD
          (j * w + k) =
        if N / w - 1 - j < n then word.getLsbD ((N / w - 1 - j) * w + k) else false := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [List.range_zero, List.foldl_nil, BitVec.getLsbD_zero, Nat.not_lt_zero, ↓reduceIte]
    | succ m ih =>
      intro hle
      have hmle : m ≤ N / w := Nat.le_of_succ_le hle
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        BitVec.getLsbD_or, ih hmle, BitVec.getLsbD_shiftLeft, decide_eq_true hbit, Bool.true_and]
      by_cases hmeq : m = N / w - 1 - j
      · subst hmeq
        have hpos : N / w - 1 - (N / w - 1 - j) = j := Nat.sub_sub_self (Nat.le_sub_one_of_lt hj)
        have hge : ¬ (j * w + k < j * w) := Nat.not_lt.mpr (Nat.le_add_right _ _)
        rw [hpos, decide_eq_false hge, Bool.not_false, Bool.true_and, Nat.add_sub_cancel_left,
          BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, hmask, decide_eq_true hk, Bool.and_true,
          ite_eq_right (Nat.lt_irrefl _), Bool.false_or, ite_eq_left (Nat.lt_succ_self _)]
      · have hne : j ≠ N / w - 1 - m := fun heq =>
          hmeq (by rw [heq, Nat.sub_sub_self (Nat.le_sub_one_of_lt hle)])
        have hterm : (!decide (j * w + k < (N / w - 1 - m) * w) &&
            ((word >>> (m * w)) &&& mask).getLsbD (j * w + k - (N / w - 1 - m) * w)) = false := by
          by_cases hlt : j < N / w - 1 - m
          · have hlt' : j * w + k < (N / w - 1 - m) * w := mul_add_lt_mul hlt hk
            rw [decide_eq_true hlt', Bool.not_true, Bool.false_and]
          · have hgt : N / w - 1 - m < j :=
              Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (Ne.symm hne)
            have hle' : (N / w - 1 - m) * w + w ≤ j * w := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right w hgt
            have hge : ¬ (j * w + k < (N / w - 1 - m) * w) :=
              Nat.not_lt.mpr (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ w) hle') (Nat.le_add_right _ k))
            have hsub : ¬ (j * w + k - (N / w - 1 - m) * w < w) :=
              Nat.not_lt.mpr (Nat.le_sub_of_add_le'
                (Nat.le_trans hle' (Nat.le_add_right _ k)))
            rw [decide_eq_false hge, Bool.not_false, Bool.true_and,
              BitVec.getLsbD_and, hmask, decide_eq_false hsub, Bool.and_false]
        rw [hterm, Bool.or_false]
        have hiff : (N / w - 1 - j < m + 1) ↔ (N / w - 1 - j < m) :=
          ⟨fun h => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) (Ne.symm hmeq), Nat.lt_succ_of_lt⟩
        simp only [hiff]
  have hres := hfold (N / w) (Nat.le_refl _)
  rw [ite_eq_left hrev_lt] at hres
  exact hres

private def rev64Fold (w : Nat) (d : BitVec 64) : BitVec 64 :=
  let subLanes := 64 / w
  let m64 : BitVec 64 := (1#64 <<< w) - 1#64
  (List.range subLanes).foldl (fun acc i =>
    acc ||| (((d >>> (i * w)) &&& m64) <<< ((subLanes - 1 - i) * w))) 0#64

private theorem rev64_dword_bit {w : Nat} (hw : w = 8 ∨ w = 16 ∨ w = 32)
    (d : BitVec 64) {j k : Nat} (hj : j < 64 / w) (hk : k < w) :
    (rev64Fold w d).getLsbD (j * w + k) = d.getLsbD ((64 / w - 1 - j) * w + k) :=
  rev_lanes_bit (N := 64) (w := w)
    (by rcases hw with rfl | rfl | rfl <;> decide)
    d ((1#64 <<< w) - 1#64)
    (fun m => bitMask_getLsbD (n := 64) (by rcases hw with rfl | rfl | rfl <;> decide) m)
    hj hk

private theorem evalSimdTwoRegMiscVal_rev64_eq (q : Bool) (size : BitVec 2)
    (hsz : (size != 0b11#2) = true) (vn vd : BitVec 128) :
    let w := 8 <<< size.toNat
    evalSimdTwoRegMiscVal q false size 0b00000#5 vn vd =
      (if q then rev64Fold w (vn.extractLsb' 64 64) else 0#64) ++
        rev64Fold w (vn.truncate 64) := by
  unfold evalSimdTwoRegMiscVal
  simp only [Bool.not_false, Bool.true_and, beq_self_eq_true, hsz, ↓reduceIte]
  have hfold : ∀ d : BitVec 64,
      Id.run (do
        let mut acc : BitVec 64 := 0#64
        let m64 : BitVec 64 := (1#64 <<< (8 <<< size.toNat)) - 1#64
        for i in [0:64 / (8 <<< size.toNat)] do
          let elem := (d >>> (i * (8 <<< size.toNat))) &&& m64
          acc := acc ||| (elem <<< ((64 / (8 <<< size.toNat) - 1 - i) * (8 <<< size.toNat)))
        return acc) = rev64Fold (8 <<< size.toNat) d :=
    fun d => forIn_range_eq_foldl _ 0#64 _
  simp only [hfold]

private theorem rev64_hi_idx {b i : Nat} (hge : b ≤ i) (hi : i < 2 * b) :
    b + (b - 1 - (i - b)) = 3 * b - 1 - i := by
  have h1 : i - b < b := sub_lt_of_lt_double (Nat.not_lt.mpr hge) hi
  have h2 : i - b ≤ b - 1 := Nat.le_sub_one_of_lt h1
  have h3 : 3 * b = b + 2 * b := by rw [Nat.succ_mul, Nat.add_comm]
  have h4 : 2 * b = b + b := Nat.two_mul b
  have hbpos : 1 ≤ b := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at h1; exact Nat.not_lt_zero _ h1)
  have h5 : b + (b - 1 - (i - b)) + i = 3 * b - 1 := by
    calc b + (b - 1 - (i - b)) + i
        = b + ((b - 1 - (i - b)) + (i - b) + b) := by
          rw [Nat.add_assoc, Nat.add_assoc, Nat.sub_add_cancel hge]
      _ = b + ((b - 1) + b) := by rw [Nat.sub_add_cancel h2]
      _ = b + (b + b - 1) := by rw [← Nat.sub_add_comm hbpos]
      _ = b + 2 * b - 1 := by rw [← h4, ← Nat.add_sub_assoc (Nat.le_trans hbpos (by rw [h4]; exact Nat.le_add_right b b))]
      _ = 3 * b - 1 := by rw [← h3]
  rw [← h5, Nat.add_sub_cancel]

private theorem rev64_lane_bit {w : Nat} (hw : w = 8 ∨ w = 16 ∨ w = 32) (q : Bool) (vn : BitVec 128)
    {i k : Nat} (hi : i < 128 / w) (hk : k < w) :
    ((if q then rev64Fold w (vn.extractLsb' 64 64) else 0#64) ++
      rev64Fold w (vn.truncate 64)).getLsbD (i * w + k) =
      if i < (if q then 128 / w else 64 / w) then
        vn.getLsbD ((if i < 64 / w then (64 / w - 1) - i else (192 / w - 1) - i) * w + k)
      else false := by
  have hsub : (64 / w) * w = 64 := by rcases hw with rfl | rfl | rfl <;> decide
  have h2sub : 128 / w = 2 * (64 / w) := by rcases hw with rfl | rfl | rfl <;> decide
  have h3sub : 192 / w = 3 * (64 / w) := by rcases hw with rfl | rfl | rfl <;> decide
  have hlo_le : 64 / w ≤ 128 / w := by rcases hw with rfl | rfl | rfl <;> decide
  have hpos : 0 < 64 / w := by rcases hw with rfl | rfl | rfl <;> decide
  by_cases hi_lo : i < 64 / w
  · have hltq : i < (if q then 128 / w else 64 / w) := by
      cases q
      · exact hi_lo
      · exact Nat.lt_of_lt_of_le hi_lo hlo_le
    have h64 : i * w + k < 64 := Nat.lt_of_lt_of_eq (mul_add_lt_mul hi_lo hk) hsub
    have hrev_lt : 64 / w - 1 - i < 64 / w :=
      Nat.lt_of_le_of_lt (Nat.sub_le _ i) (Nat.sub_lt hpos Nat.zero_lt_one)
    have hrev64 : (64 / w - 1 - i) * w + k < 64 := Nat.lt_of_lt_of_eq (mul_add_lt_mul hrev_lt hk) hsub
    rw [getLsbD_append_block_zero _ _ h64, ite_eq_left hltq, ite_eq_left hi_lo,
      rev64_dword_bit hw (vn.truncate 64) hi_lo hk, BitVec.truncate, BitVec.getLsbD_setWidth,
      decide_eq_true hrev64, Bool.true_and]
  · have hge : 64 / w ≤ i := Nat.not_lt.mp hi_lo
    have hi2 : i < 2 * (64 / w) := by rw [← h2sub]; exact hi
    have hisub_lt : i - 64 / w < 64 / w := sub_lt_of_lt_double hi_lo hi2
    have hidx : i * w + k = (0 + 1) * 64 + ((i - 64 / w) * w + k) := by
      rw [Nat.zero_add, Nat.one_mul, ← Nat.add_assoc]
      conv => rhs; arg 1; arg 1; rw [← hsub]
      rw [← Nat.add_mul, Nat.add_sub_cancel' hge]
    rw [hidx, getLsbD_append_block_succ, Nat.zero_mul, Nat.zero_add]
    cases q
    · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true,
        ite_eq_right hi_lo, BitVec.getLsbD_zero]
    · rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left hi, ite_eq_right hi_lo,
        rev64_dword_bit hw (vn.extractLsb' 64 64) hisub_lt hk, BitVec.getLsbD_extractLsb']
      have hrev_lt : 64 / w - 1 - (i - 64 / w) < 64 / w :=
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hpos Nat.zero_lt_one)
      have hrev64 : (64 / w - 1 - (i - 64 / w)) * w + k < 64 :=
        Nat.lt_of_lt_of_eq (mul_add_lt_mul hrev_lt hk) hsub
      rw [decide_eq_true hrev64, Bool.true_and]
      congr 1
      rw [← Nat.add_assoc]
      conv => lhs; arg 1; arg 1; rw [← hsub]
      rw [← Nat.add_mul, rev64_hi_idx hge hi2, ← h3sub]

private theorem lane8_evalSimdTwoRegMiscVal_rev64_gen (q : Bool) (vn vd : BitVec 128)
    {i : Nat} (hi : i < 16) :
    AtomSep.Pure.lane8 (evalSimdTwoRegMiscVal q false 0b00#2 0b00000#5 vn vd) i =
      if i < (if q then 16 else 8) then
        AtomSep.Pure.lane8 vn (if i < 8 then 7 - i else 23 - i)
      else 0#8 := by
  rw [evalSimdTwoRegMiscVal_rev64_eq q 0b00#2 rfl vn vd]
  change AtomSep.Pure.lane8 ((if q then rev64Fold 8 (vn.extractLsb' 64 64) else 0#64) ++
    rev64Fold 8 (vn.truncate 64)) i = _
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [AtomSep.Pure.getLsbD_lane8 _ i k hk, rev64_lane_bit (Or.inl rfl) q vn hi hk]
  by_cases hlt : i < (if q then 16 else 8)
  · rw [ite_eq_left hlt, ite_eq_left hlt, AtomSep.Pure.getLsbD_lane8 _ _ k hk]
  · rw [ite_eq_right hlt, ite_eq_right hlt, BitVec.getLsbD_zero]

private theorem lane16_evalSimdTwoRegMiscVal_rev64_gen (q : Bool) (vn vd : BitVec 128)
    {i : Nat} (hi : i < 8) :
    AtomSep.Pure.lane16 (evalSimdTwoRegMiscVal q false 0b01#2 0b00000#5 vn vd) i =
      if i < (if q then 8 else 4) then
        AtomSep.Pure.lane16 vn (if i < 4 then 3 - i else 11 - i)
      else 0#16 := by
  rw [evalSimdTwoRegMiscVal_rev64_eq q 0b01#2 rfl vn vd]
  change AtomSep.Pure.lane16 ((if q then rev64Fold 16 (vn.extractLsb' 64 64) else 0#64) ++
    rev64Fold 16 (vn.truncate 64)) i = _
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [AtomSep.Pure.getLsbD_lane16 _ i k hk, rev64_lane_bit (Or.inr (Or.inl rfl)) q vn hi hk]
  by_cases hlt : i < (if q then 8 else 4)
  · rw [ite_eq_left hlt, ite_eq_left hlt, AtomSep.Pure.getLsbD_lane16 _ _ k hk]
  · rw [ite_eq_right hlt, ite_eq_right hlt, BitVec.getLsbD_zero]

private theorem lane32_evalSimdTwoRegMiscVal_rev64_gen (q : Bool) (vn vd : BitVec 128)
    {i : Nat} (hi : i < 4) :
    AtomSep.Pure.lane32 (evalSimdTwoRegMiscVal q false 0b10#2 0b00000#5 vn vd) i =
      if i < (if q then 4 else 2) then
        AtomSep.Pure.lane32 vn (if i < 2 then 1 - i else 5 - i)
      else 0#32 := by
  rw [evalSimdTwoRegMiscVal_rev64_eq q 0b10#2 rfl vn vd]
  change AtomSep.Pure.lane32 ((if q then rev64Fold 32 (vn.extractLsb' 64 64) else 0#64) ++
    rev64Fold 32 (vn.truncate 64)) i = _
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [AtomSep.Pure.getLsbD_lane32 _ i k hk, rev64_lane_bit (Or.inr (Or.inr rfl)) q vn hi hk]
  by_cases hlt : i < (if q then 4 else 2)
  · rw [ite_eq_left hlt, ite_eq_left hlt, AtomSep.Pure.getLsbD_lane32 _ _ k hk]
  · rw [ite_eq_right hlt, ite_eq_right hlt, BitVec.getLsbD_zero]

/-- 128-bit `REV64` bridges to `AtomSep.Pure.simdRev64_{8,16,32}`. -/
@[simp] theorem evalSimdTwoRegMiscVal_rev64_16b (vn vd : BitVec 128) :
    evalSimdTwoRegMiscVal true false 0b00#2 0b00000#5 vn vd = AtomSep.Pure.simdRev64_8 vn := by
  apply AtomSep.Pure.eq_of_lane8_eq; intro i hi
  rw [lane8_evalSimdTwoRegMiscVal_rev64_gen true vn vd hi, AtomSep.Pure.lane8_simdRev64_8 _ hi]
  simp only [↓reduceIte, hi]

@[simp] theorem evalSimdTwoRegMiscVal_rev64_8h (vn vd : BitVec 128) :
    evalSimdTwoRegMiscVal true false 0b01#2 0b00000#5 vn vd = AtomSep.Pure.simdRev64_16 vn := by
  apply AtomSep.Pure.eq_of_lane16_eq; intro i hi
  rw [lane16_evalSimdTwoRegMiscVal_rev64_gen true vn vd hi, AtomSep.Pure.lane16_simdRev64_16 _ hi]
  simp only [↓reduceIte, hi]

@[simp] theorem evalSimdTwoRegMiscVal_rev64_4s (vn vd : BitVec 128) :
    evalSimdTwoRegMiscVal true false 0b10#2 0b00000#5 vn vd = AtomSep.Pure.simdRev64_32 vn := by
  apply AtomSep.Pure.eq_of_lane32_eq; intro i hi
  rw [lane32_evalSimdTwoRegMiscVal_rev64_gen true vn vd hi, AtomSep.Pure.lane32_simdRev64_32 _ hi]
  simp only [↓reduceIte, hi]

/-- 64-bit `REV64` lane laws (`8B` / `4H` / `2S`). -/
theorem lane8_evalSimdTwoRegMiscVal_rev64_8b (vn vd : BitVec 128) {i : Nat} (hi : i < 16) :
    AtomSep.Pure.lane8 (evalSimdTwoRegMiscVal false false 0b00#2 0b00000#5 vn vd) i =
      if i < 8 then AtomSep.Pure.lane8 vn (7 - i) else 0#8 := by
  rw [lane8_evalSimdTwoRegMiscVal_rev64_gen false vn vd hi]
  by_cases h8 : i < 8 <;> simp only [Bool.false_eq_true, ↓reduceIte, h8]

theorem lane16_evalSimdTwoRegMiscVal_rev64_4h (vn vd : BitVec 128) {i : Nat} (hi : i < 8) :
    AtomSep.Pure.lane16 (evalSimdTwoRegMiscVal false false 0b01#2 0b00000#5 vn vd) i =
      if i < 4 then AtomSep.Pure.lane16 vn (3 - i) else 0#16 := by
  rw [lane16_evalSimdTwoRegMiscVal_rev64_gen false vn vd hi]
  by_cases h4 : i < 4 <;> simp only [Bool.false_eq_true, ↓reduceIte, h4]

theorem lane32_evalSimdTwoRegMiscVal_rev64_2s (vn vd : BitVec 128) {i : Nat} (hi : i < 4) :
    AtomSep.Pure.lane32 (evalSimdTwoRegMiscVal false false 0b10#2 0b00000#5 vn vd) i =
      if i < 2 then AtomSep.Pure.lane32 vn (1 - i) else 0#32 := by
  rw [lane32_evalSimdTwoRegMiscVal_rev64_gen false vn vd hi]
  by_cases h2 : i < 2 <;> simp only [Bool.false_eq_true, ↓reduceIte, h2]

/-- 128-bit `REV64` involutions (`16B` / `8H` / `4S`). -/
theorem evalSimdTwoRegMiscVal_rev64_16b_involutive (vn vd1 vd2 : BitVec 128) :
    evalSimdTwoRegMiscVal true false 0b00#2 0b00000#5
      (evalSimdTwoRegMiscVal true false 0b00#2 0b00000#5 vn vd1) vd2 = vn := by
  simp

theorem evalSimdTwoRegMiscVal_rev64_8h_involutive (vn vd1 vd2 : BitVec 128) :
    evalSimdTwoRegMiscVal true false 0b01#2 0b00000#5
      (evalSimdTwoRegMiscVal true false 0b01#2 0b00000#5 vn vd1) vd2 = vn := by
  simp

theorem evalSimdTwoRegMiscVal_rev64_4s_involutive (vn vd1 vd2 : BitVec 128) :
    evalSimdTwoRegMiscVal true false 0b10#2 0b00000#5
      (evalSimdTwoRegMiscVal true false 0b10#2 0b00000#5 vn vd1) vd2 = vn := by
  simp

private def rev32Fold (w : Nat) (word : BitVec 32) : BitVec 32 :=
  let subLanes := 32 / w
  let m32 : BitVec 32 := ((1#64 <<< w) - 1#64).truncate 32
  (List.range subLanes).foldl (fun acc i =>
    acc ||| (((word >>> (i * w)) &&& m32) <<< ((subLanes - 1 - i) * w))) 0#32

private theorem rev32_word_bit {w : Nat} (hw : w = 8 ∨ w = 16)
    (word : BitVec 32) {j k : Nat} (hj : j < 32 / w) (hk : k < w) :
    (rev32Fold w word).getLsbD (j * w + k) = word.getLsbD ((32 / w - 1 - j) * w + k) := by
  have hm32 : ∀ m, ((((1#64 <<< w) - 1#64 : BitVec 64).truncate 32)).getLsbD m = decide (m < w) := by
    intro m
    rw [BitVec.truncate, BitVec.getLsbD_setWidth,
      bitMask_getLsbD (n := 64) (by rcases hw with rfl | rfl <;> decide)]
    by_cases hm : m < 32
    · rw [decide_eq_true hm, Bool.true_and]
    · have hw32 : w ≤ 32 := by rcases hw with rfl | rfl <;> decide
      have hge : ¬ (m < w) := Nat.not_lt.mpr (Nat.le_trans hw32 (Nat.not_lt.mp hm))
      rw [decide_eq_false hm, decide_eq_false hge, Bool.false_and]
  exact rev_lanes_bit (N := 32) (w := w)
    (by rcases hw with rfl | rfl <;> decide)
    word (((1#64 <<< w) - 1#64).truncate 32) hm32 hj hk

private theorem evalSimdTwoRegMiscVal_rev32_eq (q : Bool) (size : BitVec 2)
    (hsz : size.toNat < 2) (vn vd : BitVec 128) :
    let w := 8 <<< size.toNat
    evalSimdTwoRegMiscVal q true size 0b00000#5 vn vd =
      (((if q then rev32Fold w (vn.extractLsb' 96 32) else 0#32) ++
        (if q then rev32Fold w (vn.extractLsb' 64 32) else 0#32)) ++
        rev32Fold w (vn.extractLsb' 32 32)) ++
        rev32Fold w (vn.extractLsb' 0 32) := by
  unfold evalSimdTwoRegMiscVal
  simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.true_and,
    beq_self_eq_true, hsz, decide_true]
  have hfold : ∀ word : BitVec 32,
      Id.run (do
        let mut acc : BitVec 32 := 0#32
        let m32 : BitVec 64 := (1#64 <<< (8 <<< size.toNat)) - 1#64
        for i in [0:32 / (8 <<< size.toNat)] do
          let elem := (word >>> (i * (8 <<< size.toNat))) &&& (m32.truncate 32)
          acc := acc ||| (elem <<< ((32 / (8 <<< size.toNat) - 1 - i) * (8 <<< size.toNat)))
        return acc) = rev32Fold (8 <<< size.toNat) word :=
    fun word => forIn_range_eq_foldl _ 0#32 _
  simp only [hfold]

private theorem rev32_lane_bit {w : Nat} (hw : w = 8 ∨ w = 16) (q : Bool) (vn : BitVec 128)
    {i k : Nat} (hi : i < 128 / w) (hk : k < w) :
    let b := 32 / w
    ((((if q then rev32Fold w (vn.extractLsb' 96 32) else 0#32) ++
       (if q then rev32Fold w (vn.extractLsb' 64 32) else 0#32)) ++
       rev32Fold w (vn.extractLsb' 32 32)) ++
       rev32Fold w (vn.extractLsb' 0 32)).getLsbD (i * w + k) =
      if i < (if q then 128 / w else 64 / w) then
        vn.getLsbD (((i / b) * b + (b - 1 - i % b)) * w + k)
      else false := by
  dsimp only
  have hbw : (32 / w) * w = 32 := by rcases hw with rfl | rfl <;> decide
  have hbpos : 0 < 32 / w := by rcases hw with rfl | rfl <;> decide
  have h4b : 128 / w = 4 * (32 / w) := by rcases hw with rfl | rfl <;> decide
  have h2b : 64 / w = 2 * (32 / w) := by rcases hw with rfl | rfl <;> decide
  have hq4 : i / (32 / w) < 4 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← h4b]; exact hi)
  have hr : i % (32 / w) < 32 / w := Nat.mod_lt i hbpos
  have hr32 : (i % (32 / w)) * w + k < 32 := Nat.lt_of_lt_of_eq (mul_add_lt_mul hr hk) hbw
  have hrev_r : 32 / w - 1 - i % (32 / w) < 32 / w :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hbpos Nat.zero_lt_one)
  have hrev32 : (32 / w - 1 - i % (32 / w)) * w + k < 32 :=
    Nat.lt_of_lt_of_eq (mul_add_lt_mul hrev_r hk) hbw
  have hdecomp : i * w + k = (i / (32 / w)) * 32 + ((i % (32 / w)) * w + k) := by
    have hd : (i / (32 / w)) * (32 / w) + i % (32 / w) = i := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod i (32 / w)
    conv => lhs; arg 1; arg 1; rw [← hd]
    rw [Nat.add_mul, Nat.mul_assoc, hbw, Nat.add_assoc]
  have hrhs_decomp (c : Nat) (hc : i / (32 / w) = c) :
      c * 32 + ((32 / w - 1 - i % (32 / w)) * w + k) =
        ((i / (32 / w)) * (32 / w) + (32 / w - 1 - i % (32 / w))) * w + k := by
    rw [hc, Nat.add_mul, Nat.mul_assoc, hbw, Nat.add_assoc]
  have hi_eq (c : Nat) (hc : i / (32 / w) = c) : i = c * (32 / w) + i % (32 / w) := by
    have := Nat.div_add_mod i (32 / w); rw [hc, Nat.mul_comm] at this; exact this.symm
  rw [hdecomp]
  rcases lt4_cases hq4 with hq | hq | hq | hq
  · have hlt2b : i < 64 / w := by
      rw [hi_eq 0 hq, Nat.zero_mul, Nat.zero_add, h2b]
      exact Nat.lt_of_lt_of_le hr (Nat.le_mul_of_pos_left _ (by decide))
    have hltq : i < (if q then 128 / w else 64 / w) := by cases q; exact hlt2b; exact hi
    rw [hq, Nat.zero_mul, Nat.zero_add, getLsbD_append_block_zero _ _ hr32, ite_eq_left hltq,
      rev32_word_bit hw _ hr hk, BitVec.getLsbD_extractLsb', decide_eq_true hrev32, Bool.true_and,
      hrhs_decomp 0 hq, hq]
  · have hlt2b : i < 64 / w := by
      rw [hi_eq 1 hq, Nat.one_mul, h2b, Nat.two_mul]
      exact Nat.add_lt_add_left hr _
    have hltq : i < (if q then 128 / w else 64 / w) := by cases q; exact hlt2b; exact hi
    rw [hq, getLsbD_append_block_succ (q := 0), Nat.zero_mul, Nat.zero_add,
      getLsbD_append_block_zero _ _ hr32, ite_eq_left hltq,
      rev32_word_bit hw _ hr hk, BitVec.getLsbD_extractLsb', decide_eq_true hrev32, Bool.true_and,
      hrhs_decomp 1 hq, hq]
  · have hge2b : ¬ (i < 64 / w) := by
      rw [hi_eq 2 hq, h2b]; exact Nat.not_lt.mpr (Nat.le_add_right _ _)
    rw [hq, getLsbD_append_block_succ (q := 1), getLsbD_append_block_succ (q := 0),
      Nat.zero_mul, Nat.zero_add, getLsbD_append_block_zero _ _ hr32]
    cases q
    · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, ite_eq_right hge2b,
        BitVec.getLsbD_zero]
    · rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left hi,
        rev32_word_bit hw _ hr hk, BitVec.getLsbD_extractLsb', decide_eq_true hrev32, Bool.true_and,
        hrhs_decomp 2 hq, hq]
  · have hge2b : ¬ (i < 64 / w) := by
      rw [hi_eq 3 hq, h2b]
      exact Nat.not_lt.mpr (Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 2 ≤ 3)) (Nat.le_add_right _ _))
    rw [hq, getLsbD_append_block_succ (q := 2), getLsbD_append_block_succ (q := 1),
      getLsbD_append_block_succ (q := 0), Nat.zero_mul, Nat.zero_add]
    cases q
    · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, ite_eq_right hge2b,
        BitVec.getLsbD_zero]
    · rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left hi,
        rev32_word_bit hw _ hr hk, BitVec.getLsbD_extractLsb', decide_eq_true hrev32, Bool.true_and,
        hrhs_decomp 3 hq, hq]

/-- Byte-lane index law for `REV32` (`size = 00`, `8B` / `16B`). -/
theorem lane8_evalSimdTwoRegMiscVal_rev32_8 (q : Bool) (vn vd : BitVec 128)
    {i : Nat} (hi : i < 16) :
    AtomSep.Pure.lane8 (evalSimdTwoRegMiscVal q true 0b00#2 0b00000#5 vn vd) i =
      if i < (if q then 16 else 8) then
        AtomSep.Pure.lane8 vn ((i / 4) * 4 + (3 - i % 4))
      else 0#8 := by
  rw [evalSimdTwoRegMiscVal_rev32_eq q 0b00#2 (by decide) vn vd]
  change AtomSep.Pure.lane8
    ((((if q then rev32Fold 8 (vn.extractLsb' 96 32) else 0#32) ++
       (if q then rev32Fold 8 (vn.extractLsb' 64 32) else 0#32)) ++
       rev32Fold 8 (vn.extractLsb' 32 32)) ++
       rev32Fold 8 (vn.extractLsb' 0 32)) i = _
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [AtomSep.Pure.getLsbD_lane8 _ i k hk, rev32_lane_bit (Or.inl rfl) q vn hi hk]
  by_cases hlt : i < (if q then 16 else 8)
  · rw [ite_eq_left hlt, ite_eq_left hlt, AtomSep.Pure.getLsbD_lane8 _ _ k hk]
  · rw [ite_eq_right hlt, ite_eq_right hlt, BitVec.getLsbD_zero]

/-- 16-bit lane index law for `REV32` (`size = 01`, `4H` / `8H`). -/
theorem lane16_evalSimdTwoRegMiscVal_rev32_16 (q : Bool) (vn vd : BitVec 128)
    {i : Nat} (hi : i < 8) :
    AtomSep.Pure.lane16 (evalSimdTwoRegMiscVal q true 0b01#2 0b00000#5 vn vd) i =
      if i < (if q then 8 else 4) then
        AtomSep.Pure.lane16 vn ((i / 2) * 2 + (1 - i % 2))
      else 0#16 := by
  rw [evalSimdTwoRegMiscVal_rev32_eq q 0b01#2 (by decide) vn vd]
  change AtomSep.Pure.lane16
    ((((if q then rev32Fold 16 (vn.extractLsb' 96 32) else 0#32) ++
       (if q then rev32Fold 16 (vn.extractLsb' 64 32) else 0#32)) ++
       rev32Fold 16 (vn.extractLsb' 32 32)) ++
       rev32Fold 16 (vn.extractLsb' 0 32)) i = _
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [AtomSep.Pure.getLsbD_lane16 _ i k hk, rev32_lane_bit (Or.inr rfl) q vn hi hk]
  by_cases hlt : i < (if q then 8 else 4)
  · rw [ite_eq_left hlt, ite_eq_left hlt, AtomSep.Pure.getLsbD_lane16 _ _ k hk]
  · rw [ite_eq_right hlt, ite_eq_right hlt, BitVec.getLsbD_zero]

/-- 128-bit `REV32` involutions (`16B` and `8H`). -/
@[simp] theorem evalSimdTwoRegMiscVal_rev32_16b_involutive (vn vd1 vd2 : BitVec 128) :
    evalSimdTwoRegMiscVal true true 0b00#2 0b00000#5
      (evalSimdTwoRegMiscVal true true 0b00#2 0b00000#5 vn vd1) vd2 = vn := by
  apply AtomSep.Pure.eq_of_lane8_eq; intro i hi
  rw [lane8_evalSimdTwoRegMiscVal_rev32_8 true _ vd2 hi, ite_eq_left rfl, ite_eq_left hi]
  have hidx16 : (i / 4) * 4 + (3 - i % 4) < 16 := rev_block_lt (b := 4) (m := 4) (by decide) hi
  rw [lane8_evalSimdTwoRegMiscVal_rev32_8 true vn vd1 hidx16, ite_eq_left rfl, ite_eq_left hidx16,
    rev_block_inv (b := 4) (by decide)]

@[simp] theorem evalSimdTwoRegMiscVal_rev32_8h_involutive (vn vd1 vd2 : BitVec 128) :
    evalSimdTwoRegMiscVal true true 0b01#2 0b00000#5
      (evalSimdTwoRegMiscVal true true 0b01#2 0b00000#5 vn vd1) vd2 = vn := by
  apply AtomSep.Pure.eq_of_lane16_eq; intro i hi
  rw [lane16_evalSimdTwoRegMiscVal_rev32_16 true _ vd2 hi, ite_eq_left rfl, ite_eq_left hi]
  have hidx8 : (i / 2) * 2 + (1 - i % 2) < 8 := rev_block_lt (b := 2) (m := 4) (by decide) hi
  rw [lane16_evalSimdTwoRegMiscVal_rev32_16 true vn vd1 hidx8, ite_eq_left rfl, ite_eq_left hidx8,
    rev_block_inv (b := 2) (by decide)]

private theorem getLsbD_append8 (x7 x6 x5 x4 x3 x2 x1 x0 : BitVec 8) {j k : Nat}
    (hj : j < 8) (hk : k < 8) :
    (((((((x7 ++ x6) ++ x5) ++ x4) ++ x3) ++ x2) ++ x1) ++ x0).getLsbD (j * 8 + k) =
      (match j with
       | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3
       | 4 => x4 | 5 => x5 | 6 => x6 | _ => x7).getLsbD k := by
  rcases lt8_cases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [Nat.zero_mul, Nat.zero_add, getLsbD_append_block_zero _ _ hk]; rfl
  · rw [getLsbD_append_block_succ (q := 0), Nat.zero_mul, Nat.zero_add,
      getLsbD_append_block_zero _ _ hk]; rfl
  · rw [getLsbD_append_block_succ (q := 1), getLsbD_append_block_succ (q := 0),
      Nat.zero_mul, Nat.zero_add, getLsbD_append_block_zero _ _ hk]; rfl
  · rw [getLsbD_append_block_succ (q := 2), getLsbD_append_block_succ (q := 1),
      getLsbD_append_block_succ (q := 0), Nat.zero_mul, Nat.zero_add,
      getLsbD_append_block_zero _ _ hk]; rfl
  · rw [getLsbD_append_block_succ (q := 3), getLsbD_append_block_succ (q := 2),
      getLsbD_append_block_succ (q := 1), getLsbD_append_block_succ (q := 0),
      Nat.zero_mul, Nat.zero_add, getLsbD_append_block_zero _ _ hk]; rfl
  · rw [getLsbD_append_block_succ (q := 4), getLsbD_append_block_succ (q := 3),
      getLsbD_append_block_succ (q := 2), getLsbD_append_block_succ (q := 1),
      getLsbD_append_block_succ (q := 0), Nat.zero_mul, Nat.zero_add,
      getLsbD_append_block_zero _ _ hk]; rfl
  · rw [getLsbD_append_block_succ (q := 5), getLsbD_append_block_succ (q := 4),
      getLsbD_append_block_succ (q := 3), getLsbD_append_block_succ (q := 2),
      getLsbD_append_block_succ (q := 1), getLsbD_append_block_succ (q := 0),
      Nat.zero_mul, Nat.zero_add, getLsbD_append_block_zero _ _ hk]; rfl
  · rw [getLsbD_append_block_succ (q := 6), getLsbD_append_block_succ (q := 5),
      getLsbD_append_block_succ (q := 4), getLsbD_append_block_succ (q := 3),
      getLsbD_append_block_succ (q := 2), getLsbD_append_block_succ (q := 1),
      getLsbD_append_block_succ (q := 0), Nat.zero_mul, Nat.zero_add]; rfl

private theorem rev16_64_byte_bit (d : BitVec 64) {j k : Nat} (hj : j < 8) (hk : k < 8) :
    (rev16_64 d).getLsbD (j * 8 + k) = d.getLsbD (((j / 2) * 2 + (1 - j % 2)) * 8 + k) := by
  unfold rev16_64
  dsimp only
  rw [getLsbD_append8 _ _ _ _ _ _ _ _ hj hk]
  rcases lt8_cases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and]

private theorem evalSimdTwoRegMiscVal_rev16_eq (q : Bool) (vn vd : BitVec 128) :
    evalSimdTwoRegMiscVal q false 0b00#2 0b00001#5 vn vd =
      (if q then rev16_64 (vn.extractLsb' 64 64) else 0#64) ++ rev16_64 (vn.truncate 64) := by
  unfold evalSimdTwoRegMiscVal
  simp only [Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    beq_self_eq_true,
    show (0b00001#5 == 0b00000#5) = false by decide,
    show (0b00001#5 == 0b01000#5) = false by decide,
    show (0b00001#5 == 0b01001#5) = false by decide,
    show (0b00001#5 == 0b01010#5) = false by decide,
    show (0b00001#5 == 0b00101#5) = false by decide]

/-- Byte-lane index law for `REV16` (`size = 00`, `8B` / `16B`). -/
theorem lane8_evalSimdTwoRegMiscVal_rev16 (q : Bool) (vn vd : BitVec 128)
    {i : Nat} (hi : i < 16) :
    AtomSep.Pure.lane8 (evalSimdTwoRegMiscVal q false 0b00#2 0b00001#5 vn vd) i =
      if i < (if q then 16 else 8) then
        AtomSep.Pure.lane8 vn ((i / 2) * 2 + (1 - i % 2))
      else 0#8 := by
  rw [evalSimdTwoRegMiscVal_rev16_eq q vn vd]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [AtomSep.Pure.getLsbD_lane8 _ i k hk]
  by_cases hi8 : i < 8
  · have hltq : i < (if q then 16 else 8) := by cases q; exact hi8; exact hi
    have h64 : i * 8 + k < 64 := mul_add_lt_mul hi8 hk
    have hrev64 : ((i / 2) * 2 + (1 - i % 2)) * 8 + k < 64 :=
      mul_add_lt_mul (rev_block_lt (b := 2) (m := 4) (by decide) hi8) hk
    rw [getLsbD_append_block_zero _ _ h64, ite_eq_left hltq,
      rev16_64_byte_bit (vn.truncate 64) hi8 hk, BitVec.truncate, BitVec.getLsbD_setWidth,
      AtomSep.Pure.getLsbD_lane8 _ _ k hk, decide_eq_true hrev64, Bool.true_and]
  · have hge8 : 8 ≤ i := Nat.not_lt.mp hi8
    have hisub8 : i - 8 < 8 := sub_lt_of_lt_double hi8 hi
    have hidx : i * 8 + k = (0 + 1) * 64 + ((i - 8) * 8 + k) := by
      rw [Nat.zero_add, Nat.one_mul, ← Nat.add_assoc,
        show (64 : Nat) = 8 * 8 from rfl, ← Nat.add_mul, Nat.add_sub_cancel' hge8]
    rw [hidx, getLsbD_append_block_succ, Nat.zero_mul, Nat.zero_add]
    cases q
    · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, ite_eq_right hi8,
        BitVec.getLsbD_zero, BitVec.getLsbD_zero]
    · rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left hi,
        rev16_64_byte_bit (vn.extractLsb' 64 64) hisub8 hk,
        BitVec.getLsbD_extractLsb', AtomSep.Pure.getLsbD_lane8 _ _ k hk]
      have hrev64 : (((i - 8) / 2) * 2 + (1 - (i - 8) % 2)) * 8 + k < 64 :=
        mul_add_lt_mul (rev_block_lt (b := 2) (m := 4) (by decide) hisub8) hk
      rw [decide_eq_true hrev64, Bool.true_and]
      congr 1
      have hdiv8 : i / 2 = 4 + (i - 8) / 2 := by
        have hi_eq : i = 2 * 4 + (i - 8) := (Nat.add_sub_cancel' hge8).symm
        conv => lhs; rw [hi_eq, Nat.mul_add_div (by decide : 0 < 2)]
      have hmod8 : i % 2 = (i - 8) % 2 := by
        have hi_eq : i = 2 * 4 + (i - 8) := (Nat.add_sub_cancel' hge8).symm
        conv => lhs; rw [hi_eq, Nat.mul_add_mod]
      rw [hdiv8, hmod8, Nat.add_mul 4, Nat.add_mul, Nat.add_mul, Nat.add_mul (4 * 2),
        Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]

/-- 128-bit `REV16` is an involution. -/
@[simp] theorem evalSimdTwoRegMiscVal_rev16_16b_involutive (vn vd1 vd2 : BitVec 128) :
    evalSimdTwoRegMiscVal true false 0b00#2 0b00001#5
      (evalSimdTwoRegMiscVal true false 0b00#2 0b00001#5 vn vd1) vd2 = vn := by
  apply AtomSep.Pure.eq_of_lane8_eq; intro i hi
  rw [lane8_evalSimdTwoRegMiscVal_rev16 true _ vd2 hi, ite_eq_left rfl, ite_eq_left hi]
  have hidx16 : (i / 2) * 2 + (1 - i % 2) < 16 := rev_block_lt (b := 2) (m := 8) (by decide) hi
  rw [lane8_evalSimdTwoRegMiscVal_rev16 true vn vd1 hidx16, ite_eq_left rfl, ite_eq_left hidx16,
    rev_block_inv (b := 2) (by decide)]

private theorem ofInt_neg_toInt {w : Nat} (x : BitVec w) :
    BitVec.ofInt w (-x.toInt) = -x := by
  rw [BitVec.ofInt_neg, BitVec.ofInt_toInt]

private theorem ofInt_natAbs_toInt {w : Nat} (x : BitVec w) :
    BitVec.ofInt w (Int.ofNat x.toInt.natAbs) = if x.msb then -x else x := by
  have hmsb : x.msb = decide (x.toInt < 0) := by
    rw [BitVec.toInt_eq_msb_cond]
    cases hx : x.msb
    · simp
    · have hlt : (x.toNat : Int) < (2 ^ w : Nat) := Int.ofNat_lt.mpr x.isLt
      simp only [↓reduceIte]
      rw [eq_comm, decide_eq_true_eq]
      omega
  by_cases hneg : x.toInt < 0
  · have hnat : Int.ofNat x.toInt.natAbs = -x.toInt := by
      rw [Int.ofNat_eq_natCast]; omega
    rw [hnat, ofInt_neg_toInt, hmsb]
    simp [hneg]
  · have hnat : Int.ofNat x.toInt.natAbs = x.toInt := by
      rw [Int.ofNat_eq_natCast]; omega
    rw [hnat, BitVec.ofInt_toInt, hmsb]
    simp [hneg]

private theorem evalSimdTwoRegMiscVal_neg_abs_eq_map (q u : Bool) (size : BitVec 2)
    (hvalid : !(size == 0b11#2 && !q)) (vn vd : BitVec 128) :
    let esize := 8 <<< size.toNat
    evalSimdTwoRegMiscVal q u size 0b01011#5 vn vd =
      mapSimdLanes q esize vn (fun a =>
        let v := simdLaneSInt esize a
        intToSimdLane esize (if u then -v else Int.ofNat v.natAbs)) := by
  unfold evalSimdTwoRegMiscVal evalSimdTwoRegMiscExt
  dsimp only
  rw [hvalid]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.and_false,
    Bool.and_true,
    show (0b01011#5 == 0b00000#5) = false by decide,
    show (0b01011#5 == 0b00001#5) = false by decide,
    show (0b01011#5 == 0b00010#5) = false by decide,
    show (0b01011#5 == 0b00011#5) = false by decide,
    show (0b01011#5 == 0b00100#5) = false by decide,
    show (0b01011#5 == 0b00101#5) = false by decide,
    show (0b01011#5 == 0b00110#5) = false by decide,
    show (0b01011#5 == 0b00111#5) = false by decide,
    show (0b01011#5 == 0b01000#5) = false by decide,
    show (0b01011#5 == 0b01001#5) = false by decide,
    show (0b01011#5 == 0b01010#5) = false by decide,
    show (0b01011#5 == 0b01011#5) = true by decide,
    show (0b01011#5 == 0b10010#5) = false by decide,
    show (0b01011#5 == 0b10011#5) = false by decide,
    Bool.false_or]

/-- Lane laws for `NEG` (`u = true, opc = 01011`, `8`/`16`/`32`/`64`-bit). -/
theorem lane8_evalSimdTwoRegMiscVal_neg (q : Bool) (vn vd : BitVec 128) {i : Nat} (hi : i < 16) :
    AtomSep.Pure.lane8 (evalSimdTwoRegMiscVal q true 0b00#2 0b01011#5 vn vd) i =
      if i < (if q then 16 else 8) then -AtomSep.Pure.lane8 vn i else 0#8 := by
  rw [evalSimdTwoRegMiscVal_neg_abs_eq_map q true 0b00#2 (by cases q <;> decide)]
  change AtomSep.Pure.lane8 (mapSimdLanes q 8 vn (fun a => intToSimdLane 8 (-simdLaneSInt 8 a))) i = _
  rw [lane8_mapSimdLanes q _ _ hi]
  by_cases hlt : i < (if q then 16 else 8)
  · simp only [hlt, ↓reduceIte, BitVec.truncate]
    rw [setWidth_intToSimdLane_eq (Or.inl rfl), ← getSimdLane_8_eq_lane8]
    change BitVec.ofInt 8 (-(simdLaneSInt 8 ((vn >>> (i * 8)) &&& 0xff#128))) = _
    rw [AtomSep.simdLaneSInt8_eq_sLane8]
    exact ofInt_neg_toInt (AtomSep.Pure.lane8 vn i)
  · simp [hlt]

theorem lane16_evalSimdTwoRegMiscVal_neg (q : Bool) (vn vd : BitVec 128) {i : Nat} (hi : i < 8) :
    AtomSep.Pure.lane16 (evalSimdTwoRegMiscVal q true 0b01#2 0b01011#5 vn vd) i =
      if i < (if q then 8 else 4) then -AtomSep.Pure.lane16 vn i else 0#16 := by
  rw [evalSimdTwoRegMiscVal_neg_abs_eq_map q true 0b01#2 (by cases q <;> decide)]
  change AtomSep.Pure.lane16 (mapSimdLanes q 16 vn (fun a => intToSimdLane 16 (-simdLaneSInt 16 a))) i = _
  rw [lane16_mapSimdLanes q _ _ hi]
  by_cases hlt : i < (if q then 8 else 4)
  · simp only [hlt, ↓reduceIte, BitVec.truncate]
    rw [setWidth_intToSimdLane_eq (Or.inr (Or.inl rfl)), ← getSimdLane_16_eq_lane16]
    change BitVec.ofInt 16 (-(simdLaneSInt 16 ((vn >>> (i * 16)) &&& 0xffff#128))) = _
    rw [AtomSep.simdLaneSInt16_eq_sLane16]
    exact ofInt_neg_toInt (AtomSep.Pure.lane16 vn i)
  · simp [hlt]

theorem lane32_evalSimdTwoRegMiscVal_neg (q : Bool) (vn vd : BitVec 128) {i : Nat} (hi : i < 4) :
    AtomSep.Pure.lane32 (evalSimdTwoRegMiscVal q true 0b10#2 0b01011#5 vn vd) i =
      if i < (if q then 4 else 2) then -AtomSep.Pure.lane32 vn i else 0#32 := by
  rw [evalSimdTwoRegMiscVal_neg_abs_eq_map q true 0b10#2 (by cases q <;> decide)]
  change AtomSep.Pure.lane32 (mapSimdLanes q 32 vn (fun a => intToSimdLane 32 (-simdLaneSInt 32 a))) i = _
  rw [lane32_mapSimdLanes q _ _ hi]
  by_cases hlt : i < (if q then 4 else 2)
  · simp only [hlt, ↓reduceIte, BitVec.truncate]
    rw [setWidth_intToSimdLane_eq (Or.inr (Or.inr (Or.inl rfl))), ← getSimdLane_32_eq_lane32]
    change BitVec.ofInt 32 (-(simdLaneSInt 32 ((vn >>> (i * 32)) &&& 0xffffffff#128))) = _
    rw [AtomSep.simdLaneSInt32_eq_sLane32]
    exact ofInt_neg_toInt (AtomSep.Pure.lane32 vn i)
  · simp [hlt]

theorem lane64_evalSimdTwoRegMiscVal_neg (vn vd : BitVec 128) {i : Nat} (hi : i < 2) :
    AtomSep.Pure.lane64 (evalSimdTwoRegMiscVal true true 0b11#2 0b01011#5 vn vd) i =
      -AtomSep.Pure.lane64 vn i := by
  rw [evalSimdTwoRegMiscVal_neg_abs_eq_map true true 0b11#2 (by decide)]
  change AtomSep.Pure.lane64 (mapSimdLanes true 64 vn (fun a => intToSimdLane 64 (-simdLaneSInt 64 a))) i = _
  rw [lane64_mapSimdLanes_true _ _ hi]
  simp only [BitVec.truncate]
  rw [setWidth_intToSimdLane_eq (Or.inr (Or.inr (Or.inr rfl))), ← getSimdLane_64_eq_lane64]
  change BitVec.ofInt 64 (-(simdLaneSInt 64 ((vn >>> (i * 64)) &&& 0xffffffffffffffff#128))) = _
  rw [AtomSep.simdLaneSInt64_eq_sLane64]
  exact ofInt_neg_toInt (AtomSep.Pure.lane64 vn i)

/-- Lane laws for `ABS` (`u = false, opc = 01011`, `8`/`16`/`32`/`64`-bit). -/
theorem lane8_evalSimdTwoRegMiscVal_abs (q : Bool) (vn vd : BitVec 128) {i : Nat} (hi : i < 16) :
    AtomSep.Pure.lane8 (evalSimdTwoRegMiscVal q false 0b00#2 0b01011#5 vn vd) i =
      if i < (if q then 16 else 8) then
        if (AtomSep.Pure.lane8 vn i).msb then -AtomSep.Pure.lane8 vn i else AtomSep.Pure.lane8 vn i
      else 0#8 := by
  rw [evalSimdTwoRegMiscVal_neg_abs_eq_map q false 0b00#2 (by cases q <;> decide)]
  change AtomSep.Pure.lane8 (mapSimdLanes q 8 vn (fun a => intToSimdLane 8 (Int.ofNat (simdLaneSInt 8 a).natAbs))) i = _
  rw [lane8_mapSimdLanes q _ _ hi]
  by_cases hlt : i < (if q then 16 else 8)
  · simp only [hlt, ↓reduceIte, BitVec.truncate]
    rw [setWidth_intToSimdLane_eq (Or.inl rfl), ← getSimdLane_8_eq_lane8]
    change BitVec.ofInt 8 (Int.ofNat (simdLaneSInt 8 ((vn >>> (i * 8)) &&& 0xff#128)).natAbs) = _
    rw [AtomSep.simdLaneSInt8_eq_sLane8]
    exact ofInt_natAbs_toInt (AtomSep.Pure.lane8 vn i)
  · simp [hlt]

theorem lane16_evalSimdTwoRegMiscVal_abs (q : Bool) (vn vd : BitVec 128) {i : Nat} (hi : i < 8) :
    AtomSep.Pure.lane16 (evalSimdTwoRegMiscVal q false 0b01#2 0b01011#5 vn vd) i =
      if i < (if q then 8 else 4) then
        if (AtomSep.Pure.lane16 vn i).msb then -AtomSep.Pure.lane16 vn i else AtomSep.Pure.lane16 vn i
      else 0#16 := by
  rw [evalSimdTwoRegMiscVal_neg_abs_eq_map q false 0b01#2 (by cases q <;> decide)]
  change AtomSep.Pure.lane16 (mapSimdLanes q 16 vn (fun a => intToSimdLane 16 (Int.ofNat (simdLaneSInt 16 a).natAbs))) i = _
  rw [lane16_mapSimdLanes q _ _ hi]
  by_cases hlt : i < (if q then 8 else 4)
  · simp only [hlt, ↓reduceIte, BitVec.truncate]
    rw [setWidth_intToSimdLane_eq (Or.inr (Or.inl rfl)), ← getSimdLane_16_eq_lane16]
    change BitVec.ofInt 16 (Int.ofNat (simdLaneSInt 16 ((vn >>> (i * 16)) &&& 0xffff#128)).natAbs) = _
    rw [AtomSep.simdLaneSInt16_eq_sLane16]
    exact ofInt_natAbs_toInt (AtomSep.Pure.lane16 vn i)
  · simp [hlt]

theorem lane32_evalSimdTwoRegMiscVal_abs (q : Bool) (vn vd : BitVec 128) {i : Nat} (hi : i < 4) :
    AtomSep.Pure.lane32 (evalSimdTwoRegMiscVal q false 0b10#2 0b01011#5 vn vd) i =
      if i < (if q then 4 else 2) then
        if (AtomSep.Pure.lane32 vn i).msb then -AtomSep.Pure.lane32 vn i else AtomSep.Pure.lane32 vn i
      else 0#32 := by
  rw [evalSimdTwoRegMiscVal_neg_abs_eq_map q false 0b10#2 (by cases q <;> decide)]
  change AtomSep.Pure.lane32 (mapSimdLanes q 32 vn (fun a => intToSimdLane 32 (Int.ofNat (simdLaneSInt 32 a).natAbs))) i = _
  rw [lane32_mapSimdLanes q _ _ hi]
  by_cases hlt : i < (if q then 4 else 2)
  · simp only [hlt, ↓reduceIte, BitVec.truncate]
    rw [setWidth_intToSimdLane_eq (Or.inr (Or.inr (Or.inl rfl))), ← getSimdLane_32_eq_lane32]
    change BitVec.ofInt 32 (Int.ofNat (simdLaneSInt 32 ((vn >>> (i * 32)) &&& 0xffffffff#128)).natAbs) = _
    rw [AtomSep.simdLaneSInt32_eq_sLane32]
    exact ofInt_natAbs_toInt (AtomSep.Pure.lane32 vn i)
  · simp [hlt]

theorem lane64_evalSimdTwoRegMiscVal_abs (vn vd : BitVec 128) {i : Nat} (hi : i < 2) :
    AtomSep.Pure.lane64 (evalSimdTwoRegMiscVal true false 0b11#2 0b01011#5 vn vd) i =
      if (AtomSep.Pure.lane64 vn i).msb then -AtomSep.Pure.lane64 vn i else AtomSep.Pure.lane64 vn i := by
  rw [evalSimdTwoRegMiscVal_neg_abs_eq_map true false 0b11#2 (by decide)]
  change AtomSep.Pure.lane64 (mapSimdLanes true 64 vn (fun a => intToSimdLane 64 (Int.ofNat (simdLaneSInt 64 a).natAbs))) i = _
  rw [lane64_mapSimdLanes_true _ _ hi]
  simp only [BitVec.truncate]
  rw [setWidth_intToSimdLane_eq (Or.inr (Or.inr (Or.inr rfl))), ← getSimdLane_64_eq_lane64]
  change BitVec.ofInt 64 (Int.ofNat (simdLaneSInt 64 ((vn >>> (i * 64)) &&& 0xffffffffffffffff#128)).natAbs) = _
  rw [AtomSep.simdLaneSInt64_eq_sLane64]
  exact ofInt_natAbs_toInt (AtomSep.Pure.lane64 vn i)

/-- 128-bit `NEG` is an involution (`16B` / `8H` / `4S` / `2D`). -/
theorem evalSimdTwoRegMiscVal_neg_16b_involutive (vn vd1 vd2 : BitVec 128) :
    evalSimdTwoRegMiscVal true true 0b00#2 0b01011#5
      (evalSimdTwoRegMiscVal true true 0b00#2 0b01011#5 vn vd1) vd2 = vn := by
  apply AtomSep.Pure.eq_of_lane8_eq; intro i hi
  simp [lane8_evalSimdTwoRegMiscVal_neg true _ _ hi, hi]

theorem evalSimdTwoRegMiscVal_neg_8h_involutive (vn vd1 vd2 : BitVec 128) :
    evalSimdTwoRegMiscVal true true 0b01#2 0b01011#5
      (evalSimdTwoRegMiscVal true true 0b01#2 0b01011#5 vn vd1) vd2 = vn := by
  apply AtomSep.Pure.eq_of_lane16_eq; intro i hi
  simp [lane16_evalSimdTwoRegMiscVal_neg true _ _ hi, hi]

theorem evalSimdTwoRegMiscVal_neg_4s_involutive (vn vd1 vd2 : BitVec 128) :
    evalSimdTwoRegMiscVal true true 0b10#2 0b01011#5
      (evalSimdTwoRegMiscVal true true 0b10#2 0b01011#5 vn vd1) vd2 = vn := by
  apply AtomSep.Pure.eq_of_lane32_eq; intro i hi
  simp [lane32_evalSimdTwoRegMiscVal_neg true _ _ hi, hi]

theorem evalSimdTwoRegMiscVal_neg_2d_involutive (vn vd1 vd2 : BitVec 128) :
    evalSimdTwoRegMiscVal true true 0b11#2 0b01011#5
      (evalSimdTwoRegMiscVal true true 0b11#2 0b01011#5 vn vd1) vd2 = vn := by
  apply AtomSep.Pure.eq_of_lane64_eq; intro i hi
  simp [lane64_evalSimdTwoRegMiscVal_neg _ _ hi]

private theorem setWidth_ofNat_eq {w d : Nat} (h : w ≤ d) (n : Nat) :
    (BitVec.ofNat d n).setWidth w = BitVec.ofNat w n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd n (Nat.pow_dvd_pow 2 h)

/-- Byte-lane population count law for `CNT` (`u = false, size = 00, opc = 00101`). -/
theorem lane8_evalSimdTwoRegMiscVal_cnt (q : Bool) (vn vd : BitVec 128) {i : Nat} (hi : i < 16) :
    AtomSep.Pure.lane8 (evalSimdTwoRegMiscVal q false 0b00#2 0b00101#5 vn vd) i =
      if i < (if q then 16 else 8) then
        BitVec.ofNat 8 ((List.range 8).countP (fun b => (AtomSep.Pure.lane8 vn i).getLsbD b))
      else 0#8 := by
  change AtomSep.Pure.lane8 (mapSimdLanes q 8 vn (fun a =>
    BitVec.ofNat 128 ((List.range 8).countP (fun b => a.getLsbD b)))) i = _
  rw [lane8_mapSimdLanes q _ _ hi]
  by_cases hlt : i < (if q then 16 else 8)
  · simp only [hlt, ↓reduceIte, BitVec.truncate]
    rw [setWidth_ofNat_eq (by omega : 8 ≤ 128)]
    congr 1
  · simp [hlt]

private theorem evalSimdTwoRegMiscVal_xtn_eq_narrow (q : Bool) (size : BitVec 2)
    (hsz : size ≠ 0b11#2) (vn vd : BitVec 128) :
    evalSimdTwoRegMiscVal q false size 0b10010#5 vn vd =
      narrowSimdLanes q (8 <<< size.toNat) vd vn (fun x => x) := by
  have hne : (size != 0b11#2) = true := by
    simp [bne, beq_eq_false_iff_ne.mpr hsz]
  unfold evalSimdTwoRegMiscVal evalSimdTwoRegMiscExt
  dsimp only
  simp only [hne, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Bool.false_and,
    Bool.and_false, Bool.and_true,
    show (0b10010#5 == 0b00000#5) = false by decide,
    show (0b10010#5 == 0b00001#5) = false by decide,
    show (0b10010#5 == 0b00101#5) = false by decide,
    show (0b10010#5 == 0b01000#5) = false by decide,
    show (0b10010#5 == 0b01001#5) = false by decide,
    show (0b10010#5 == 0b01010#5) = false by decide,
    show (0b10010#5 == 0b10010#5) = true by decide]

/-- `XTN` / `XTN2` bridges (`u = false, opc = 10010`) to `AtomSep.Pure.simdXtn*` / `simdXtn2_*`. -/
@[simp] theorem evalSimdTwoRegMiscVal_xtn_8b (vn vd : BitVec 128) :
    evalSimdTwoRegMiscVal false false 0b00#2 0b10010#5 vn vd = AtomSep.Pure.simdXtn8 vn := by
  rw [evalSimdTwoRegMiscVal_xtn_eq_narrow false 0b00#2 (by decide)]
  exact AtomSep.narrowSimdLanes_xtn_8b vd vn

@[simp] theorem evalSimdTwoRegMiscVal_xtn2_16b (vn vd : BitVec 128) :
    evalSimdTwoRegMiscVal true false 0b00#2 0b10010#5 vn vd = AtomSep.Pure.simdXtn2_8 vd vn := by
  rw [evalSimdTwoRegMiscVal_xtn_eq_narrow true 0b00#2 (by decide)]
  exact AtomSep.narrowSimdLanes_xtn2_16b vd vn

@[simp] theorem evalSimdTwoRegMiscVal_xtn_4h (vn vd : BitVec 128) :
    evalSimdTwoRegMiscVal false false 0b01#2 0b10010#5 vn vd = AtomSep.Pure.simdXtn16 vn := by
  rw [evalSimdTwoRegMiscVal_xtn_eq_narrow false 0b01#2 (by decide)]
  exact AtomSep.narrowSimdLanes_xtn_4h vd vn

@[simp] theorem evalSimdTwoRegMiscVal_xtn2_8h (vn vd : BitVec 128) :
    evalSimdTwoRegMiscVal true false 0b01#2 0b10010#5 vn vd = AtomSep.Pure.simdXtn2_16 vd vn := by
  rw [evalSimdTwoRegMiscVal_xtn_eq_narrow true 0b01#2 (by decide)]
  exact AtomSep.narrowSimdLanes_xtn2_8h vd vn

@[simp] theorem evalSimdTwoRegMiscVal_xtn_2s (vn vd : BitVec 128) :
    evalSimdTwoRegMiscVal false false 0b10#2 0b10010#5 vn vd = AtomSep.Pure.simdXtn32 vn := by
  rw [evalSimdTwoRegMiscVal_xtn_eq_narrow false 0b10#2 (by decide)]
  exact AtomSep.narrowSimdLanes_xtn_2s vd vn

@[simp] theorem evalSimdTwoRegMiscVal_xtn2_4s (vn vd : BitVec 128) :
    evalSimdTwoRegMiscVal true false 0b10#2 0b10010#5 vn vd = AtomSep.Pure.simdXtn2_32 vd vn := by
  rw [evalSimdTwoRegMiscVal_xtn_eq_narrow true 0b10#2 (by decide)]
  exact AtomSep.narrowSimdLanes_xtn2_4s vd vn

/-! ## 8. `Arm64.evalSimdThreeDiff` (`SMULL`/`UMULL`, `SMLAL`/`UMLAL`, `SMLSL`/`UMLSL`, & `*2`) -/

private theorem ofInt_toNat_zeroExtend {w d : Nat} (hwd : w ≤ d) (x : BitVec w) :
    BitVec.ofInt d (Int.ofNat x.toNat) = x.zeroExtend d := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, BitVec.zeroExtend, BitVec.toNat_setWidth]
  have hx : x.toNat < 2 ^ d := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hwd)
  have hmod : (Int.ofNat x.toNat % ((2 ^ d : Nat) : Int)) = Int.ofNat x.toNat := by
    change ((x.toNat : Int) % ((2 ^ d : Nat) : Int)) = (x.toNat : Int)
    rw [← Int.natCast_emod, Nat.mod_eq_of_lt hx]
  rw [hmod, Nat.mod_eq_of_lt hx]
  rfl

private theorem ofInt_toNat_self {w : Nat} (x : BitVec w) :
    BitVec.ofInt w (Int.ofNat x.toNat) = x := by
  have h := ofInt_toNat_zeroExtend (Nat.le_refl w) x
  rw [BitVec.zeroExtend, BitVec.setWidth_eq] at h
  exact h

private theorem ofInt_sub {w : Nat} (a b : Int) :
    BitVec.ofInt w (a - b) = BitVec.ofInt w a - BitVec.ofInt w b := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

private theorem lane8_shift64_eq (q : Bool) (v : BitVec 128) {i : Nat} (_hi : i < 8) :
    AtomSep.Pure.lane8 (if q then v >>> 64 else v) i =
      AtomSep.Pure.lane8 v (i + if q then 8 else 0) := by
  cases q
  · simp
  · simp only [↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [AtomSep.Pure.getLsbD_lane8 _ i k hk, AtomSep.Pure.getLsbD_lane8 _ (i + 8) k hk,
      BitVec.getLsbD_ushiftRight]
    congr 1; omega

private theorem lane16_shift64_eq (q : Bool) (v : BitVec 128) {i : Nat} (_hi : i < 4) :
    AtomSep.Pure.lane16 (if q then v >>> 64 else v) i =
      AtomSep.Pure.lane16 v (i + if q then 4 else 0) := by
  cases q
  · simp
  · simp only [↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [AtomSep.Pure.getLsbD_lane16 _ i k hk, AtomSep.Pure.getLsbD_lane16 _ (i + 4) k hk,
      BitVec.getLsbD_ushiftRight]
    congr 1; omega

private theorem lane32_shift64_eq (q : Bool) (v : BitVec 128) {i : Nat} (_hi : i < 2) :
    AtomSep.Pure.lane32 (if q then v >>> 64 else v) i =
      AtomSep.Pure.lane32 v (i + if q then 2 else 0) := by
  cases q
  · simp
  · simp only [↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [AtomSep.Pure.getLsbD_lane32 _ i k hk, AtomSep.Pure.getLsbD_lane32 _ (i + 2) k hk,
      BitVec.getLsbD_ushiftRight]
    congr 1; omega

private theorem lane16_evalSimdThreeDiff_wide (q u : Bool) (opcode : BitVec 4)
    (hop : opcode = 8#4 ∨ opcode = 10#4 ∨ opcode = 12#4) (vd vn vm : BitVec 128) {i : Nat} (hi : i < 8) :
    let nHalf : BitVec 128 := if q then vn >>> 64 else vn
    let mHalf : BitVec 128 := if q then vm >>> 64 else vm
    let narrowVal (v : BitVec 128) : Int :=
      if u then ((AtomSep.Pure.lane8 v i).toNat : Int) else (AtomSep.Pure.lane8 v i).toInt
    let wideVal : Int :=
      if u then ((AtomSep.Pure.lane16 vd i).toNat : Int) else (AtomSep.Pure.lane16 vd i).toInt
    let n := narrowVal nHalf
    let m := narrowVal mHalf
    AtomSep.Pure.lane16 (evalSimdThreeDiff q u 0b00#2 opcode vd vn vm) i =
      BitVec.ofInt 16 (if opcode == 8#4 then wideVal + n * m
        else if opcode == 10#4 then wideVal - n * m else n * m) := by
  have hb4 : (opcode == 4#4) = false := by rcases hop with rfl | rfl | rfl <;> rfl
  have hb6 : (opcode == 6#4) = false := by rcases hop with rfl | rfl | rfl <;> rfl
  unfold evalSimdThreeDiff
  simp only [hb4, hb6, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    show (0b00#2).toNat = 0 by decide, show (8 <<< 0 : Nat) = 8 by decide,
    show (2 * 8 : Nat) = 16 by decide, show (64 / 8 : Nat) = 8 by decide]
  rw [foldl_intToSimdLane_16, AtomSep.lane16_foldl_range 8 _ hi]
  simp only [hi, ↓reduceIte, setWidth_intToSimdLane_eq (Or.inr (Or.inl rfl))]
  have h8 : ∀ v : BitVec 128, getSimdLane v 8 i = (v >>> (i * 8)) &&& 0xff#128 := fun _ => rfl
  have h16 : ∀ v : BitVec 128, getSimdLane v 16 i = (v >>> (i * 16)) &&& 0xffff#128 := fun _ => rfl
  simp only [h8, h16, AtomSep.simdLaneUInt8_eq_lane8, AtomSep.simdLaneSInt8_eq_sLane8,
    AtomSep.simdLaneUInt16_eq_lane16, AtomSep.simdLaneSInt16_eq_sLane16,
    AtomSep.Pure.sLane8, AtomSep.Pure.sLane16]
  congr 1
  rcases hop with rfl | rfl | rfl <;> rfl

private theorem lane32_evalSimdThreeDiff_wide (q u : Bool) (opcode : BitVec 4)
    (hop : opcode = 8#4 ∨ opcode = 10#4 ∨ opcode = 12#4) (vd vn vm : BitVec 128) {i : Nat} (hi : i < 4) :
    let nHalf : BitVec 128 := if q then vn >>> 64 else vn
    let mHalf : BitVec 128 := if q then vm >>> 64 else vm
    let narrowVal (v : BitVec 128) : Int :=
      if u then ((AtomSep.Pure.lane16 v i).toNat : Int) else (AtomSep.Pure.lane16 v i).toInt
    let wideVal : Int :=
      if u then ((AtomSep.Pure.lane32 vd i).toNat : Int) else (AtomSep.Pure.lane32 vd i).toInt
    let n := narrowVal nHalf
    let m := narrowVal mHalf
    AtomSep.Pure.lane32 (evalSimdThreeDiff q u 0b01#2 opcode vd vn vm) i =
      BitVec.ofInt 32 (if opcode == 8#4 then wideVal + n * m
        else if opcode == 10#4 then wideVal - n * m else n * m) := by
  have hb4 : (opcode == 4#4) = false := by rcases hop with rfl | rfl | rfl <;> rfl
  have hb6 : (opcode == 6#4) = false := by rcases hop with rfl | rfl | rfl <;> rfl
  unfold evalSimdThreeDiff
  simp only [hb4, hb6, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    show (0b01#2).toNat = 1 by decide, show (8 <<< 1 : Nat) = 16 by decide,
    show (2 * 16 : Nat) = 32 by decide, show (64 / 16 : Nat) = 4 by decide]
  rw [foldl_intToSimdLane_32, AtomSep.lane32_foldl_range 4 _ hi]
  simp only [hi, ↓reduceIte, setWidth_intToSimdLane_eq (Or.inr (Or.inr (Or.inl rfl)))]
  have h16 : ∀ v : BitVec 128, getSimdLane v 16 i = (v >>> (i * 16)) &&& 0xffff#128 := fun _ => rfl
  have h32 : ∀ v : BitVec 128, getSimdLane v 32 i = (v >>> (i * 32)) &&& 0xffffffff#128 := fun _ => rfl
  simp only [h16, h32, AtomSep.simdLaneUInt16_eq_lane16, AtomSep.simdLaneSInt16_eq_sLane16,
    AtomSep.simdLaneUInt32_eq_lane32, AtomSep.simdLaneSInt32_eq_sLane32,
    AtomSep.Pure.sLane16, AtomSep.Pure.sLane32]
  congr 1
  rcases hop with rfl | rfl | rfl <;> rfl

private theorem lane64_evalSimdThreeDiff_wide (q u : Bool) (opcode : BitVec 4)
    (hop : opcode = 8#4 ∨ opcode = 10#4 ∨ opcode = 12#4) (vd vn vm : BitVec 128) {i : Nat} (hi : i < 2) :
    let nHalf : BitVec 128 := if q then vn >>> 64 else vn
    let mHalf : BitVec 128 := if q then vm >>> 64 else vm
    let narrowVal (v : BitVec 128) : Int :=
      if u then ((AtomSep.Pure.lane32 v i).toNat : Int) else (AtomSep.Pure.lane32 v i).toInt
    let wideVal : Int :=
      if u then ((AtomSep.Pure.lane64 vd i).toNat : Int) else (AtomSep.Pure.lane64 vd i).toInt
    let n := narrowVal nHalf
    let m := narrowVal mHalf
    AtomSep.Pure.lane64 (evalSimdThreeDiff q u 0b10#2 opcode vd vn vm) i =
      BitVec.ofInt 64 (if opcode == 8#4 then wideVal + n * m
        else if opcode == 10#4 then wideVal - n * m else n * m) := by
  have hb4 : (opcode == 4#4) = false := by rcases hop with rfl | rfl | rfl <;> rfl
  have hb6 : (opcode == 6#4) = false := by rcases hop with rfl | rfl | rfl <;> rfl
  unfold evalSimdThreeDiff
  simp only [hb4, hb6, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    show (0b10#2).toNat = 2 by decide, show (8 <<< 2 : Nat) = 32 by decide,
    show (2 * 32 : Nat) = 64 by decide, show (64 / 32 : Nat) = 2 by decide]
  rw [foldl_intToSimdLane_64, AtomSep.lane64_foldl_range 2 _ hi]
  simp only [hi, ↓reduceIte, setWidth_intToSimdLane_eq (Or.inr (Or.inr (Or.inr rfl)))]
  have h32 : ∀ v : BitVec 128, getSimdLane v 32 i = (v >>> (i * 32)) &&& 0xffffffff#128 := fun _ => rfl
  have h64 : ∀ v : BitVec 128, getSimdLane v 64 i = (v >>> (i * 64)) &&& 0xffffffffffffffff#128 := fun _ => rfl
  simp only [h32, h64, AtomSep.simdLaneUInt32_eq_lane32, AtomSep.simdLaneSInt32_eq_sLane32,
    AtomSep.simdLaneUInt64_eq_lane64, AtomSep.simdLaneSInt64_eq_sLane64,
    AtomSep.Pure.sLane32, AtomSep.Pure.sLane64]
  congr 1
  rcases hop with rfl | rfl | rfl <;> rfl

/-- `SMULL` / `SMULL2` (`u = false, opcode = 12#4`) lane laws (`8->16`, `16->32`, `32->64`). -/
theorem lane16_evalSimdThreeDiff_smull (q : Bool) (vd vn vm : BitVec 128) {i : Nat} (hi : i < 8) :
    AtomSep.Pure.lane16 (evalSimdThreeDiff q false 0b00#2 12#4 vd vn vm) i =
      (AtomSep.Pure.lane8 vn (i + if q then 8 else 0)).signExtend 16 *
        (AtomSep.Pure.lane8 vm (i + if q then 8 else 0)).signExtend 16 := by
  rw [lane16_evalSimdThreeDiff_wide q false 12#4 (Or.inr (Or.inr rfl)) vd vn vm hi]
  simp only [show (12#4 == 8#4) = false from rfl, show (12#4 == 10#4) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_mul, lane8_shift64_eq q _ hi,
    ofInt_toInt_signExtend (by decide : 0 < 8) (by decide : 8 ≤ 16)]

theorem lane32_evalSimdThreeDiff_smull (q : Bool) (vd vn vm : BitVec 128) {i : Nat} (hi : i < 4) :
    AtomSep.Pure.lane32 (evalSimdThreeDiff q false 0b01#2 12#4 vd vn vm) i =
      (AtomSep.Pure.lane16 vn (i + if q then 4 else 0)).signExtend 32 *
        (AtomSep.Pure.lane16 vm (i + if q then 4 else 0)).signExtend 32 := by
  rw [lane32_evalSimdThreeDiff_wide q false 12#4 (Or.inr (Or.inr rfl)) vd vn vm hi]
  simp only [show (12#4 == 8#4) = false from rfl, show (12#4 == 10#4) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_mul, lane16_shift64_eq q _ hi,
    ofInt_toInt_signExtend (by decide : 0 < 16) (by decide : 16 ≤ 32)]

theorem lane64_evalSimdThreeDiff_smull (q : Bool) (vd vn vm : BitVec 128) {i : Nat} (hi : i < 2) :
    AtomSep.Pure.lane64 (evalSimdThreeDiff q false 0b10#2 12#4 vd vn vm) i =
      (AtomSep.Pure.lane32 vn (i + if q then 2 else 0)).signExtend 64 *
        (AtomSep.Pure.lane32 vm (i + if q then 2 else 0)).signExtend 64 := by
  rw [lane64_evalSimdThreeDiff_wide q false 12#4 (Or.inr (Or.inr rfl)) vd vn vm hi]
  simp only [show (12#4 == 8#4) = false from rfl, show (12#4 == 10#4) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_mul, lane32_shift64_eq q _ hi,
    ofInt_toInt_signExtend (by decide : 0 < 32) (by decide : 32 ≤ 64)]

/-- `UMULL` / `UMULL2` (`u = true, opcode = 12#4`) lane laws (`8->16`, `16->32`, `32->64`). -/
theorem lane16_evalSimdThreeDiff_umull (q : Bool) (vd vn vm : BitVec 128) {i : Nat} (hi : i < 8) :
    AtomSep.Pure.lane16 (evalSimdThreeDiff q true 0b00#2 12#4 vd vn vm) i =
      (AtomSep.Pure.lane8 vn (i + if q then 8 else 0)).zeroExtend 16 *
        (AtomSep.Pure.lane8 vm (i + if q then 8 else 0)).zeroExtend 16 := by
  rw [lane16_evalSimdThreeDiff_wide q true 12#4 (Or.inr (Or.inr rfl)) vd vn vm hi]
  simp only [show (12#4 == 8#4) = false from rfl, show (12#4 == 10#4) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_mul, lane8_shift64_eq q _ hi]
  rw [← Int.ofNat_eq_natCast, ← Int.ofNat_eq_natCast,
    ofInt_toNat_zeroExtend (by decide : 8 ≤ 16), ofInt_toNat_zeroExtend (by decide : 8 ≤ 16)]

theorem lane32_evalSimdThreeDiff_umull (q : Bool) (vd vn vm : BitVec 128) {i : Nat} (hi : i < 4) :
    AtomSep.Pure.lane32 (evalSimdThreeDiff q true 0b01#2 12#4 vd vn vm) i =
      (AtomSep.Pure.lane16 vn (i + if q then 4 else 0)).zeroExtend 32 *
        (AtomSep.Pure.lane16 vm (i + if q then 4 else 0)).zeroExtend 32 := by
  rw [lane32_evalSimdThreeDiff_wide q true 12#4 (Or.inr (Or.inr rfl)) vd vn vm hi]
  simp only [show (12#4 == 8#4) = false from rfl, show (12#4 == 10#4) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_mul, lane16_shift64_eq q _ hi]
  rw [← Int.ofNat_eq_natCast, ← Int.ofNat_eq_natCast,
    ofInt_toNat_zeroExtend (by decide : 16 ≤ 32), ofInt_toNat_zeroExtend (by decide : 16 ≤ 32)]

theorem lane64_evalSimdThreeDiff_umull (q : Bool) (vd vn vm : BitVec 128) {i : Nat} (hi : i < 2) :
    AtomSep.Pure.lane64 (evalSimdThreeDiff q true 0b10#2 12#4 vd vn vm) i =
      (AtomSep.Pure.lane32 vn (i + if q then 2 else 0)).zeroExtend 64 *
        (AtomSep.Pure.lane32 vm (i + if q then 2 else 0)).zeroExtend 64 := by
  rw [lane64_evalSimdThreeDiff_wide q true 12#4 (Or.inr (Or.inr rfl)) vd vn vm hi]
  simp only [show (12#4 == 8#4) = false from rfl, show (12#4 == 10#4) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_mul, lane32_shift64_eq q _ hi]
  rw [← Int.ofNat_eq_natCast, ← Int.ofNat_eq_natCast,
    ofInt_toNat_zeroExtend (by decide : 32 ≤ 64), ofInt_toNat_zeroExtend (by decide : 32 ≤ 64)]

/-- `SMLAL` / `SMLAL2` (`u = false, opcode = 8#4`) lane laws (`8->16`, `16->32`, `32->64`). -/
theorem lane16_evalSimdThreeDiff_smlal (q : Bool) (vd vn vm : BitVec 128) {i : Nat} (hi : i < 8) :
    AtomSep.Pure.lane16 (evalSimdThreeDiff q false 0b00#2 8#4 vd vn vm) i =
      AtomSep.Pure.lane16 vd i +
        (AtomSep.Pure.lane8 vn (i + if q then 8 else 0)).signExtend 16 *
          (AtomSep.Pure.lane8 vm (i + if q then 8 else 0)).signExtend 16 := by
  rw [lane16_evalSimdThreeDiff_wide q false 8#4 (Or.inl rfl) vd vn vm hi]
  simp only [show (8#4 == 8#4) = true from rfl, Bool.false_eq_true, ↓reduceIte,
    BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_toInt, lane8_shift64_eq q _ hi,
    ofInt_toInt_signExtend (by decide : 0 < 8) (by decide : 8 ≤ 16)]

theorem lane32_evalSimdThreeDiff_smlal (q : Bool) (vd vn vm : BitVec 128) {i : Nat} (hi : i < 4) :
    AtomSep.Pure.lane32 (evalSimdThreeDiff q false 0b01#2 8#4 vd vn vm) i =
      AtomSep.Pure.lane32 vd i +
        (AtomSep.Pure.lane16 vn (i + if q then 4 else 0)).signExtend 32 *
          (AtomSep.Pure.lane16 vm (i + if q then 4 else 0)).signExtend 32 := by
  rw [lane32_evalSimdThreeDiff_wide q false 8#4 (Or.inl rfl) vd vn vm hi]
  simp only [show (8#4 == 8#4) = true from rfl, Bool.false_eq_true, ↓reduceIte,
    BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_toInt, lane16_shift64_eq q _ hi,
    ofInt_toInt_signExtend (by decide : 0 < 16) (by decide : 16 ≤ 32)]

theorem lane64_evalSimdThreeDiff_smlal (q : Bool) (vd vn vm : BitVec 128) {i : Nat} (hi : i < 2) :
    AtomSep.Pure.lane64 (evalSimdThreeDiff q false 0b10#2 8#4 vd vn vm) i =
      AtomSep.Pure.lane64 vd i +
        (AtomSep.Pure.lane32 vn (i + if q then 2 else 0)).signExtend 64 *
          (AtomSep.Pure.lane32 vm (i + if q then 2 else 0)).signExtend 64 := by
  rw [lane64_evalSimdThreeDiff_wide q false 8#4 (Or.inl rfl) vd vn vm hi]
  simp only [show (8#4 == 8#4) = true from rfl, Bool.false_eq_true, ↓reduceIte,
    BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_toInt, lane32_shift64_eq q _ hi,
    ofInt_toInt_signExtend (by decide : 0 < 32) (by decide : 32 ≤ 64)]

/-- `UMLAL` / `UMLAL2` (`u = true, opcode = 8#4`) lane laws (`8->16`, `16->32`, `32->64`). -/
theorem lane16_evalSimdThreeDiff_umlal (q : Bool) (vd vn vm : BitVec 128) {i : Nat} (hi : i < 8) :
    AtomSep.Pure.lane16 (evalSimdThreeDiff q true 0b00#2 8#4 vd vn vm) i =
      AtomSep.Pure.lane16 vd i +
        (AtomSep.Pure.lane8 vn (i + if q then 8 else 0)).zeroExtend 16 *
          (AtomSep.Pure.lane8 vm (i + if q then 8 else 0)).zeroExtend 16 := by
  rw [lane16_evalSimdThreeDiff_wide q true 8#4 (Or.inl rfl) vd vn vm hi]
  simp only [show (8#4 == 8#4) = true from rfl, ↓reduceIte,
    BitVec.ofInt_add, BitVec.ofInt_mul, lane8_shift64_eq q _ hi]
  rw [← Int.ofNat_eq_natCast, ← Int.ofNat_eq_natCast, ← Int.ofNat_eq_natCast,
    ofInt_toNat_self,
    ofInt_toNat_zeroExtend (by decide : 8 ≤ 16), ofInt_toNat_zeroExtend (by decide : 8 ≤ 16)]

theorem lane32_evalSimdThreeDiff_umlal (q : Bool) (vd vn vm : BitVec 128) {i : Nat} (hi : i < 4) :
    AtomSep.Pure.lane32 (evalSimdThreeDiff q true 0b01#2 8#4 vd vn vm) i =
      AtomSep.Pure.lane32 vd i +
        (AtomSep.Pure.lane16 vn (i + if q then 4 else 0)).zeroExtend 32 *
          (AtomSep.Pure.lane16 vm (i + if q then 4 else 0)).zeroExtend 32 := by
  rw [lane32_evalSimdThreeDiff_wide q true 8#4 (Or.inl rfl) vd vn vm hi]
  simp only [show (8#4 == 8#4) = true from rfl, ↓reduceIte,
    BitVec.ofInt_add, BitVec.ofInt_mul, lane16_shift64_eq q _ hi]
  rw [← Int.ofNat_eq_natCast, ← Int.ofNat_eq_natCast, ← Int.ofNat_eq_natCast,
    ofInt_toNat_self,
    ofInt_toNat_zeroExtend (by decide : 16 ≤ 32), ofInt_toNat_zeroExtend (by decide : 16 ≤ 32)]

theorem lane64_evalSimdThreeDiff_umlal (q : Bool) (vd vn vm : BitVec 128) {i : Nat} (hi : i < 2) :
    AtomSep.Pure.lane64 (evalSimdThreeDiff q true 0b10#2 8#4 vd vn vm) i =
      AtomSep.Pure.lane64 vd i +
        (AtomSep.Pure.lane32 vn (i + if q then 2 else 0)).zeroExtend 64 *
          (AtomSep.Pure.lane32 vm (i + if q then 2 else 0)).zeroExtend 64 := by
  rw [lane64_evalSimdThreeDiff_wide q true 8#4 (Or.inl rfl) vd vn vm hi]
  simp only [show (8#4 == 8#4) = true from rfl, ↓reduceIte,
    BitVec.ofInt_add, BitVec.ofInt_mul, lane32_shift64_eq q _ hi]
  rw [← Int.ofNat_eq_natCast, ← Int.ofNat_eq_natCast, ← Int.ofNat_eq_natCast,
    ofInt_toNat_self,
    ofInt_toNat_zeroExtend (by decide : 32 ≤ 64), ofInt_toNat_zeroExtend (by decide : 32 ≤ 64)]

/-- `SMLSL` / `SMLSL2` (`u = false, opcode = 10#4`) lane laws (`8->16`, `16->32`, `32->64`). -/
theorem lane16_evalSimdThreeDiff_smlsl (q : Bool) (vd vn vm : BitVec 128) {i : Nat} (hi : i < 8) :
    AtomSep.Pure.lane16 (evalSimdThreeDiff q false 0b00#2 10#4 vd vn vm) i =
      AtomSep.Pure.lane16 vd i -
        (AtomSep.Pure.lane8 vn (i + if q then 8 else 0)).signExtend 16 *
          (AtomSep.Pure.lane8 vm (i + if q then 8 else 0)).signExtend 16 := by
  rw [lane16_evalSimdThreeDiff_wide q false 10#4 (Or.inr (Or.inl rfl)) vd vn vm hi]
  simp only [show (10#4 == 8#4) = false from rfl, show (10#4 == 10#4) = true from rfl,
    Bool.false_eq_true, ↓reduceIte, ofInt_sub, BitVec.ofInt_mul,
    BitVec.ofInt_toInt, lane8_shift64_eq q _ hi,
    ofInt_toInt_signExtend (by decide : 0 < 8) (by decide : 8 ≤ 16)]

theorem lane32_evalSimdThreeDiff_smlsl (q : Bool) (vd vn vm : BitVec 128) {i : Nat} (hi : i < 4) :
    AtomSep.Pure.lane32 (evalSimdThreeDiff q false 0b01#2 10#4 vd vn vm) i =
      AtomSep.Pure.lane32 vd i -
        (AtomSep.Pure.lane16 vn (i + if q then 4 else 0)).signExtend 32 *
          (AtomSep.Pure.lane16 vm (i + if q then 4 else 0)).signExtend 32 := by
  rw [lane32_evalSimdThreeDiff_wide q false 10#4 (Or.inr (Or.inl rfl)) vd vn vm hi]
  simp only [show (10#4 == 8#4) = false from rfl, show (10#4 == 10#4) = true from rfl,
    Bool.false_eq_true, ↓reduceIte, ofInt_sub, BitVec.ofInt_mul,
    BitVec.ofInt_toInt, lane16_shift64_eq q _ hi,
    ofInt_toInt_signExtend (by decide : 0 < 16) (by decide : 16 ≤ 32)]

theorem lane64_evalSimdThreeDiff_smlsl (q : Bool) (vd vn vm : BitVec 128) {i : Nat} (hi : i < 2) :
    AtomSep.Pure.lane64 (evalSimdThreeDiff q false 0b10#2 10#4 vd vn vm) i =
      AtomSep.Pure.lane64 vd i -
        (AtomSep.Pure.lane32 vn (i + if q then 2 else 0)).signExtend 64 *
          (AtomSep.Pure.lane32 vm (i + if q then 2 else 0)).signExtend 64 := by
  rw [lane64_evalSimdThreeDiff_wide q false 10#4 (Or.inr (Or.inl rfl)) vd vn vm hi]
  simp only [show (10#4 == 8#4) = false from rfl, show (10#4 == 10#4) = true from rfl,
    Bool.false_eq_true, ↓reduceIte, ofInt_sub, BitVec.ofInt_mul,
    BitVec.ofInt_toInt, lane32_shift64_eq q _ hi,
    ofInt_toInt_signExtend (by decide : 0 < 32) (by decide : 32 ≤ 64)]

/-- `UMLSL` / `UMLSL2` (`u = true, opcode = 10#4`) lane laws (`8->16`, `16->32`, `32->64`). -/
theorem lane16_evalSimdThreeDiff_umlsl (q : Bool) (vd vn vm : BitVec 128) {i : Nat} (hi : i < 8) :
    AtomSep.Pure.lane16 (evalSimdThreeDiff q true 0b00#2 10#4 vd vn vm) i =
      AtomSep.Pure.lane16 vd i -
        (AtomSep.Pure.lane8 vn (i + if q then 8 else 0)).zeroExtend 16 *
          (AtomSep.Pure.lane8 vm (i + if q then 8 else 0)).zeroExtend 16 := by
  rw [lane16_evalSimdThreeDiff_wide q true 10#4 (Or.inr (Or.inl rfl)) vd vn vm hi]
  simp only [show (10#4 == 8#4) = false from rfl, show (10#4 == 10#4) = true from rfl,
    Bool.false_eq_true, ↓reduceIte, ofInt_sub, BitVec.ofInt_mul, lane8_shift64_eq q _ hi]
  rw [← Int.ofNat_eq_natCast, ← Int.ofNat_eq_natCast, ← Int.ofNat_eq_natCast,
    ofInt_toNat_self,
    ofInt_toNat_zeroExtend (by decide : 8 ≤ 16), ofInt_toNat_zeroExtend (by decide : 8 ≤ 16)]

theorem lane32_evalSimdThreeDiff_umlsl (q : Bool) (vd vn vm : BitVec 128) {i : Nat} (hi : i < 4) :
    AtomSep.Pure.lane32 (evalSimdThreeDiff q true 0b01#2 10#4 vd vn vm) i =
      AtomSep.Pure.lane32 vd i -
        (AtomSep.Pure.lane16 vn (i + if q then 4 else 0)).zeroExtend 32 *
          (AtomSep.Pure.lane16 vm (i + if q then 4 else 0)).zeroExtend 32 := by
  rw [lane32_evalSimdThreeDiff_wide q true 10#4 (Or.inr (Or.inl rfl)) vd vn vm hi]
  simp only [show (10#4 == 8#4) = false from rfl, show (10#4 == 10#4) = true from rfl,
    Bool.false_eq_true, ↓reduceIte, ofInt_sub, BitVec.ofInt_mul, lane16_shift64_eq q _ hi]
  rw [← Int.ofNat_eq_natCast, ← Int.ofNat_eq_natCast, ← Int.ofNat_eq_natCast,
    ofInt_toNat_self,
    ofInt_toNat_zeroExtend (by decide : 16 ≤ 32), ofInt_toNat_zeroExtend (by decide : 16 ≤ 32)]

theorem lane64_evalSimdThreeDiff_umlsl (q : Bool) (vd vn vm : BitVec 128) {i : Nat} (hi : i < 2) :
    AtomSep.Pure.lane64 (evalSimdThreeDiff q true 0b10#2 10#4 vd vn vm) i =
      AtomSep.Pure.lane64 vd i -
        (AtomSep.Pure.lane32 vn (i + if q then 2 else 0)).zeroExtend 64 *
          (AtomSep.Pure.lane32 vm (i + if q then 2 else 0)).zeroExtend 64 := by
  rw [lane64_evalSimdThreeDiff_wide q true 10#4 (Or.inr (Or.inl rfl)) vd vn vm hi]
  simp only [show (10#4 == 8#4) = false from rfl, show (10#4 == 10#4) = true from rfl,
    Bool.false_eq_true, ↓reduceIte, ofInt_sub, BitVec.ofInt_mul, lane32_shift64_eq q _ hi]
  rw [← Int.ofNat_eq_natCast, ← Int.ofNat_eq_natCast, ← Int.ofNat_eq_natCast,
    ofInt_toNat_self,
    ofInt_toNat_zeroExtend (by decide : 32 ≤ 64), ofInt_toNat_zeroExtend (by decide : 32 ≤ 64)]

end VDec.IR
