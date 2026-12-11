/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Pure

/-!
# Pure Bit Rotations & Bit-Reversal Algebra (`ProofLib.Pure.BitOps.Rotate`)

- **Layer / Role**: Untrusted pure proof library (`ProofLib.Pure`, enforced by
  `pure-import-boundary`).
- **Purpose**: Generic `BitVec.rotateLeft`/`BitVec.rotateRight` group laws, AArch64 shift-OR /
  shift-ADD / `EXTR` rotation idioms, `BitVec.reverse` algebra, and SWAR bit-reversal equivalences.
-/

public section

namespace AtomSep.Pure

/-! ## Rotations (`BitVec.rotateLeft` / `BitVec.rotateRight` Algebra) -/

private theorem getLsbD_rotateLeft_mod {w : Nat} (x : BitVec w) (k : Nat) {i : Nat} (hi : i < w) :
    (x.rotateLeft k).getLsbD i = x.getLsbD ((i + (w - k % w)) % w) := by
  have hw : 0 < w := by omega
  have hkm : k % w < w := Nat.mod_lt k hw
  rw [BitVec.getLsbD_rotateLeft]
  by_cases hk0 : k % w = 0
  · simp [hk0, hi, Nat.mod_eq_of_lt hi]
  · by_cases h : i < k % w
    · have hlt : i + (w - k % w) < w := by omega
      simp [h, Nat.mod_eq_of_lt hlt, show w - k % w + i = i + (w - k % w) by omega]
    · have hmod : (i + (w - k % w)) % w = i - k % w := by
        rw [show i + (w - k % w) = w + (i - k % w) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)]
      simp [h, hi, hmod]

private theorem getLsbD_rotateRight_mod {w : Nat} (x : BitVec w) (k : Nat) {i : Nat} (hi : i < w) :
    (x.rotateRight k).getLsbD i = x.getLsbD ((i + k % w) % w) := by
  have hw : 0 < w := by omega
  have hkm : k % w < w := Nat.mod_lt k hw
  rw [BitVec.getLsbD_rotateRight]
  by_cases h : i < w - k % w
  · have hlt : i + k % w < w := by omega
    simp [h, Nat.mod_eq_of_lt hlt, show k % w + i = i + k % w by omega]
  · have hmod : (i + k % w) % w = i - (w - k % w) := by
      rw [show i + k % w = w + (i - (w - k % w)) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]
    simp [h, hi, hmod]

theorem rotateLeft_mod {w : Nat} (x : BitVec w) (k : Nat) :
    x.rotateLeft (k % w) = x.rotateLeft k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_rotateLeft_mod _ _ hi, getLsbD_rotateLeft_mod _ _ hi, Nat.mod_mod]

theorem rotateRight_mod {w : Nat} (x : BitVec w) (k : Nat) :
    x.rotateRight (k % w) = x.rotateRight k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_rotateRight_mod _ _ hi, getLsbD_rotateRight_mod _ _ hi, Nat.mod_mod]

theorem rotateRight_eq_rotateLeft {w : Nat} (x : BitVec w) {k : Nat} (hk : k ≤ w) :
    x.rotateRight k = x.rotateLeft (w - k) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_rotateRight_mod _ _ hi, getLsbD_rotateLeft_mod _ _ hi]
  congr 1
  by_cases hk0 : k = 0
  · subst hk0; simp
  · by_cases hkw : k = w
    · subst hkw; simp
    · rw [Nat.mod_eq_of_lt (show k < w by omega), Nat.mod_eq_of_lt (show w - k < w by omega),
          Nat.sub_sub_self hk]

theorem rotateLeft_eq_rotateRight {w : Nat} (x : BitVec w) {k : Nat} (hk : k ≤ w) :
    x.rotateLeft k = x.rotateRight (w - k) := by
  rw [rotateRight_eq_rotateLeft x (by omega : w - k ≤ w), Nat.sub_sub_self hk]

@[simp] theorem rotateLeft_rotateRight {w : Nat} (x : BitVec w) (k : Nat) :
    (x.rotateLeft k).rotateRight k = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hw : 0 < w := by omega
  have hkm : k % w < w := Nat.mod_lt k hw
  rw [getLsbD_rotateRight_mod _ _ hi, getLsbD_rotateLeft_mod _ _ (Nat.mod_lt _ hw)]
  congr 1
  rw [Nat.add_mod ((i + k % w) % w), Nat.mod_mod, ← Nat.add_mod,
      show i + k % w + (w - k % w) = w + i by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hi]

@[simp] theorem rotateRight_rotateLeft {w : Nat} (x : BitVec w) (k : Nat) :
    (x.rotateRight k).rotateLeft k = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hw : 0 < w := by omega
  have hkm : k % w < w := Nat.mod_lt k hw
  rw [getLsbD_rotateLeft_mod _ _ hi, getLsbD_rotateRight_mod _ _ (Nat.mod_lt _ hw)]
  congr 1
  rw [Nat.add_mod ((i + (w - k % w)) % w), Nat.mod_mod, ← Nat.add_mod,
      show i + (w - k % w) + k % w = w + i by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hi]

theorem rotateLeft_rotateLeft {w : Nat} (x : BitVec w) (a b : Nat) :
    (x.rotateLeft a).rotateLeft b = x.rotateLeft (a + b) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hw : 0 < w := by omega
  have ha : a % w < w := Nat.mod_lt a hw
  have hb : b % w < w := Nat.mod_lt b hw
  rw [getLsbD_rotateLeft_mod _ _ hi, getLsbD_rotateLeft_mod _ _ (Nat.mod_lt _ hw),
      getLsbD_rotateLeft_mod _ _ hi]
  congr 1
  rw [Nat.add_mod ((i + (w - b % w)) % w), Nat.mod_mod, ← Nat.add_mod]
  by_cases hsum : a % w + b % w < w
  · have hab : (a + b) % w = a % w + b % w := by rw [Nat.add_mod, Nat.mod_eq_of_lt hsum]
    rw [hab, show i + (w - b % w) + (w - a % w) = w + (i + (w - (a % w + b % w))) by omega,
        Nat.add_mod_left]
  · have hab : (a + b) % w = a % w + b % w - w := by
      have h1 : (a % w + b % w) % w = (w + (a % w + b % w - w)) % w := by congr 1; omega
      rw [Nat.add_mod, h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hab, show i + (w - b % w) + (w - a % w) = i + (w - (a % w + b % w - w)) by omega]

theorem rotateRight_rotateRight {w : Nat} (x : BitVec w) (a b : Nat) :
    (x.rotateRight a).rotateRight b = x.rotateRight (a + b) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hw : 0 < w := by omega
  rw [getLsbD_rotateRight_mod _ _ hi, getLsbD_rotateRight_mod _ _ (Nat.mod_lt _ hw),
      getLsbD_rotateRight_mod _ _ hi]
  congr 1
  rw [Nat.add_mod ((i + b % w) % w), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc,
      Nat.add_mod i, ← Nat.add_mod b a w, Nat.add_comm b a, ← Nat.add_mod,
      Nat.add_mod i (a + b), Nat.add_mod i ((a + b) % w), Nat.mod_mod]

theorem rotateLeft_xor {w : Nat} (a b : BitVec w) (k : Nat) :
    (a ^^^ b).rotateLeft k = a.rotateLeft k ^^^ b.rotateLeft k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [getLsbD_rotateLeft_mod _ _ hi]

theorem rotateRight_xor {w : Nat} (a b : BitVec w) (k : Nat) :
    (a ^^^ b).rotateRight k = a.rotateRight k ^^^ b.rotateRight k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [getLsbD_rotateRight_mod _ _ hi]

theorem rotateLeft_and {w : Nat} (a b : BitVec w) (k : Nat) :
    (a &&& b).rotateLeft k = a.rotateLeft k &&& b.rotateLeft k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [getLsbD_rotateLeft_mod _ _ hi]

theorem rotateRight_and {w : Nat} (a b : BitVec w) (k : Nat) :
    (a &&& b).rotateRight k = a.rotateRight k &&& b.rotateRight k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [getLsbD_rotateRight_mod _ _ hi]

theorem rotateLeft_or {w : Nat} (a b : BitVec w) (k : Nat) :
    (a ||| b).rotateLeft k = a.rotateLeft k ||| b.rotateLeft k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [getLsbD_rotateLeft_mod _ _ hi]

theorem rotateRight_or {w : Nat} (a b : BitVec w) (k : Nat) :
    (a ||| b).rotateRight k = a.rotateRight k ||| b.rotateRight k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [getLsbD_rotateRight_mod _ _ hi]

theorem rotateLeft_not {w : Nat} (a : BitVec w) (k : Nat) :
    (~~~a).rotateLeft k = ~~~a.rotateLeft k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 : (i + (w - k % w)) % w < w := Nat.mod_lt _ (by omega)
  rw [BitVec.getLsbD_not, getLsbD_rotateLeft_mod _ _ hi, getLsbD_rotateLeft_mod _ _ hi,
      BitVec.getLsbD_not]
  simp [hi, h1]

theorem rotateRight_not {w : Nat} (a : BitVec w) (k : Nat) :
    (~~~a).rotateRight k = ~~~a.rotateRight k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 : (i + k) % w < w := Nat.mod_lt _ (by omega)
  rw [BitVec.getLsbD_not, getLsbD_rotateRight_mod _ _ hi, getLsbD_rotateRight_mod _ _ hi,
      BitVec.getLsbD_not]
  simp [hi, h1]

/-! ### AArch64 Shift-OR, Shift-ADD, and `EXTR` Rotation Idioms -/

theorem ushr_or_shl_eq_rotateRight {w : Nat} (x : BitVec w) {k : Nat}
    (hk0 : 0 < k) (hkw : k < w) :
    (x >>> k) ||| (x <<< (w - k)) = x.rotateRight k := by
  have _ := hk0
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_rotateRight_mod _ _ hi, Nat.mod_eq_of_lt hkw]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
             hi, decide_true, Bool.true_and]
  by_cases h : i < w - k
  · simp [show ¬ (w - k ≤ i) by omega, Nat.mod_eq_of_lt (show i + k < w by omega),
          show k + i = i + k by omega]
  · have hmod : (i + k) % w = i - (w - k) := by
      rw [show i + k = w + (i - (w - k)) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.getLsbD_of_ge x (k + i) (by omega), hmod]
    simp [show w - k ≤ i by omega]

theorem shl_or_ushr_eq_rotateLeft {w : Nat} (x : BitVec w) {k : Nat}
    (hk0 : 0 < k) (hkw : k < w) :
    (x <<< k) ||| (x >>> (w - k)) = x.rotateLeft k := by
  rw [BitVec.or_comm, rotateLeft_eq_rotateRight x (by omega)]
  have h := ushr_or_shl_eq_rotateRight x (k := w - k) (by omega) (by omega)
  rwa [Nat.sub_sub_self (by omega)] at h

private theorem carry_false_of_and_eq_zero {w : Nat} {a b : BitVec w} (h : a &&& b = 0#w) :
    ∀ i, BitVec.carry i a b false = false := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    rw [BitVec.carry_succ, ih]
    have hbit : (a &&& b).getLsbD i = false := by rw [h]; exact BitVec.getLsbD_zero
    rw [BitVec.getLsbD_and] at hbit
    simp [hbit]

private theorem add_eq_or_of_and_eq_zero {w : Nat} {a b : BitVec w} (h : a &&& b = 0#w) :
    a + b = a ||| b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_add hi, carry_false_of_and_eq_zero h i, BitVec.getLsbD_or]
  have hbit : (a &&& b).getLsbD i = false := by rw [h]; exact BitVec.getLsbD_zero
  rw [BitVec.getLsbD_and] at hbit
  cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all

theorem ushr_add_shl_eq_rotateRight {w : Nat} (x : BitVec w) {k : Nat}
    (hk0 : 0 < k) (hkw : k < w) :
    (x >>> k) + (x <<< (w - k)) = x.rotateRight k := by
  rw [add_eq_or_of_and_eq_zero, ushr_or_shl_eq_rotateRight x hk0 hkw]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
             BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
  by_cases h : i < w - k
  · simp [show ¬ (w - k ≤ i) by omega]
  · rw [BitVec.getLsbD_of_ge x (k + i) (by omega)]; simp

theorem shl_add_ushr_eq_rotateLeft_gen {w : Nat} (x : BitVec w) {k : Nat}
    (hk0 : 0 < k) (hkw : k < w) :
    (x <<< k) + (x >>> (w - k)) = x.rotateLeft k := by
  rw [BitVec.add_comm, rotateLeft_eq_rotateRight x (by omega)]
  have h := ushr_add_shl_eq_rotateRight x (k := w - k) (by omega) (by omega)
  rwa [Nat.sub_sub_self (by omega)] at h

theorem ushr_or_shl_eq_rotateRight32 (x : BitVec 32) {k : Nat} (hk0 : 0 < k) (hk32 : k < 32) :
    (x >>> k) ||| (x <<< (32 - k)) = x.rotateRight k :=
  ushr_or_shl_eq_rotateRight x hk0 hk32

theorem ushr_or_shl_eq_rotateRight64 (x : BitVec 64) {k : Nat} (hk0 : 0 < k) (hk64 : k < 64) :
    (x >>> k) ||| (x <<< (64 - k)) = x.rotateRight k :=
  ushr_or_shl_eq_rotateRight x hk0 hk64

theorem shl_or_ushr_eq_rotateLeft32 (x : BitVec 32) {k : Nat} (hk0 : 0 < k) (hk32 : k < 32) :
    (x <<< k) ||| (x >>> (32 - k)) = x.rotateLeft k :=
  shl_or_ushr_eq_rotateLeft x hk0 hk32

theorem shl_or_ushr_eq_rotateLeft64 (x : BitVec 64) {k : Nat} (hk0 : 0 < k) (hk64 : k < 64) :
    (x <<< k) ||| (x >>> (64 - k)) = x.rotateLeft k :=
  shl_or_ushr_eq_rotateLeft x hk0 hk64

theorem ushr_add_shl_eq_rotateRight32 (x : BitVec 32) {k : Nat} (hk0 : 0 < k) (hk32 : k < 32) :
    (x >>> k) + (x <<< (32 - k)) = x.rotateRight k :=
  ushr_add_shl_eq_rotateRight x hk0 hk32

theorem ushr_add_shl_eq_rotateRight64 (x : BitVec 64) {k : Nat} (hk0 : 0 < k) (hk64 : k < 64) :
    (x >>> k) + (x <<< (64 - k)) = x.rotateRight k :=
  ushr_add_shl_eq_rotateRight x hk0 hk64

theorem shl_add_ushr_eq_rotateLeft32 (x : BitVec 32) {k : Nat} (hk0 : 0 < k) (hk32 : k < 32) :
    (x <<< k) + (x >>> (32 - k)) = x.rotateLeft k :=
  shl_add_ushr_eq_rotateLeft_gen x hk0 hk32

theorem shl_add_ushr_eq_rotateLeft64 (x : BitVec 64) {k : Nat} (hk0 : 0 < k) (hk64 : k < 64) :
    (x <<< k) + (x >>> (64 - k)) = x.rotateLeft k :=
  shl_add_ushr_eq_rotateLeft_gen x hk0 hk64

/-- Self-concatenation extract (`EXTR Xd, Xn, Xn, #k`) equals `rotateRight k` for `k ≤ w`. -/
theorem extr_self_eq_rotateRight {w : Nat} (x : BitVec w) {k : Nat} (hk : k ≤ w) :
    ((x ++ x) >>> k).truncate w = x.rotateRight k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_rotateRight_mod _ _ hi, BitVec.truncate_eq_setWidth]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
             hi, decide_true, Bool.true_and]
  by_cases hkw : k = w
  · rw [hkw]
    simp [show ¬ (w + i < w) by omega, Nat.mod_eq_of_lt hi]
  · rw [Nat.mod_eq_of_lt (show k < w by omega)]
    by_cases h : k + i < w
    · simp only [h, ↓reduceIte]
      rw [Nat.mod_eq_of_lt (show i + k < w by omega), Nat.add_comm k i]
    · have hmod : (i + k) % w = k + i - w := by
        rw [show i + k = w + (k + i - w) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      simp [h, hmod]

/-! ## Bit-Reversal (`BitVec.reverse` and SWAR Equivalences) -/

theorem getLsbD_reverse_lt {w : Nat} (x : BitVec w) {i : Nat} (hi : i < w) :
    x.reverse.getLsbD i = x.getLsbD (w - 1 - i) := by
  simp only [BitVec.getLsbD_reverse, BitVec.getMsbD, hi, decide_true, Bool.true_and]

@[simp] theorem reverse_reverse {w : Nat} (x : BitVec w) : x.reverse.reverse = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_reverse_lt _ hi, getLsbD_reverse_lt _ (by omega)]; congr 1; omega

@[simp] theorem reverse_zero {w : Nat} : (0#w).reverse = 0#w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_reverse_lt _ hi, BitVec.getLsbD_zero, BitVec.getLsbD_zero]

@[simp] theorem reverse_allOnes {w : Nat} : (BitVec.allOnes w).reverse = BitVec.allOnes w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_reverse_lt _ hi, BitVec.getLsbD_allOnes, BitVec.getLsbD_allOnes]
  simp [hi, show w - 1 - i < w by omega]

theorem reverse_xor {w : Nat} (a b : BitVec w) : (a ^^^ b).reverse = a.reverse ^^^ b.reverse := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_xor, getLsbD_reverse_lt _ hi, getLsbD_reverse_lt _ hi,
      getLsbD_reverse_lt _ hi, BitVec.getLsbD_xor]

theorem reverse_and {w : Nat} (a b : BitVec w) : (a &&& b).reverse = a.reverse &&& b.reverse := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, getLsbD_reverse_lt _ hi, getLsbD_reverse_lt _ hi,
      getLsbD_reverse_lt _ hi, BitVec.getLsbD_and]

theorem reverse_or {w : Nat} (a b : BitVec w) : (a ||| b).reverse = a.reverse ||| b.reverse := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_or, getLsbD_reverse_lt _ hi, getLsbD_reverse_lt _ hi,
      getLsbD_reverse_lt _ hi, BitVec.getLsbD_or]

theorem reverse_not {w : Nat} (a : BitVec w) : (~~~a).reverse = ~~~a.reverse := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_not, getLsbD_reverse_lt _ hi, getLsbD_reverse_lt _ hi, BitVec.getLsbD_not]
  simp [hi, show w - 1 - i < w by omega]

theorem reverse_append {m n : Nat} (a : BitVec m) (b : BitVec n) :
    (a ++ b).reverse = (b.reverse ++ a.reverse).cast (Nat.add_comm n m) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_reverse_lt _ hi, BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_append]
  by_cases h : i < m
  · have hge : ¬ (m + n - 1 - i < n) := by omega
    simp only [hge, h, ↓reduceIte]
    rw [getLsbD_reverse_lt _ h]
    congr 1; omega
  · have hlt : m + n - 1 - i < n := by omega
    have hsub : i - m < n := by omega
    simp only [hlt, h, ↓reduceIte]
    rw [getLsbD_reverse_lt _ hsub]
    congr 1; omega

private def swarIdx (s i : Nat) : Nat :=
  if (i / s) % 2 = 0 then i + s else i - s

private theorem add_lt_of_div_even {w s i : Nat} (hs : 0 < s) (hdvd : 2 * s ∣ w)
    (hi : i < w) (hp : (i / s) % 2 = 0) : i + s < w := by
  obtain ⟨q, rfl⟩ := hdvd
  have hq0 : 0 < q := by
    cases q with
    | zero => simp at hi
    | succ _ => omega
  have hw : 2 * s * q = (2 * q) * s := by rw [Nat.mul_right_comm]
  have hdiv : i / s < 2 * q := by
    rw [Nat.div_lt_iff_lt_mul hs, ← hw]; exact hi
  have hmul : (i / s + 1) * s ≤ (2 * q - 1) * s := Nat.mul_le_mul_right s (by omega)
  have hrem : i % s < s := Nat.mod_lt i hs
  have hdecomp : s * (i / s) + i % s = i := Nat.div_add_mod i s
  have hmul' : (i / s) * s + s = (i / s + 1) * s := by rw [Nat.add_mul, Nat.one_mul]
  have htot : (2 * q - 1) * s + s = 2 * s * q := by
    rw [← Nat.add_one_mul, show 2 * q - 1 + 1 = 2 * q by omega, ← hw]
  rw [Nat.mul_comm s (i / s)] at hdecomp
  omega

private theorem swarIdx_lt {w s i : Nat} (hs : s > 0) (hdvd : 2 * s ∣ w) (hi : i < w) :
    swarIdx s i < w := by
  unfold swarIdx
  by_cases hp : (i / s) % 2 = 0
  · simp only [hp, ↓reduceIte]; exact add_lt_of_div_even hs hdvd hi hp
  · simp only [hp, ↓reduceIte]; omega

private theorem getLsbD_swarSwap {w : Nat} (x mask : BitVec w) (s : Nat)
    (hmask : ∀ i < w, mask.getLsbD i = decide ((i / s) % 2 = 0))
    (hs : s > 0) (hdvd : 2 * s ∣ w) {i : Nat} (hi : i < w) :
    (((x &&& mask) <<< s) ||| ((x &&& ~~~mask) >>> s)).getLsbD i = x.getLsbD (swarIdx s i) := by
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
             BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and, swarIdx]
  rw [Nat.add_comm s i]
  by_cases hp : (i / s) % 2 = 0
  · have hge : i + s < w := add_lt_of_div_even hs hdvd hi hp
    have hodd : ((i + s) / s) % 2 = 1 := by
      rw [show i + s = i + 1 * s by omega, Nat.add_mul_div_right _ _ hs]; omega
    have hmR : mask.getLsbD (i + s) = false := by rw [hmask _ hge]; simp [hodd]
    rw [hmR]
    by_cases hlt : i < s
    · simp [hp, hlt, hge]
    · have hoddL : ((i - s) / s) % 2 = 1 := by
        have := congrArg (fun n => (n / s) % 2) (show i = (i - s) + 1 * s by omega)
        rw [Nat.add_mul_div_right _ _ hs] at this; omega
      have hmL : mask.getLsbD (i - s) = false := by rw [hmask _ (by omega)]; simp [hoddL]
      rw [hmL]; simp [hp, hlt, hge]
  · have hlt : ¬ (i < s) := by
      intro h; have h0 : i / s = 0 := Nat.div_eq_of_lt h; simp [h0] at hp
    have hevL : ((i - s) / s) % 2 = 0 := by
      have := congrArg (fun n => (n / s) % 2) (show i = (i - s) + 1 * s by omega)
      rw [Nat.add_mul_div_right _ _ hs] at this; omega
    have hmL : mask.getLsbD (i - s) = true := by rw [hmask _ (by omega)]; simp [hevL]
    rw [hmL]
    by_cases hge : i + s < w
    · have hevR : ((i + s) / s) % 2 = 0 := by
        rw [show i + s = i + 1 * s by omega, Nat.add_mul_div_right _ _ hs]; omega
      have hmR : mask.getLsbD (i + s) = true := by rw [hmask _ hge]; simp [hevR]
      rw [hmR]; simp [hp, hlt]
    · rw [BitVec.getLsbD_of_ge x (i + s) (by omega)]
      simp [hp, hlt]

private theorem getLsbD_halfSwap {w : Nat} (y : BitVec (2 * w)) {j : Nat} (hj : j < 2 * w) :
    ((y <<< w) ||| (y >>> w)).getLsbD j = y.getLsbD (swarIdx w j) := by
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
             hj, decide_true, Bool.true_and, swarIdx]
  rw [Nat.add_comm w j]
  by_cases hw0 : w = 0
  · subst hw0; omega
  · by_cases hlt : j < w
    · have hdiv : j / w = 0 := Nat.div_eq_of_lt hlt
      simp [hlt, hdiv]
    · have hdiv : j / w = 1 := by
        rw [show j = (j - w) + 1 * w by omega, Nat.add_mul_div_right _ _ (by omega),
            Nat.div_eq_of_lt (by omega)]
      rw [BitVec.getLsbD_of_ge y (j + w) (by omega)]
      simp [hlt, hdiv]

private theorem forall_lt_of_all {n : Nat} {p : Nat → Bool}
    (h : (List.range n).all p = true) : ∀ i < n, p i = true := fun i hi =>
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

/-- Standard 3-stage SWAR bit-reversal of an 8-bit byte. -/
@[expose] def swarBitRev8 (x : BitVec 8) : BitVec 8 :=
  let x1 := ((x &&& 0x55#8) <<< 1) ||| ((x &&& 0xaa#8) >>> 1)
  let x2 := ((x1 &&& 0x33#8) <<< 2) ||| ((x1 &&& 0xcc#8) >>> 2)
  (x2 <<< 4) ||| (x2 >>> 4)

/-- Standard 5-stage SWAR bit-reversal of a 32-bit word. -/
@[expose] def swarBitRev32 (x : BitVec 32) : BitVec 32 :=
  let x1 := ((x &&& 0x55555555#32) <<< 1) ||| ((x &&& 0xaaaaaaaa#32) >>> 1)
  let x2 := ((x1 &&& 0x33333333#32) <<< 2) ||| ((x1 &&& 0xcccccccc#32) >>> 2)
  let x3 := ((x2 &&& 0x0f0f0f0f#32) <<< 4) ||| ((x2 &&& 0xf0f0f0f0#32) >>> 4)
  let x4 := ((x3 &&& 0x00ff00ff#32) <<< 8) ||| ((x3 &&& 0xff00ff00#32) >>> 8)
  (x4 <<< 16) ||| (x4 >>> 16)

/-- Standard 6-stage SWAR bit-reversal of a 64-bit doubleword. -/
@[expose] def swarBitRev64 (x : BitVec 64) : BitVec 64 :=
  let x1 := ((x &&& 0x5555555555555555#64) <<< 1) ||| ((x &&& 0xaaaaaaaaaaaaaaaa#64) >>> 1)
  let x2 := ((x1 &&& 0x3333333333333333#64) <<< 2) ||| ((x1 &&& 0xcccccccccccccccc#64) >>> 2)
  let x3 := ((x2 &&& 0x0f0f0f0f0f0f0f0f#64) <<< 4) ||| ((x2 &&& 0xf0f0f0f0f0f0f0f0#64) >>> 4)
  let x4 := ((x3 &&& 0x00ff00ff00ff00ff#64) <<< 8) ||| ((x3 &&& 0xff00ff00ff00ff00#64) >>> 8)
  let x5 := ((x4 &&& 0x0000ffff0000ffff#64) <<< 16) ||| ((x4 &&& 0xffff0000ffff0000#64) >>> 16)
  (x5 <<< 32) ||| (x5 >>> 32)

private theorem swarMask_check {w : Nat} (m : BitVec w) (s : Nat)
    (h : (List.range w).all (fun i => m.getLsbD i == decide ((i / s) % 2 = 0)) = true) :
    ∀ i < w, m.getLsbD i = decide ((i / s) % 2 = 0) := fun i hi =>
  beq_iff_eq.mp (forall_lt_of_all h i hi)

theorem swarBitRev8_eq_reverse (x : BitVec 8) : swarBitRev8 x = x.reverse := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_reverse_lt _ hi]
  dsimp only [swarBitRev8]
  rw [show (0xaa#8) = ~~~(0x55#8) by decide, show (0xcc#8) = ~~~(0x33#8) by decide]
  have hm1 := swarMask_check (0x55#8) 1 (by decide)
  have hm2 := swarMask_check (0x33#8) 2 (by decide)
  have h1 := swarIdx_lt (w := 8) (s := 4) (by omega) ⟨1, rfl⟩ hi
  have h2 := swarIdx_lt (w := 8) (s := 2) (by omega) ⟨2, rfl⟩ h1
  rw [getLsbD_halfSwap (w := 4) _ hi,
      getLsbD_swarSwap _ _ 2 hm2 (by omega) ⟨2, rfl⟩ h1,
      getLsbD_swarSwap _ _ 1 hm1 (by omega) ⟨4, rfl⟩ h2]
  have hidx := beq_iff_eq.mp (forall_lt_of_all
    (p := fun k => swarIdx 1 (swarIdx 2 (swarIdx 4 k)) == 7 - k) (by decide) i hi)
  rw [hidx]

theorem swarBitRev32_eq_reverse (x : BitVec 32) : swarBitRev32 x = x.reverse := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_reverse_lt _ hi]
  dsimp only [swarBitRev32]
  rw [show (0xaaaaaaaa#32) = ~~~(0x55555555#32) by decide,
      show (0xcccccccc#32) = ~~~(0x33333333#32) by decide,
      show (0xf0f0f0f0#32) = ~~~(0x0f0f0f0f#32) by decide,
      show (0xff00ff00#32) = ~~~(0x00ff00ff#32) by decide]
  have hm1 := swarMask_check (0x55555555#32) 1 (by decide)
  have hm2 := swarMask_check (0x33333333#32) 2 (by decide)
  have hm4 := swarMask_check (0x0f0f0f0f#32) 4 (by decide)
  have hm8 := swarMask_check (0x00ff00ff#32) 8 (by decide)
  have h1 := swarIdx_lt (w := 32) (s := 16) (by omega) ⟨1, rfl⟩ hi
  have h2 := swarIdx_lt (w := 32) (s := 8) (by omega) ⟨2, rfl⟩ h1
  have h3 := swarIdx_lt (w := 32) (s := 4) (by omega) ⟨4, rfl⟩ h2
  have h4 := swarIdx_lt (w := 32) (s := 2) (by omega) ⟨8, rfl⟩ h3
  rw [getLsbD_halfSwap (w := 16) _ hi,
      getLsbD_swarSwap _ _ 8 hm8 (by omega) ⟨2, rfl⟩ h1,
      getLsbD_swarSwap _ _ 4 hm4 (by omega) ⟨4, rfl⟩ h2,
      getLsbD_swarSwap _ _ 2 hm2 (by omega) ⟨8, rfl⟩ h3,
      getLsbD_swarSwap _ _ 1 hm1 (by omega) ⟨16, rfl⟩ h4]
  have hidx := beq_iff_eq.mp (forall_lt_of_all
    (p := fun k => swarIdx 1 (swarIdx 2 (swarIdx 4 (swarIdx 8 (swarIdx 16 k)))) == 31 - k)
    (by decide) i hi)
  rw [hidx]

theorem swarBitRev64_eq_reverse (x : BitVec 64) : swarBitRev64 x = x.reverse := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_reverse_lt _ hi]
  dsimp only [swarBitRev64]
  rw [show (0xaaaaaaaaaaaaaaaa#64) = ~~~(0x5555555555555555#64) by decide,
      show (0xcccccccccccccccc#64) = ~~~(0x3333333333333333#64) by decide,
      show (0xf0f0f0f0f0f0f0f0#64) = ~~~(0x0f0f0f0f0f0f0f0f#64) by decide,
      show (0xff00ff00ff00ff00#64) = ~~~(0x00ff00ff00ff00ff#64) by decide,
      show (0xffff0000ffff0000#64) = ~~~(0x0000ffff0000ffff#64) by decide]
  have hm1 := swarMask_check (0x5555555555555555#64) 1 (by decide)
  have hm2 := swarMask_check (0x3333333333333333#64) 2 (by decide)
  have hm4 := swarMask_check (0x0f0f0f0f0f0f0f0f#64) 4 (by decide)
  have hm8 := swarMask_check (0x00ff00ff00ff00ff#64) 8 (by decide)
  have hm16 := swarMask_check (0x0000ffff0000ffff#64) 16 (by decide)
  have h1 := swarIdx_lt (w := 64) (s := 32) (by omega) ⟨1, rfl⟩ hi
  have h2 := swarIdx_lt (w := 64) (s := 16) (by omega) ⟨2, rfl⟩ h1
  have h3 := swarIdx_lt (w := 64) (s := 8) (by omega) ⟨4, rfl⟩ h2
  have h4 := swarIdx_lt (w := 64) (s := 4) (by omega) ⟨8, rfl⟩ h3
  have h5 := swarIdx_lt (w := 64) (s := 2) (by omega) ⟨16, rfl⟩ h4
  rw [getLsbD_halfSwap (w := 32) _ hi,
      getLsbD_swarSwap _ _ 16 hm16 (by omega) ⟨2, rfl⟩ h1,
      getLsbD_swarSwap _ _ 8 hm8 (by omega) ⟨4, rfl⟩ h2,
      getLsbD_swarSwap _ _ 4 hm4 (by omega) ⟨8, rfl⟩ h3,
      getLsbD_swarSwap _ _ 2 hm2 (by omega) ⟨16, rfl⟩ h4,
      getLsbD_swarSwap _ _ 1 hm1 (by omega) ⟨32, rfl⟩ h5]
  have hidx := beq_iff_eq.mp (forall_lt_of_all
    (p := fun k => swarIdx 1 (swarIdx 2 (swarIdx 4 (swarIdx 8 (swarIdx 16 (swarIdx 32 k))))) == 63 - k)
    (by decide) i hi)
  rw [hidx]


end AtomSep.Pure
