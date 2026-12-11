/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure

/-!
# Pure Driftsort Arithmetic & `sqrt_approx` Model (`VerifiedLibraries.RustStd.Proofs.Pure.DriftPure`)

- **Layer / Role**: Untrusted pure proof module (`Proofs/Pure`, importing `ProofLib.Pure` only).
- **Purpose**: Defines the exact 64-bit model `sqrtApprox` of
  `core::slice::sort::stable::drift::sqrt_approx`, together with reusable `BitVec 64` `clz`
  characterization lemmas (`bv64_clz_toNat_le`, `bv64_or_one_ne_zero`, `bv64_or_one_clz_lt`,
  `bv64_clz_anti`, `bv64_clz_toNat_eq`) and the key approximation bounds
  (`sqrtApprox_bounds`, `sqrtApprox_pos`, `sqrtApprox_le_half`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Pure

/-- Exact 11-instruction model of `core::slice::sort::stable::drift::sqrt_approx`. -/
@[expose] def sqrtApprox (n : BitVec 64) : BitVec 64 :=
  let ilog : Nat := 63 - (n ||| 1#64).clz.toNat
  let shift : Nat := (ilog &&& 1) + (ilog >>> 1)
  ((1#64 <<< shift) + (n >>> shift)) >>> 1

theorem bv64_clz_toNat_le (x : BitVec 64) : x.clz.toNat ≤ 64 := by
  have h := BitVec.le_def.mp (@BitVec.clz_le 64 x)
  simpa using h

theorem bv64_or_one_ne_zero (x : BitVec 64) : (x ||| 1#64) ≠ 0#64 := by
  intro h0
  have := congrArg (fun v : BitVec 64 => v.getLsbD 0) h0
  simp at this

theorem bv64_or_one_clz_lt (x : BitVec 64) : (x ||| 1#64).clz.toNat < 64 := by
  have h := BitVec.lt_def.mp (BitVec.clz_lt_iff_ne_zero.mpr (bv64_or_one_ne_zero x))
  simpa using h

theorem nat_or_one_eq (n : Nat) : n ||| 1 = if n % 2 = 0 then n + 1 else n := by
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · simp only [h0, ↓reduceIte]
    apply Nat.eq_of_testBit_eq; intro i
    cases i with
    | zero => simp [Nat.testBit_zero, h0, Nat.add_mod]
    | succ i =>
      rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
      have hdiv : (n + 1) / 2 = n / 2 := by omega
      have h1div : (1 : Nat) / 2 = 0 := rfl
      rw [hdiv, h1div, Nat.zero_testBit, Bool.or_false]
  · simp only [h1, Nat.one_ne_zero, ↓reduceIte]
    apply Nat.eq_of_testBit_eq; intro i
    cases i with
    | zero => simp [Nat.testBit_zero, h1]
    | succ i =>
      rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ]
      have h1div : (1 : Nat) / 2 = 0 := rfl
      rw [h1div, Nat.zero_testBit, Bool.or_false]

theorem bv64_clz_anti {x y : BitVec 64} (hle : x.toNat ≤ y.toNat) :
    y.clz.toNat ≤ x.clz.toNat := by
  by_cases h : y.clz.toNat ≤ x.clz.toNat
  · exact h
  · have hclz : x.clz.toNat < y.clz.toNat := by omega
    have hne : x ≠ 0#64 := by
      intro hx0
      subst hx0
      have hclz0 : (0#64).clz = 64#64 := BitVec.clz_eq_iff_eq_zero.mpr rfl
      have hyl := bv64_clz_toNat_le y
      rw [hclz0] at hclz
      simp at hclz; omega
    have hge : 2 ^ (63 - x.clz.toNat) ≤ x.toNat :=
      BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (by omega) hne
    have hy_lt : y.toNat < 2 ^ (64 - y.clz.toNat) := BitVec.toNat_lt_two_pow_sub_clz
    have hpow : 2 ^ (64 - y.clz.toNat) ≤ 2 ^ (63 - x.clz.toNat) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega

theorem bv64_clz_toNat_eq {x : BitVec 64} (hx : x ≠ 0#64) :
    x.clz.toNat = 63 - Nat.log2 x.toNat := by
  have hclz_lt : x.clz.toNat < 64 := by
    simpa using BitVec.lt_def.mp (BitVec.clz_lt_iff_ne_zero.mpr hx)
  have hpos : 0 < x.toNat := by
    cases h0 : x.toNat with
    | zero => exfalso; apply hx; apply BitVec.eq_of_toNat_eq; simpa using h0
    | succ _ => omega
  have hpow_hi : x.toNat < 2 ^ (64 - x.clz.toNat) := BitVec.toNat_lt_two_pow_sub_clz
  have hpow_lo : 2 ^ (63 - x.clz.toNat) ≤ x.toNat :=
    BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (by omega) hx
  have hge : 63 - x.clz.toNat ≤ Nat.log2 x.toNat := (Nat.le_log2 (by omega)).mpr hpow_lo
  have hlt : Nat.log2 x.toNat < 64 - x.clz.toNat := by
    by_cases hnot : Nat.log2 x.toNat < 64 - x.clz.toNat
    · exact hnot
    · exfalso
      have := (Nat.le_log2 (by omega)).mp (show 64 - x.clz.toNat ≤ Nat.log2 x.toNat by omega)
      omega
  omega

/-- Bounds `1 ≤ (sqrtApprox n).toNat ≤ n.toNat / 2` for `4096 < n.toNat`. -/
theorem sqrtApprox_bounds (n : BitVec 64) (hn : 4096 < n.toNat) :
    1 ≤ (sqrtApprox n).toNat ∧ (sqrtApprox n).toNat ≤ n.toNat / 2 := by
  simp only [sqrtApprox]
  let ilog : Nat := 63 - (n ||| 1#64).clz.toNat
  let shift : Nat := (ilog &&& 1) + (ilog >>> 1)
  change 1 ≤ (((1#64 <<< shift) + (n >>> shift)) >>> 1).toNat ∧
    (((1#64 <<< shift) + (n >>> shift)) >>> 1).toNat ≤ n.toNat / 2
  have hclz_lt : (n ||| 1#64).clz.toNat < 64 := bv64_or_one_clz_lt n
  have hn1_ge : 4097 ≤ (n ||| 1#64).toNat := by
    have h1 : n.toNat ≤ (n ||| 1#64).toNat := by
      simp only [BitVec.toNat_or, BitVec.toNat_ofNat]
      rw [nat_or_one_eq]; split <;> omega
    omega
  have hclz_bounds : 2 ^ ilog ≤ (n ||| 1#64).toNat ∧ (n ||| 1#64).toNat < 2 ^ (ilog + 1) := by
    have hpow : (n ||| 1#64).toNat < 2 ^ (64 - (n ||| 1#64).clz.toNat) :=
      BitVec.toNat_lt_two_pow_sub_clz
    have hge : 2 ^ (63 - (n ||| 1#64).clz.toNat) ≤ (n ||| 1#64).toNat :=
      BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (by omega) (bv64_or_one_ne_zero n)
    refine ⟨hge, ?_⟩
    have : 64 - (n ||| 1#64).clz.toNat = ilog + 1 := by omega
    rwa [this] at hpow
  have hilog_ge : 12 ≤ ilog := by
    by_cases h : 12 ≤ ilog
    · exact h
    · have h1 : ilog + 1 ≤ 12 := by omega
      have h2 : 2 ^ (ilog + 1) ≤ 2 ^ 12 := Nat.pow_le_pow_right (by omega) h1
      omega
  have hilog_le : ilog ≤ 63 := by omega
  have hshift_eq : shift = (ilog + 1) / 2 := by
    simp only [shift]
    have h1 : ilog &&& 1 = ilog % 2 := Nat.and_one_is_mod ilog
    have h2 : ilog >>> 1 = ilog / 2 := Nat.shiftRight_eq_div_pow ilog 1
    omega
  have hshift_ge : 6 ≤ shift := by omega
  have hshift_le : shift ≤ 32 := by omega
  have h2s_lt : 2 ^ shift < 2 ^ 63 := Nat.pow_lt_pow_right (by omega) (by omega)
  have h1sh : (1#64 <<< shift).toNat = 2 ^ shift := by
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : 2 ^ shift < 2 ^ 64)]
  have hnsh : (n >>> shift).toNat = n.toNat / 2 ^ shift := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h2s_ge64 : 64 ≤ 2 ^ shift := by
    have : 2 ^ 6 ≤ 2 ^ shift := Nat.pow_le_pow_right (by omega) hshift_ge
    simpa using this
  have hdiv_small : n.toNat / 2 ^ shift ≤ n.toNat / 64 :=
    Nat.div_le_div_left h2s_ge64 (by omega)
  have hsum_lt : 2 ^ shift + n.toNat / 2 ^ shift < 2 ^ 64 := by
    have := n.isLt; omega
  have hres : (((1#64 <<< shift) + (n >>> shift)) >>> 1).toNat =
      (2 ^ shift + n.toNat / 2 ^ shift) / 2 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, h1sh, hnsh,
        Nat.mod_eq_of_lt hsum_lt, Nat.shiftRight_eq_div_pow]
  rw [hres]
  have hn_ge_pow : 2 ^ ilog ≤ n.toNat := by
    have h1 : (n ||| 1#64).toNat = if n.toNat % 2 = 0 then n.toNat + 1 else n.toNat := by
      simp only [BitVec.toNat_or, BitVec.toNat_ofNat]
      exact nat_or_one_eq n.toNat
    have heven : 2 ^ ilog % 2 = 0 := by
      rw [show ilog = (ilog - 1) + 1 by omega, Nat.pow_succ]; omega
    have hge := hclz_bounds.1
    rw [h1] at hge
    split at hge <;> omega
  have h2s_le : 2 ^ shift * 32 ≤ 2 ^ ilog := by
    have hpow : 2 ^ shift * 2 ^ 5 ≤ 2 ^ ilog := by
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    simpa using hpow
  have h2s_small : 2 ^ shift ≤ n.toNat / 32 := by
    have : 2 ^ shift * 32 ≤ n.toNat := Nat.le_trans h2s_le hn_ge_pow
    omega
  constructor <;> omega

theorem sqrtApprox_pos (n : BitVec 64) (hn : 4096 < n.toNat) :
    1 ≤ (sqrtApprox n).toNat :=
  (sqrtApprox_bounds n hn).1

theorem sqrtApprox_le_half (n : BitVec 64) (hn : 4096 < n.toNat) :
    (sqrtApprox n).toNat ≤ n.toNat / 2 :=
  (sqrtApprox_bounds n hn).2

end VerifiedLibraries.RustStd.Pure

end
