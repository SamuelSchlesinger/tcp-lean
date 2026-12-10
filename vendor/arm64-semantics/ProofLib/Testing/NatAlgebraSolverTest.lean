/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Solvers

/-!
# Regression & Negative Tests for `nat_ring` / `nat_divmod` (`ProofLib.Testing.NatAlgebraSolverTest`)

- **Layer / Role**: Untrusted tactic regression test suite (`ProofLib:Testing`).
- **Purpose**: Exercises exact `Nat`/`Int` polynomial equalities, symbolic/concrete modular
  polynomial congruences, radix-`2^k` shifts/masks, nested Horner `div`/`mod`, automatic
  `Nat.mod_eq_of_lt` / `Nat.div_eq_of_lt` elimination with `BitVec.isLt`, power-of-two alignment,
  negative `#guard_msgs` tests, and kernel axiom hygiene.
-/

set_option autoImplicit false

public section

namespace ProofLib.Testing.NatAlgebraSolverTest

/-! ## 1. `nat_ring`: Exact `Nat` Semiring Identities (Zero Mathlib, Zero Axioms) -/

theorem nat_square_expand (a b : Nat) :
    (a + b) * (a + b) = a * a + 2 * a * b + b * b := by
  nat_ring

theorem nat_horner_base256 (b0 b1 b2 b3 : Nat) :
    b0 + 256 * (b1 + 256 * (b2 + 256 * b3)) =
      b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 := by
  nat_ring

theorem nat_pow_symbolic_shift (s : Nat) :
    2 ^ (s + 7) = 128 * 2 ^ s := by
  nat_ring

theorem nat_pow_cube (x y : Nat) :
    (x + y) ^ 3 = x ^ 3 + 3 * x ^ 2 * y + 3 * x * y ^ 2 + y ^ 3 := by
  nat_ring

theorem nat_distrib_multi (a b c d : Nat) :
    (a + b) * (c + d) = a * c + b * d + a * d + b * c := by
  nat_ring

/-! ## 2. `nat_ring`: Modular Polynomial Congruences (Symbolic & Concrete Modulus) -/

theorem nat_mod_drop_mul_sym (a b m : Nat) :
    (a + b * m) % m = a % m := by
  nat_ring

theorem nat_mod_nested_sym (a b c d m : Nat) :
    ((a % m) * (b + c * m) + d * m) % m = (b * a) % m := by
  nat_ring

theorem nat_mod_square_sym (a b m : Nat) :
    (a + b + m) ^ 2 % m = (a ^ 2 + 2 * a * b + b ^ 2) % m := by
  nat_ring

theorem nat_mod_adler32_step (rawS1 b k : Nat) :
    (rawS1 % 65521 + b + 65521 * k) % 65521 = (rawS1 + b) % 65521 := by
  nat_ring

theorem nat_mod_coeff_reduce_const (x y : Nat) :
    (65522 * x + 131043 * y) % 65521 = (x + y) % 65521 := by
  nat_ring

/-! ## 3. `nat_ring`: Exact `Int` Commutative Ring Identities (Zero Mathlib) -/

theorem int_diff_of_squares (a b : Int) :
    (a - b) * (a + b) = a ^ 2 - b ^ 2 := by
  nat_ring

theorem int_cube_sub (x y : Int) :
    (x - y) ^ 3 = x ^ 3 - 3 * x ^ 2 * y + 3 * x * y ^ 2 - y ^ 3 := by
  nat_ring

theorem int_barrett_rearrange (q r m t : Int) :
    (q * m + r) - (q - t) * m = r + t * m := by
  nat_ring

/-! ## 4. `nat_divmod`: Radix-`2^k` Shifts, Masks, Nested `div`/`mod`, & `Nat.mod_eq_of_lt` -/

theorem divmod_horner_div (q r : Nat) (hr : r < 256) :
    (256 * q + r) / 256 = q := by
  nat_divmod

theorem divmod_horner_mod (q r : Nat) (hr : r < 256) :
    (256 * q + r) % 256 = r := by
  nat_divmod

theorem divmod_shift_and_pack (hi lo : Nat) (hlo : lo < 256) :
    ((hi <<< 8) + lo) >>> 8 = hi := by
  nat_divmod

theorem divmod_shift_and_mask (hi lo : Nat) (hlo : lo < 256) :
    ((hi <<< 8) + lo) &&& 0xff = lo := by
  nat_divmod

theorem divmod_bv_mod_elim (a b : BitVec 8) :
    (a.toNat + b.toNat) % 65536 = a.toNat + b.toNat := by
  nat_divmod

theorem divmod_bv_pack_unpack (hi lo : BitVec 8) :
    (256 * hi.toNat + lo.toNat) / 256 = hi.toNat := by
  nat_divmod

theorem divmod_bv_pack_mod (hi lo : BitVec 8) :
    (256 * hi.toNat + lo.toNat) % 256 = lo.toNat := by
  nat_divmod

theorem divmod_nested_shift_right (x : Nat) :
    (x >>> 3) >>> 5 = x / 256 := by
  nat_divmod

theorem divmod_mod_mul_div (x : Nat) :
    (x % 65536) / 256 = (x / 256) % 256 := by
  nat_divmod

theorem divmod_pow2_align_concrete (k : Nat) (hk : 3 ≤ k) :
    (2 ^ k) % 8 = 0 := by
  nat_divmod

theorem divmod_pow2_align_sym (k j : Nat) (h : j ≤ k) :
    (2 ^ k) % (2 ^ j) = 0 := by
  nat_divmod

theorem divmod_align_linear_combo (a b : Nat) (k : Nat) (hk : 4 ≤ k) :
    (16 * a + 2 ^ k + 32 * b) % 16 = 0 := by
  nat_divmod

theorem divmod_align_sub (a b : Nat) :
    (8 * a - 8 * b) % 8 = 0 := by
  nat_divmod

theorem divmod_and_general_mask (x k : Nat) (h : x < 2 ^ k) :
    x &&& (2 ^ k - 1) = x := by
  nat_divmod

theorem divmod_multi_goal_scoped (a b : Nat) (h : b < 8) :
    (8 * a + b) % 8 = b ∧ (a + b) * (a + b) = a * a + 2 * a * b + b * b := by
  constructor
  · nat_divmod
  · nat_ring

theorem divmod_int_subterm_safe (a : Int) :
    (8 * a) % 8 = 0 := by
  nat_divmod

/-! ## 5. Negative Tests (`#guard_msgs`) -/

/--
error: nat_ring: normalized `Nat` polynomials do not match
  LHS: a + b
  RHS: a * b
-/
#guard_msgs in
theorem neg_nat_ring_false (a b : Nat) : a + b = a * b := by
  nat_ring

/--
error: nat_ring: normalized `Int` polynomials do not match
  LHS: a - b
  RHS: b - a
-/
#guard_msgs in
theorem neg_int_ring_false (a b : Int) : a - b = b - a := by
  nat_ring

/--
error: nat_divmod: could not close goal
  r % 256 = r
-/
#guard_msgs in
theorem neg_nat_divmod_missing_bound (q r : Nat) : (256 * q + r) % 256 = r := by
  nat_divmod

/-! ## 6. Axiom Hygiene Check (Zero / Standard Axioms Only) -/

/--
info: 'ProofLib.Testing.NatAlgebraSolverTest.nat_square_expand' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms nat_square_expand

/--
info: 'ProofLib.Testing.NatAlgebraSolverTest.nat_mod_nested_sym' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms nat_mod_nested_sym

/--
info: 'ProofLib.Testing.NatAlgebraSolverTest.int_diff_of_squares' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms int_diff_of_squares

/--
info: 'ProofLib.Testing.NatAlgebraSolverTest.divmod_bv_pack_unpack' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms divmod_bv_pack_unpack

end ProofLib.Testing.NatAlgebraSolverTest
