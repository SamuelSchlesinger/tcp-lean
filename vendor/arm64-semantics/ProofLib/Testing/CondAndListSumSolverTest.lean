/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Solvers

/-!
# Regression & Negative Tests for `cond_solve` / `cond_norm` & `list_sum_solve` (`ProofLib.Testing.CondAndListSumSolverTest`)

- **Layer / Role**: Untrusted tactic regression test suite (`ProofLib:Testing`).
- **Purpose**: Exercises hypothesis-aware `ite`/`dite`/`cond` pruning, `Bool`↔`Prop` reflection,
  `Option.bind`/`Except.bind`/`Prod` inversion, `cond_solve!` bounded splitting, linear
  `List.sum`/`map`/`filter`/`flatMap` equalities and inequalities, multi-goal scoping, negative
  `#guard_msgs` diagnostics, and kernel axiom hygiene.
-/

set_option autoImplicit false

public section

namespace ProofLib.Testing.CondAndListSumSolverTest

/-! ## 1. `cond_solve` & `cond_norm`: `ite`/`dite`/`cond` Pruning & `Bool`↔`Prop` Reflection -/

theorem ite_prune_by_omega (a b c : Nat) (h1 : a + 3 ≤ b) (h2 : b < c) :
    (if a < c then (if b ≤ a then 0 else a + b) else 99) = a + b := by
  cond_solve

theorem ite_prune_with_bv_bound (x : BitVec 8) :
    (if x.toNat < 256 then x.toNat + 1 else 0) = x.toNat + 1 := by
  cond_solve

theorem bool_reflect_and_beq (x y a b : Nat)
    (h : ((x == y) && !(a < b)) = true) :
    x = y ∧ b ≤ a := by
  cond_solve

theorem bool_reflect_iff (x y a b : Nat) :
    ((x == y) && (a != b)) = true ↔ x = y ∧ a ≠ b := by
  cond_solve

theorem cond_prune_from_bool_hyp (b : Bool) (x y : Nat) (h : (!b) = true) :
    cond b x y = y := by
  cond_solve

theorem option_bind_chain_inv {α β γ : Type}
    (m : Option α) (f : α → Option β) (g : β → Option γ) (r : γ)
    (h : (do let a ← m; let b ← f a; g b) = some r) :
    ∃ a b, m = some a ∧ f a = some b ∧ g b = some r := by
  cond_norm
  exact ⟨_, _, ‹_›, ‹_›, ‹_›⟩

theorem option_bind_guard_elim (x y r : Nat)
    (h : ((if x < 10 then some (x + 1) else none) >>= fun a =>
          if a ≤ 10 then some (a + y) else none) = some r) :
    x < 10 ∧ r = x + 1 + y := by
  cond_solve

theorem except_bind_chain_inv (x r : Nat)
    (h : ((if x < 5 then Except.ok (x * 2) else Except.error "too big") >>= fun a =>
          Except.ok (a + 3)) = Except.ok r) :
    x < 5 ∧ r = x * 2 + 3 := by
  cond_solve

theorem prod_some_inj_elim (a b c d : Nat)
    (h : some (a, b) = some (c, d)) :
    a + b = c + d := by
  cond_solve

theorem cond_solve_bang_split (a b : Nat) :
    (if a < b then b - a else 0) + a = if a < b then b else a := by
  cond_solve!

theorem cond_prune_preserves_hyp (a b : Nat) (h : a < b) :
    (if a < b then b - a else 0) + a = b := by
  cond_solve

theorem cond_multi_goal_scoped (a b : Nat) (h : a < b) :
    (if a < b then 1 else 2) = 1 ∧ (if b < a then 3 else 4) = 4 := by
  constructor
  · cond_solve
  · cond_solve

/-! ## 2. `list_sum_solve`: Linear `List.sum` / `map` / `filter` / `flatMap` Obligations -/

theorem sum_map_linear_combo {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map fun x => 3 * f x + 2 * g x + 1).sum =
      3 * (xs.map f).sum + 2 * (xs.map g).sum + xs.length := by
  list_sum_solve

theorem sum_map_const_mul {α : Type} (xs : List α) (c : Nat) (f : α → Nat) :
    (xs.map fun x => f x * c + c).sum = (xs.map f).sum * c + xs.length * c := by
  list_sum_solve

theorem sum_map_filter_partition {α : Type} (xs : List α) (p : α → Bool) (f : α → Nat) :
    ((xs.filter p).map fun x => 4 * f x + 1).sum +
      ((xs.filter fun x => !p x).map fun x => 4 * f x + 1).sum =
      4 * (xs.map f).sum + xs.length := by
  list_sum_solve

theorem sum_filter_sub_le_corpus {α : Type} (xs : List α) (p : α → Bool) (f g : α → Nat) :
    ((xs.filter p).map fun x => f x - g x).sum ≤ (xs.map f).sum := by
  list_sum_solve

theorem sum_flatMap_length {α β : Type} (xs : List α) (f : α → List β) :
    (xs.flatMap f).length = (xs.map fun x => (f x).length).sum := by
  list_sum_solve

theorem sum_append_cons_replicate (xs ys : List Nat) (a n c : Nat) :
    (a :: xs ++ List.replicate n c ++ ys).sum = a + xs.sum + n * c + ys.sum := by
  list_sum_solve

theorem sum_take_drop_bound (xs : List Nat) (n : Nat) :
    (xs.take n).sum ≤ xs.sum ∧ (xs.drop n).sum ≤ xs.sum := by
  constructor
  · list_sum_solve
  · list_sum_solve

theorem sum_map_pointwise_mono {α : Type} (xs : List α) (f : α → Nat) :
    (xs.map fun x => f x + 1).sum ≤ (xs.map fun x => 2 * f x + 3).sum := by
  list_sum_solve

theorem sum_map_pointwise_const_bound {α : Type} (xs : List α) (f : α → Nat) (k : Nat)
    (h : ∀ x ∈ xs, f x ≤ k) :
    (xs.map f).sum ≤ xs.length * k := by
  list_sum_solve

theorem sum_mem_bound {α : Type} (xs : List α) (f : α → Nat) (x : α) (hx : x ∈ xs) :
    f x ≤ (xs.map f).sum := by
  list_sum_solve

theorem sum_filter_len_le {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length ≤ xs.length := by
  list_sum_solve

/-! ## 3. Negative Tests (`#guard_msgs`) -/

/--
error: cond_solve: could not close goal
  (if a < b then 1 else 2) = 1
-/
#guard_msgs in
theorem neg_cond_solve_undecided (a b : Nat) : (if a < b then 1 else 2) = 1 := by
  cond_solve

/--
error: list_sum_solve: could not close goal
  (List.map f xs).sum ≤ (List.map g xs).sum
-/
#guard_msgs in
theorem neg_list_sum_unrelated {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  list_sum_solve

/-! ## 4. Axiom Hygiene Checks (Standard Axioms Only) -/

/--
info: 'ProofLib.Testing.CondAndListSumSolverTest.except_bind_chain_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms except_bind_chain_inv

/--
info: 'ProofLib.Testing.CondAndListSumSolverTest.sum_map_filter_partition' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms sum_map_filter_partition

/--
info: 'ProofLib.Testing.CondAndListSumSolverTest.sum_filter_sub_le_corpus' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms sum_filter_sub_le_corpus

end ProofLib.Testing.CondAndListSumSolverTest
