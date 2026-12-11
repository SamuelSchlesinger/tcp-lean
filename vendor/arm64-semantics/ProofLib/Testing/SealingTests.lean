/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic

/-!
# External Module Sealing & Core Combinator Regression Tests (`ProofLib.Testing.SealingTests`)

- **Layer / Role**: Regression test suite (`ProofLib:Testing`, imports only `ProofLib.Logic`).
- **Purpose**: Verifies that `SepProp`, its constructors/projections (`SepProp.mk`, `SepProp.raw`),
  and core connectives/predicates (`sepConj`, `ptsTo`, `Reaches`) are module-sealed against external
  unfolding, while public separation-logic, fraction, stack, file-descriptor, and ghost-map laws
  compose cleanly.
-/

public section

namespace AtomSep.Testing

/-! ## 1. Negative Sealing Tests (`#guard_msgs`) -/

/--
error: Tactic `unfold` failed to unfold `SepProp` in
  P = P
-/
#guard_msgs in
example (P : SepProp) : P = P := by
  unfold SepProp

/--
error: Tactic `delta` failed: did not delta reduce [AtomSep.SepProp]

P : SepProp
⊢ P = P
-/
#guard_msgs in
example (P : SepProp) : P = P := by
  delta SepProp

/--
error: Tactic `unfold` failed to unfold `sepConj` in
  P ∗ Q = P ∗ Q
-/
#guard_msgs in
example (P Q : SepProp) : (P ∗ Q) = (P ∗ Q) := by
  unfold sepConj

/--
error: Tactic `unfold` failed to unfold `ptsTo` in
  ptsTo addr Dfrac.full bs = ptsTo addr Dfrac.full bs
-/
#guard_msgs in
example (addr : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo addr .full bs = ptsTo addr .full bs := by
  unfold ptsTo

/--
error: Tactic `unfold` failed to unfold `Reaches` in
  Reaches onExit pc P post
-/
#guard_msgs in
example (onExit : Arm64.Process.ProcessOutcome → Prop) (pc : BitVec 64)
    (P : SepProp) (post : BitVec 64 → SepProp) (h : Reaches onExit pc P post) :
    Reaches onExit pc P post := by
  unfold Reaches
  exact h

/--
error: Unknown constant `AtomSep.SepProp.mk`
-/
#guard_msgs in
#check SepProp.mk

/--
error: Unknown constant `AtomSep.SepProp.raw`
-/
#guard_msgs in
#check SepProp.raw

/--
error: Unknown constant `_private.ProofLib.Logic.Core.0.AtomSep.SepProp.raw`
-/
#guard_msgs in
example (P : SepProp) := P.raw

/-! ## 2. Positive Public-API Regression Tests -/

/-- 5-way associative-commutative permutation of `sepConj` via `ac_rfl`. -/
theorem sepConj_perm5 (P1 P2 P3 P4 P5 : SepProp) :
    (P1 ∗ P2 ∗ P3 ∗ P4 ∗ P5) = (P4 ∗ (P1 ∗ P5) ∗ (P3 ∗ P2)) := by
  ac_rfl

/-- `Qp.full = Qp.half + Qp.half` and fractional splitting of `ptsTo`. -/
theorem qp_full_split_ptsTo (addr : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo addr .full bs =
      (ptsTo addr (.own Qp.half) bs ∗ ptsTo addr (.own Qp.half) bs) := by
  have hfull : Qp.full = Qp.half + Qp.half := Qp.full_eq_half_add_half
  unfold Dfrac.full
  rw [hfull, ptsTo_split_own]

/-- Freezing `ptsTo` into persistent `.discarded` ownership and duplicating it. -/
theorem ptsTo_persist_and_dup (addr : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo addr .full bs ⊢
      |==> (ptsTo addr .discarded bs ∗ ptsTo addr .discarded bs) := by
  refine Entails.trans (ptsTo_persist addr .full bs) ?_
  apply bupd_mono
  rw [← pers_dup (ptsTo addr .discarded bs)]
  exact Entails.rfl

/-- Additive splitting and recombination of dynamic file-descriptor credits (`fdCredit_add`). -/
theorem fdCredit_split_recombine (a b c : Nat) :
    fdCredit (a + b + c) = (fdCredit c ∗ fdCredit a ∗ fdCredit b) := by
  rw [fdCredit_add, fdCredit_add]
  ac_rfl

/-- Stack frame allocation (`stackBelow_alloc`) followed by uninitialized deallocation
    (`stackBelow_free_uninit`) restores the exact `StackBelow` capacity. -/
theorem stackBelow_alloc_and_free (sp : BitVec 64) {cap frame : Nat} (hle : frame ≤ cap) :
    (⌜frame ≤ sp.toNat⌝ ∗
      StackBelow (sp - BitVec.ofNat 64 frame) (cap - frame) ∗
      ptsToUninit (sp - BitVec.ofNat 64 frame) frame) ⊢
      StackBelow sp cap := by
  apply pure_sepConj_elim_left
  intro hf
  rw [stackBelow_free_uninit hf, Nat.sub_add_cancel hle]
  exact Entails.rfl

/-- Full round-trip composing `stackBelow_alloc` with `stackBelow_free_uninit`. -/
theorem stackBelow_roundtrip (sp : BitVec 64) {cap frame : Nat} (hle : frame ≤ cap) :
    StackBelow sp cap ⊢ StackBelow sp cap :=
  Entails.trans (stackBelow_alloc hle) (stackBelow_alloc_and_free sp hle)

/-- Allocate an empty authoritative `Nat` ghost map, insert a key-value entry, and look up its
    value via `ghostNatMap_alloc_empty`, `ghostNatMap_insert`, and `ghostNatMap_lookup`. -/
theorem ghostNatMap_alloc_insert_lookup (k : Nat) (bs : List (BitVec 8)) :
    emp ⊢ |==> ∃ₛ γ, ∃ₛ m,
      ghostNatMapAuth γ m ∗
      ghostNatMapFrag γ k .full bs ∗
      ⌜m k = some bs⌝ := by
  refine Entails.trans ghostNatMap_alloc_empty ?_
  apply bupd_bind
  apply sepExists_elim
  intro γ
  refine Entails.trans (ghostNatMap_insert (γ := γ) (m := fun _ => none) (k := k) bs rfl) ?_
  apply bupd_mono
  let m1 : Nat → Option (List (BitVec 8)) := fun k' => if k' = k then some bs else none
  have hlookup :
      (ghostNatMapAuth γ m1 ∗ ghostNatMapFrag γ k .full bs) ⊢
        (⌜m1 k = some bs⌝ ∗ (ghostNatMapAuth γ m1 ∗ ghostNatMapFrag γ k .full bs)) :=
    assert_pure_left ghostNatMap_lookup
  refine Entails.trans hlookup ?_
  apply pure_sepConj_elim_left
  intro hmk
  refine Entails.trans ?_ (sepExists_intro _ γ)
  refine Entails.trans ?_ (sepExists_intro _ m1)
  rw [← sepConj_assoc]
  exact pure_sepConj_intro_right hmk Entails.rfl

end AtomSep.Testing
