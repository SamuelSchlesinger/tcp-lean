/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic
public import ProofLib.Sep.Array
public import VerifiedLibraries.CxxAbi.Proofs.Vtable

import ProofLib.Sep.Tactics

set_option autoImplicit false

/-!
# Parametric C++ Template Container Representations, Focus, & Loop Rules (`VerifiedLibraries.Libcxx.Proofs.Containers.ElemRep`)

Higher-order, layout-parametric separation-logic abstractions for LLVM `libc++` generic containers,
independent of `RustStd`:

1. `CxxFocus` & `CxxFocus2`: ramified-frame single- and two-hole mutable-borrow combinators with
   composition (`compose`) and `Reaches` mutation/read lifting.
2. `CxxElemsAt`: strided higher-order contiguous element array with split/append/snoc, `CxxFocus` /
   `CxxFocus2` element accessors, `PtsToArray` / flat-byte `ptsTo` bridges, and reclamation.
3. Higher-order AAPCS64 template callback contracts: `CxxDtorContract`, `CxxCompareContract`,
   `CxxEqContract`, and `CxxHashContract`.
4. Parametric LLVM `libc++` container representations: `CxxSpanAt` (`std::span<T>`),
   `CxxStringViewAt` (`std::string_view`), `CxxVecBufOwn` / `CxxVecAtPtr` / `CxxVecAt`
   (`std::__1::vector<T>`), `CxxUniquePtrAt` (`std::unique_ptr<T>`), `CxxSharedWeakCountAt`
   (`std::__1::__shared_weak_count`), and `CxxSharedPtrAt` (`std::__1::shared_ptr<T>`).
5. Pointer-range iterator cursors (`CxxPtrIterAt`, `CxxPtrIterMutAt`) and generic machine-code loop
   rules (`reaches_cxx_ptr_fold`, `reaches_cxx_ptr_for_each`, `reaches_cxx_destroy_elems`,
   `reaches_cxx_destroy_elems_of_contract`).
-/

public section

namespace VerifiedLibraries.Libcxx

open AtomSep
open Arm64.Process
open VerifiedLibraries.CxxAbi

/-! ## Private Arithmetic, List, & Separation Helpers -/

private theorem bv64_add_ofNat_add (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem bv64_add_stride_step (p : BitVec 64) (s n : Nat) :
    p + BitVec.ofNat 64 s + BitVec.ofNat 64 (s * n) = p + BitVec.ofNat 64 (s * (n + 1)) := by
  rw [bv64_add_ofNat_add, Nat.mul_add, Nat.mul_one, Nat.add_comm]

private theorem bv64_add_stride_succ (p : BitVec 64) (s n : Nat) :
    p + BitVec.ofNat 64 (s * n) + BitVec.ofNat 64 s = p + BitVec.ofNat 64 (s * (n + 1)) := by
  rw [bv64_add_ofNat_add, Nat.mul_add, Nat.mul_one]

private theorem bv64_add_ofNat_sub_right (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 (a + b) - BitVec.ofNat 64 b = p + BitVec.ofNat 64 a := by
  rw [← bv64_add_ofNat_add, BitVec.add_sub_cancel]

private theorem bv64_eq_add_ofNat_iff_zero {p : BitVec 64} {a : Nat} (h : a < 2 ^ 64) :
    p = p + BitVec.ofNat 64 a ↔ a = 0 := by
  constructor
  · intro heq
    have h0 : BitVec.ofNat 64 a = 0#64 := by
      have hsub := congrArg (fun x => x - p) heq
      rw [BitVec.sub_self, BitVec.add_comm, BitVec.add_sub_cancel] at hsub
      exact hsub.symm
    have hto := congrArg BitVec.toNat h0
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at hto
    exact hto
  · intro ha; subst ha; simp

private theorem list_decomp_at {T : Type} (xs : List T) {i : Nat} (hi : i < xs.length) :
    xs = xs.take i ++ [xs[i]'hi] ++ xs.drop (i + 1) := by
  have h1 := (List.take_append_drop i xs).symm
  rw [List.drop_eq_getElem_cons hi] at h1
  exact h1.trans (by simp)

private theorem list_set_decomp_at {T : Type} (xs : List T) {i : Nat}
    (hi : i < xs.length) (x' : T) :
    xs.set i x' = xs.take i ++ [x'] ++ xs.drop (i + 1) := by
  induction xs generalizing i with
  | nil => cases hi
  | cons y ys ih =>
      cases i with
      | zero => simp
      | succ k =>
          simp only [List.set_cons_succ, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
          exact congrArg (y :: ·) (ih (by simpa using hi))

private theorem list_decomp_two {T : Type} (xs : List T) {i j : Nat}
    (hij : i < j) (hj : j < xs.length) :
    xs = xs.take i ++ [xs[i]'(Nat.lt_trans hij hj)] ++
         (xs.drop (i + 1)).take (j - (i + 1)) ++ [xs[j]'hj] ++ xs.drop (j + 1) := by
  have hi : i < xs.length := Nat.lt_trans hij hj
  have hdrop_len : j - (i + 1) < (xs.drop (i + 1)).length := by simp only [List.length_drop]; omega
  have hmid := list_decomp_at (xs.drop (i + 1)) hdrop_len
  have hget : (xs.drop (i + 1))[j - (i + 1)]'hdrop_len = xs[j]'hj := by
    rw [List.getElem_drop]; congr 1; omega
  have hdrop2 : (xs.drop (i + 1)).drop (j - (i + 1) + 1) = xs.drop (j + 1) := by
    rw [List.drop_drop]; congr 1; omega
  rw [hget, hdrop2] at hmid
  calc
    xs = xs.take i ++ [xs[i]'hi] ++ xs.drop (i + 1) := list_decomp_at xs hi
    _ = xs.take i ++ [xs[i]'hi] ++
        ((xs.drop (i + 1)).take (j - (i + 1)) ++ [xs[j]'hj] ++ xs.drop (j + 1)) := by rw [← hmid]
    _ = _ := by simp [List.append_assoc]

private theorem list_set2_decomp_two {T : Type} (xs : List T) {i j : Nat}
    (hij : i < j) (hj : j < xs.length) (x' y' : T) :
    (xs.set i x').set j y' =
      xs.take i ++ [x'] ++ (xs.drop (i + 1)).take (j - (i + 1)) ++ [y'] ++ xs.drop (j + 1) := by
  have hi : i < xs.length := Nat.lt_trans hij hj
  have hj' : j < (xs.set i x').length := by simpa using hj
  rw [list_set_decomp_at (xs.set i x') hj' y']
  have hset := list_set_decomp_at xs hi x'
  have hlen1 : (xs.take i ++ [x']).length = i + 1 := by
    simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  have htake : (xs.set i x').take j = xs.take i ++ [x'] ++ (xs.drop (i + 1)).take (j - (i + 1)) := by
    rw [hset, List.take_append, hlen1, List.take_of_length_le (by omega)]
  have hdrop : (xs.set i x').drop (j + 1) = xs.drop (j + 1) := by
    rw [hset, List.drop_append, hlen1, List.drop_of_length_le (by omega), List.nil_append, List.drop_drop]
    congr 1; omega
  rw [htake, hdrop]

private theorem entails_pure_elim_mid {A B Q : SepProp} {φ : Prop}
    (h : φ → (A ∗ B) ⊢ Q) : (A ∗ ⌜φ⌝ ∗ B) ⊢ Q :=
  Entails.trans (by sep_perm) (pure_sepConj_elim_left h)

private theorem entails_pure_elim_mid3 {A B C Q : SepProp} {φ : Prop}
    (h : φ → (A ∗ B ∗ C) ⊢ Q) : (A ∗ B ∗ ⌜φ⌝ ∗ C) ⊢ Q :=
  Entails.trans (by sep_perm) (pure_sepConj_elim_left h)

private theorem entails_pure_elim_last4 {A B C Q : SepProp} {φ : Prop}
    (h : φ → (A ∗ B ∗ C) ⊢ Q) : (A ∗ B ∗ C ∗ ⌜φ⌝) ⊢ Q :=
  Entails.trans (by sep_perm) (pure_sepConj_elim_left h)

private theorem entails_pure_elim_mid4 {A B C D Q : SepProp} {φ : Prop}
    (h : φ → (A ∗ B ∗ C ∗ D) ⊢ Q) : (A ∗ B ∗ C ∗ ⌜φ⌝ ∗ D) ⊢ Q :=
  Entails.trans (by sep_perm) (pure_sepConj_elim_left h)

/-! ## 1. Ramified-Frame Mutable Focus (`CxxFocus` & `CxxFocus2`) -/

/-- Single-hole ramified-frame mutable borrow of `x : T` at `elemPtr` inside a container
    represented by `containerRep : C → SepProp`, re-pluggable via `update : T → C`. -/
@[expose] def CxxFocus {C T : Type}
    (elemRep : BitVec 64 → T → SepProp) (containerRep : C → SepProp)
    (update : T → C) (elemPtr : BitVec 64) (x : T) : SepProp :=
  elemRep elemPtr x ∗ (∀ₛ x', elemRep elemPtr x' -∗ containerRep (update x'))

/-- Disjoint two-hole ramified-frame mutable borrow of `x₁ : T₁` at `ptr₁` and `x₂ : T₂` at `ptr₂`
    inside a container represented by `containerRep : C → SepProp`. -/
@[expose] def CxxFocus2 {C T₁ T₂ : Type}
    (elemRep₁ : BitVec 64 → T₁ → SepProp) (elemRep₂ : BitVec 64 → T₂ → SepProp)
    (containerRep : C → SepProp) (update : T₁ → T₂ → C)
    (ptr₁ : BitVec 64) (x₁ : T₁) (ptr₂ : BitVec 64) (x₂ : T₂) : SepProp :=
  elemRep₁ ptr₁ x₁ ∗ elemRep₂ ptr₂ x₂ ∗
    (∀ₛ y₁, ∀ₛ y₂, elemRep₁ ptr₁ y₁ -∗ elemRep₂ ptr₂ y₂ -∗ containerRep (update y₁ y₂))

/-- Introduce a `CxxFocus` from `P ⊢ elemRep p x ∗ R` and a re-plugging proof for any `x'`. -/
theorem CxxFocus.intro {C T : Type} {P R : SepProp}
    {elemRep : BitVec 64 → T → SepProp} {containerRep : C → SepProp}
    {update : T → C} {p : BitVec 64} {x : T}
    (hsplit : P ⊢ elemRep p x ∗ R)
    (hclose : ∀ x', (R ∗ elemRep p x') ⊢ containerRep (update x')) :
    P ⊢ CxxFocus elemRep containerRep update p x :=
  Entails.trans hsplit (sepConj_mono_right _ (sepForall_intro fun x' => sepImp_intro (hclose x')))

/-- Re-plug an updated element `x'` into a `CxxFocus` closing wand. -/
theorem CxxFocus.close {C T : Type}
    (elemRep : BitVec 64 → T → SepProp) (containerRep : C → SepProp)
    (update : T → C) (p : BitVec 64) (x' : T) :
    (elemRep p x' ∗ (∀ₛ y, elemRep p y -∗ containerRep (update y))) ⊢
      containerRep (update x') :=
  Entails.trans (sepConj_mono_right _ (sepForall_elim _ x')) (sepImp_mp_symm _ _)

/-- Close a `CxxFocus` without changing the focused element. -/
theorem CxxFocus.close_self {C T : Type}
    (elemRep : BitVec 64 → T → SepProp) (containerRep : C → SepProp)
    (update : T → C) (p : BitVec 64) (x : T) :
    CxxFocus elemRep containerRep update p x ⊢ containerRep (update x) :=
  CxxFocus.close elemRep containerRep update p x

/-- Close a `CxxFocus` after read-only access when `update x = c`. -/
theorem CxxFocus.close_read {C T : Type}
    {elemRep : BitVec 64 → T → SepProp} {containerRep : C → SepProp}
    {update : T → C} {p : BitVec 64} {x : T} {c : C}
    (hread : update x = c) :
    CxxFocus elemRep containerRep update p x ⊢ containerRep c := by
  rw [← hread]; exact CxxFocus.close_self elemRep containerRep update p x

/-- Covariance of `CxxFocus` in the outer container representation `containerRep`. -/
theorem CxxFocus.mono_container {C T : Type}
    {elemRep : BitVec 64 → T → SepProp} {containerRep₁ containerRep₂ : C → SepProp}
    {update : T → C} {p : BitVec 64} {x : T}
    (hmono : ∀ c, containerRep₁ c ⊢ containerRep₂ c) :
    CxxFocus elemRep containerRep₁ update p x ⊢
      CxxFocus elemRep containerRep₂ update p x :=
  sepConj_mono_right _ (sepForall_mono fun y => sepImp_mono Entails.rfl (hmono (update y)))

/-- Absorb an external spatial frame `R` into a `CxxFocus`'s container representation. -/
theorem CxxFocus.reframe {C T : Type}
    (elemRep : BitVec 64 → T → SepProp) (containerRep : C → SepProp)
    (update : T → C) (p : BitVec 64) (x : T) (R : SepProp) :
    (CxxFocus elemRep containerRep update p x ∗ R) ⊢
      CxxFocus elemRep (fun c => containerRep c ∗ R) update p x := by
  refine CxxFocus.intro (R := (∀ₛ y, elemRep p y -∗ containerRep (update y)) ∗ R)
    (by unfold CxxFocus; sep_perm) (fun x' => ?_)
  exact Entails.trans (by sep_perm)
    (sepConj_mono_left R (CxxFocus.close elemRep containerRep update p x'))

/-- Transitive composition of nested mutable borrows (e.g. `vec[i][j]` or `map[k].vec[i]`). -/
theorem CxxFocus.compose {C T U : Type}
    {outerRep : BitVec 64 → T → SepProp}
    {innerRep : BitVec 64 → U → SepProp}
    {containerRep : C → SepProp}
    {outerUpdate : T → C} {innerUpdate : U → T}
    {outerPtr innerPtr : BitVec 64} {x : T} {y : U}
    (hinner : outerRep outerPtr x ⊢
      CxxFocus innerRep (outerRep outerPtr) innerUpdate innerPtr y) :
    CxxFocus outerRep containerRep outerUpdate outerPtr x ⊢
      CxxFocus innerRep containerRep (fun y' => outerUpdate (innerUpdate y')) innerPtr y := by
  let Wouter : SepProp := ∀ₛ x', outerRep outerPtr x' -∗ containerRep (outerUpdate x')
  let Winner : SepProp := ∀ₛ y', innerRep innerPtr y' -∗ outerRep outerPtr (innerUpdate y')
  refine CxxFocus.intro (R := Winner ∗ Wouter) ?_ ?_
  · exact Entails.trans (sepConj_mono_left Wouter hinner) (by unfold CxxFocus; sep_perm)
  · intro y'
    refine Entails.trans (by sep_perm :
      ((Winner ∗ Wouter) ∗ innerRep innerPtr y') ⊢ (innerRep innerPtr y' ∗ Winner) ∗ Wouter) ?_
    exact Entails.trans
      (sepConj_mono_left Wouter (CxxFocus.close innerRep (outerRep outerPtr) innerUpdate innerPtr y'))
      (CxxFocus.close outerRep containerRep outerUpdate outerPtr (innerUpdate y'))

/-- Lift a `Reaches` proof mutating a focused element `x` to `x'` directly to the enclosing
    container `containerRep (update x')`. -/
theorem CxxFocus.reaches_update {C T : Type}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {elemRep : BitVec 64 → T → SepProp} {containerRep : C → SepProp}
    {update : T → C} {p : BitVec 64} {x x' : T}
    {F : SepProp} {Q : BitVec 64 → SepProp}
    (hbody : Reaches onExit pc (elemRep p x ∗ F) (fun pc' => elemRep p x' ∗ Q pc')) :
    Reaches onExit pc
      (CxxFocus elemRep containerRep update p x ∗ F)
      (fun pc' => containerRep (update x') ∗ Q pc') := by
  let W : SepProp := ∀ₛ y, elemRep p y -∗ containerRep (update y)
  refine Reaches.conseq (P' := (elemRep p x ∗ F) ∗ W)
    (post' := fun pc' => (elemRep p x' ∗ Q pc') ∗ W)
    (by dsimp only [CxxFocus]; sep_perm) (fun pc' => ?_) (Reaches.frame W hbody)
  exact Entails.trans (by sep_perm)
    (sepConj_mono_left (Q pc') (CxxFocus.close elemRep containerRep update p x'))

/-- Existential variant of `CxxFocus.reaches_update` when the updated element `x'` and pure side
    condition `φ x'` are produced existentially by the body. -/
theorem CxxFocus.reaches_update_exists {C T : Type}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {elemRep : BitVec 64 → T → SepProp} {containerRep : C → SepProp}
    {update : T → C} {p : BitVec 64} {x : T}
    {F : SepProp} {φ : T → Prop} {Q : BitVec 64 → T → SepProp}
    (hbody : Reaches onExit pc (elemRep p x ∗ F)
      (fun pc' => ∃ₛ x', ⌜φ x'⌝ ∗ elemRep p x' ∗ Q pc' x')) :
    Reaches onExit pc
      (CxxFocus elemRep containerRep update p x ∗ F)
      (fun pc' => ∃ₛ x', ⌜φ x'⌝ ∗ containerRep (update x') ∗ Q pc' x') := by
  let W : SepProp := ∀ₛ y, elemRep p y -∗ containerRep (update y)
  refine Reaches.conseq (P' := (elemRep p x ∗ F) ∗ W)
    (post' := fun pc' => (∃ₛ x', ⌜φ x'⌝ ∗ elemRep p x' ∗ Q pc' x') ∗ W)
    (by dsimp only [CxxFocus]; sep_perm) (fun pc' => ?_) (Reaches.frame W hbody)
  rw [sepExists_sepConj_left]
  refine sepExists_mono fun x' =>
    Entails.trans (by sep_perm :
      (⌜φ x'⌝ ∗ elemRep p x' ∗ Q pc' x') ∗ W ⊢ ⌜φ x'⌝ ∗ (elemRep p x' ∗ W) ∗ Q pc' x') ?_
  exact sepConj_mono_right _ (sepConj_mono_left (Q pc' x')
    (CxxFocus.close elemRep containerRep update p x'))

/-- Lift a read-only `Reaches` proof on a focused element back to `containerRep c` when
    `update x = c`. -/
theorem CxxFocus.reaches_read {C T : Type}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {elemRep : BitVec 64 → T → SepProp} {containerRep : C → SepProp}
    {update : T → C} {p : BitVec 64} {x : T} {c : C}
    {F : SepProp} {Q : BitVec 64 → SepProp}
    (hread : update x = c)
    (hbody : Reaches onExit pc (elemRep p x ∗ F) (fun pc' => elemRep p x ∗ Q pc')) :
    Reaches onExit pc
      (CxxFocus elemRep containerRep update p x ∗ F)
      (fun pc' => containerRep c ∗ Q pc') := by
  rw [← hread]; exact CxxFocus.reaches_update hbody

/-- Introduce a `CxxFocus2` from a two-element split and a joint re-plugging proof. -/
theorem CxxFocus2.intro {C T₁ T₂ : Type} {P R : SepProp}
    {elemRep₁ : BitVec 64 → T₁ → SepProp} {elemRep₂ : BitVec 64 → T₂ → SepProp}
    {containerRep : C → SepProp} {update : T₁ → T₂ → C}
    {ptr₁ : BitVec 64} {x₁ : T₁} {ptr₂ : BitVec 64} {x₂ : T₂}
    (hsplit : P ⊢ elemRep₁ ptr₁ x₁ ∗ elemRep₂ ptr₂ x₂ ∗ R)
    (hclose : ∀ x₁' x₂',
      (R ∗ elemRep₁ ptr₁ x₁' ∗ elemRep₂ ptr₂ x₂') ⊢ containerRep (update x₁' x₂')) :
    P ⊢ CxxFocus2 elemRep₁ elemRep₂ containerRep update ptr₁ x₁ ptr₂ x₂ := by
  refine Entails.trans hsplit (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  refine sepForall_intro fun x₁' => sepForall_intro fun x₂' => sepImp_intro (sepImp_intro ?_)
  exact Entails.trans (by sep_perm) (hclose x₁' x₂')

/-- Re-plug updated elements `x₁'` and `x₂'` into a `CxxFocus2` closing wand. -/
theorem CxxFocus2.close {C T₁ T₂ : Type}
    (elemRep₁ : BitVec 64 → T₁ → SepProp) (elemRep₂ : BitVec 64 → T₂ → SepProp)
    (containerRep : C → SepProp) (update : T₁ → T₂ → C)
    (ptr₁ : BitVec 64) (x₁' : T₁) (ptr₂ : BitVec 64) (x₂' : T₂) :
    (elemRep₁ ptr₁ x₁' ∗ elemRep₂ ptr₂ x₂' ∗
      (∀ₛ y₁, ∀ₛ y₂, elemRep₁ ptr₁ y₁ -∗ elemRep₂ ptr₂ y₂ -∗ containerRep (update y₁ y₂))) ⊢
      containerRep (update x₁' x₂') := by
  let W : SepProp :=
    ∀ₛ y₁, ∀ₛ y₂, elemRep₁ ptr₁ y₁ -∗ elemRep₂ ptr₂ y₂ -∗ containerRep (update y₁ y₂)
  have h1 : W ⊢ (elemRep₁ ptr₁ x₁' -∗ elemRep₂ ptr₂ x₂' -∗ containerRep (update x₁' x₂')) :=
    Entails.trans (sepForall_elim _ x₁') (sepForall_elim _ x₂')
  refine Entails.trans (by sep_perm :
    (elemRep₁ ptr₁ x₁' ∗ elemRep₂ ptr₂ x₂' ∗ W) ⊢ (elemRep₁ ptr₁ x₁' ∗ W) ∗ elemRep₂ ptr₂ x₂') ?_
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ h1)) ?_
  exact Entails.trans (sepConj_mono_left _ (sepImp_mp_symm _ _)) (sepImp_mp _ _)

/-- Close a `CxxFocus2` without modifying either focused element. -/
theorem CxxFocus2.close_self {C T₁ T₂ : Type}
    (elemRep₁ : BitVec 64 → T₁ → SepProp) (elemRep₂ : BitVec 64 → T₂ → SepProp)
    (containerRep : C → SepProp) (update : T₁ → T₂ → C)
    (ptr₁ : BitVec 64) (x₁ : T₁) (ptr₂ : BitVec 64) (x₂ : T₂) :
    CxxFocus2 elemRep₁ elemRep₂ containerRep update ptr₁ x₁ ptr₂ x₂ ⊢
      containerRep (update x₁ x₂) :=
  CxxFocus2.close elemRep₁ elemRep₂ containerRep update ptr₁ x₁ ptr₂ x₂

/-- Swap the left and right focused positions of a `CxxFocus2` (e.g. for `std::swap(v[i], v[j])`). -/
theorem CxxFocus2.swap {C T₁ T₂ : Type}
    (elemRep₁ : BitVec 64 → T₁ → SepProp) (elemRep₂ : BitVec 64 → T₂ → SepProp)
    (containerRep : C → SepProp) (update : T₁ → T₂ → C)
    (ptr₁ : BitVec 64) (x₁ : T₁) (ptr₂ : BitVec 64) (x₂ : T₂) :
    CxxFocus2 elemRep₁ elemRep₂ containerRep update ptr₁ x₁ ptr₂ x₂ ⊢
      CxxFocus2 elemRep₂ elemRep₁ containerRep (fun x₂' x₁' => update x₁' x₂')
        ptr₂ x₂ ptr₁ x₁ := by
  let W : SepProp :=
    ∀ₛ y₁, ∀ₛ y₂, elemRep₁ ptr₁ y₁ -∗ elemRep₂ ptr₂ y₂ -∗ containerRep (update y₁ y₂)
  refine CxxFocus2.intro (R := W) (by unfold CxxFocus2; sep_perm) (fun x₂' x₁' => ?_)
  exact Entails.trans (by sep_perm)
    (CxxFocus2.close elemRep₁ elemRep₂ containerRep update ptr₁ x₁' ptr₂ x₂')

/-- Lift a `Reaches` proof mutating both focused elements `(x₁, x₂)` to `(x₁', x₂')` directly back
    into `containerRep (update x₁' x₂')`. -/
theorem CxxFocus2.reaches_update {C T₁ T₂ : Type}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {elemRep₁ : BitVec 64 → T₁ → SepProp} {elemRep₂ : BitVec 64 → T₂ → SepProp}
    {containerRep : C → SepProp} {update : T₁ → T₂ → C}
    {ptr₁ : BitVec 64} {x₁ x₁' : T₁} {ptr₂ : BitVec 64} {x₂ x₂' : T₂}
    {F : SepProp} {Q : BitVec 64 → SepProp}
    (hbody : Reaches onExit pc
      (elemRep₁ ptr₁ x₁ ∗ elemRep₂ ptr₂ x₂ ∗ F)
      (fun pc' => elemRep₁ ptr₁ x₁' ∗ elemRep₂ ptr₂ x₂' ∗ Q pc')) :
    Reaches onExit pc
      (CxxFocus2 elemRep₁ elemRep₂ containerRep update ptr₁ x₁ ptr₂ x₂ ∗ F)
      (fun pc' => containerRep (update x₁' x₂') ∗ Q pc') := by
  let W : SepProp :=
    ∀ₛ y₁, ∀ₛ y₂, elemRep₁ ptr₁ y₁ -∗ elemRep₂ ptr₂ y₂ -∗ containerRep (update y₁ y₂)
  refine Reaches.conseq (P' := (elemRep₁ ptr₁ x₁ ∗ elemRep₂ ptr₂ x₂ ∗ F) ∗ W)
    (post' := fun pc' => (elemRep₁ ptr₁ x₁' ∗ elemRep₂ ptr₂ x₂' ∗ Q pc') ∗ W)
    (by dsimp only [CxxFocus2]; sep_perm) (fun pc' => ?_) (Reaches.frame W hbody)
  exact Entails.trans (by sep_perm)
    (sepConj_mono_left (Q pc')
      (CxxFocus2.close elemRep₁ elemRep₂ containerRep update ptr₁ x₁' ptr₂ x₂'))

/-! ## 2. Higher-Order Contiguous Element Array (`CxxElemsAt`) -/

/-- Strided higher-order spatial array of C++ elements `xs : List T` starting at `ptr` with stride
    `elemSize` bytes and element representation `elemRep : BitVec 64 → T → SepProp`. -/
@[expose] def CxxElemsAt {T : Type} (elemSize : Nat)
    (elemRep : BitVec 64 → T → SepProp) (ptr : BitVec 64) : List T → SepProp
  | [] => emp
  | x :: rest =>
      elemRep ptr x ∗ CxxElemsAt elemSize elemRep (ptr + BitVec.ofNat 64 elemSize) rest

@[simp] theorem cxxElemsAt_nil {T : Type} (elemSize : Nat)
    (elemRep : BitVec 64 → T → SepProp) (ptr : BitVec 64) :
    CxxElemsAt elemSize elemRep ptr ([] : List T) = emp := rfl

@[simp] theorem cxxElemsAt_cons {T : Type} (elemSize : Nat)
    (elemRep : BitVec 64 → T → SepProp) (ptr : BitVec 64) (x : T) (rest : List T) :
    CxxElemsAt elemSize elemRep ptr (x :: rest) =
      (elemRep ptr x ∗ CxxElemsAt elemSize elemRep (ptr + BitVec.ofNat 64 elemSize) rest) := rfl

@[simp] theorem cxxElemsAt_singleton {T : Type} (elemSize : Nat)
    (elemRep : BitVec 64 → T → SepProp) (ptr : BitVec 64) (x : T) :
    CxxElemsAt elemSize elemRep ptr [x] = elemRep ptr x := by
  simp [CxxElemsAt]

theorem cxxElemsAt_append {T : Type} (elemSize : Nat)
    (elemRep : BitVec 64 → T → SepProp) (ptr : BitVec 64) (xs ys : List T) :
    CxxElemsAt elemSize elemRep ptr (xs ++ ys) =
      (CxxElemsAt elemSize elemRep ptr xs ∗
        CxxElemsAt elemSize elemRep (ptr + BitVec.ofNat 64 (elemSize * xs.length)) ys) := by
  induction xs generalizing ptr with
  | nil => simp [CxxElemsAt]
  | cons x rest ih =>
      simp only [List.cons_append, List.length_cons, CxxElemsAt]
      rw [ih (ptr + BitVec.ofNat 64 elemSize), bv64_add_stride_step, sepConj_assoc]

theorem cxxElemsAt_snoc {T : Type} (elemSize : Nat)
    (elemRep : BitVec 64 → T → SepProp) (ptr : BitVec 64) (xs : List T) (x : T) :
    CxxElemsAt elemSize elemRep ptr (xs ++ [x]) =
      (CxxElemsAt elemSize elemRep ptr xs ∗
        elemRep (ptr + BitVec.ofNat 64 (elemSize * xs.length)) x) := by
  rw [cxxElemsAt_append, cxxElemsAt_singleton]

theorem cxxElemsAt_split_at {T : Type} (elemSize : Nat)
    (elemRep : BitVec 64 → T → SepProp) (ptr : BitVec 64) (xs : List T)
    (i : Nat) (hi : i ≤ xs.length) :
    CxxElemsAt elemSize elemRep ptr xs =
      (CxxElemsAt elemSize elemRep ptr (xs.take i) ∗
        CxxElemsAt elemSize elemRep (ptr + BitVec.ofNat 64 (elemSize * i)) (xs.drop i)) := by
  have h := congrArg (CxxElemsAt elemSize elemRep ptr) (List.take_append_drop i xs).symm
  rw [cxxElemsAt_append, List.length_take, Nat.min_eq_left hi] at h
  exact h

theorem cxxElemsAt_mono {T : Type} {elemSize : Nat}
    {rep₁ rep₂ : BitVec 64 → T → SepProp}
    (hmono : ∀ p x, rep₁ p x ⊢ rep₂ p x) (ptr : BitVec 64) (xs : List T) :
    CxxElemsAt elemSize rep₁ ptr xs ⊢ CxxElemsAt elemSize rep₂ ptr xs := by
  induction xs generalizing ptr with
  | nil => exact Entails.rfl
  | cons x rest ih => exact sepConj_mono (hmono ptr x) (ih _)

theorem cxxElemsAt_to_ptsToUninit {T : Type} {elemSize : Nat}
    {elemRep : BitVec 64 → T → SepProp}
    (hreclaim : ∀ p x, elemRep p x ⊢ |==> ptsToUninit p elemSize)
    (ptr : BitVec 64) (xs : List T) (h264 : elemSize * xs.length ≤ 2 ^ 64) :
    CxxElemsAt elemSize elemRep ptr xs ⊢ |==> ptsToUninit ptr (elemSize * xs.length) := by
  induction xs generalizing ptr with
  | nil =>
      simp only [CxxElemsAt, List.length_nil, Nat.mul_zero, ptsToUninit_zero]
      exact bupd_intro emp
  | cons x rest ih =>
      simp only [CxxElemsAt, List.length_cons] at h264 ⊢
      have hmul : elemSize * (rest.length + 1) = elemSize + elemSize * rest.length := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      rw [hmul] at h264 ⊢
      refine Entails.trans (sepConj_mono (hreclaim ptr x) (ih _ (by omega))) ?_
      refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
      rw [ptsToUninit_add h264]
      exact Entails.rfl

private theorem cxxElemsAt_flatBytes_eq_ptsToArrayAt {T : Type}
    (base : BitVec 64) (dq : Dfrac) (stride : Nat)
    (encode : T → List (BitVec 8)) (k : Nat) (xs : List T) :
    CxxElemsAt stride (fun p x => ptsTo p dq (encode x)) (base + BitVec.ofNat 64 (stride * k)) xs =
      PtsToArrayAt (fun i => base + BitVec.ofNat 64 (stride * i)) dq encode k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons x rest ih =>
      simp only [CxxElemsAt, PtsToArrayAt]
      rw [bv64_add_stride_succ, ih (k + 1)]

/-- Bridge fixed-size byte-encoded `CxxElemsAt` to `ProofLib.Sep.Array`'s `PtsToArray`. -/
theorem cxxElemsAt_flatBytes_eq_ptsToArray {T : Type}
    (base : BitVec 64) (dq : Dfrac) (stride : Nat)
    (encode : T → List (BitVec 8)) (xs : List T) :
    CxxElemsAt stride (fun p x => ptsTo p dq (encode x)) base xs =
      PtsToArray base dq stride encode xs := by
  simpa [PtsToArray] using cxxElemsAt_flatBytes_eq_ptsToArrayAt base dq stride encode 0 xs

/-- Bridge byte-level `CxxElemsAt 1 (fun p b => ptsToU8 p dq b)` to contiguous `ptsTo ptr dq bs`. -/
theorem cxxElemsAt_flatBytes_eq_ptsTo (dq : Dfrac) (ptr : BitVec 64) (bs : List (BitVec 8))
    (h264 : bs.length ≤ 2 ^ 64) :
    CxxElemsAt 1 (fun p b => ptsToU8 p dq b) ptr bs = ptsTo ptr dq bs := by
  induction bs generalizing ptr with
  | nil => simp [CxxElemsAt]
  | cons b rest ih =>
      simp only [List.length_cons] at h264
      rw [cxxElemsAt_cons, ih (ptr + BitVec.ofNat 64 1) (by omega)]
      have hcons : b :: rest = [b] ++ rest := rfl
      rw [hcons, ptsTo_append (by simp only [List.length_singleton]; omega)]
      rfl

/-- Focus element `i < xs.length` of `CxxElemsAt` as a `CxxFocus`. -/
theorem cxxElemsAt_lookup_acc {T : Type} (elemSize : Nat)
    (elemRep : BitVec 64 → T → SepProp) (base : BitVec 64)
    (xs : List T) (i : Nat) (hi : i < xs.length) :
    CxxElemsAt elemSize elemRep base xs ⊢
      CxxFocus elemRep (CxxElemsAt elemSize elemRep base) (xs.set i)
        (base + BitVec.ofNat 64 (elemSize * i)) (xs[i]'hi) := by
  have htake : (xs.take i).length = i := by
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  refine CxxFocus.intro
    (R := CxxElemsAt elemSize elemRep base (xs.take i) ∗
      CxxElemsAt elemSize elemRep (base + BitVec.ofNat 64 (elemSize * (i + 1))) (xs.drop (i + 1)))
    ?_ ?_
  · have h := congrArg (CxxElemsAt elemSize elemRep base) (list_decomp_at xs hi)
    rw [cxxElemsAt_append, cxxElemsAt_append, htake, cxxElemsAt_singleton,
      List.length_append, htake, List.length_singleton] at h
    exact Entails.trans (Entails.of_eq h) (by sep_perm)
  · intro x'
    rw [list_set_decomp_at xs hi x', cxxElemsAt_append, cxxElemsAt_append, htake,
      cxxElemsAt_singleton, List.length_append, htake, List.length_singleton]
    sep_perm

private theorem cxxElemsAt_lookup2_acc_lt {T : Type} (elemSize : Nat)
    (elemRep : BitVec 64 → T → SepProp) (base : BitVec 64)
    (xs : List T) {i j : Nat} (hij : i < j) (hj : j < xs.length) :
    CxxElemsAt elemSize elemRep base xs ⊢
      CxxFocus2 elemRep elemRep (CxxElemsAt elemSize elemRep base)
        (fun x' y' => (xs.set i x').set j y')
        (base + BitVec.ofNat 64 (elemSize * i)) (xs[i]'(Nat.lt_trans hij hj))
        (base + BitVec.ofNat 64 (elemSize * j)) (xs[j]'hj) := by
  have hi : i < xs.length := Nat.lt_trans hij hj
  have hlen1 : (xs.take i).length = i := by rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  have hlen2 : ((xs.drop (i + 1)).take (j - (i + 1))).length = j - (i + 1) := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  have hadd_j : i + 1 + (j - (i + 1)) = j := by omega
  refine CxxFocus2.intro
    (R := CxxElemsAt elemSize elemRep base (xs.take i) ∗
      CxxElemsAt elemSize elemRep (base + BitVec.ofNat 64 (elemSize * (i + 1)))
        ((xs.drop (i + 1)).take (j - (i + 1))) ∗
      CxxElemsAt elemSize elemRep (base + BitVec.ofNat 64 (elemSize * (j + 1))) (xs.drop (j + 1)))
    ?_ ?_
  · have h := congrArg (CxxElemsAt elemSize elemRep base) (list_decomp_two xs hij hj)
    repeat rw [cxxElemsAt_append] at h
    simp only [cxxElemsAt_singleton, List.length_append, List.length_singleton, hlen1, hlen2, hadd_j] at h
    exact Entails.trans (Entails.of_eq h) (by sep_perm)
  · intro x' y'
    rw [list_set2_decomp_two xs hij hj x' y']
    repeat rw [cxxElemsAt_append]
    simp only [cxxElemsAt_singleton, List.length_append, List.length_singleton, hlen1, hlen2, hadd_j]
    sep_perm

/-- Focus any two distinct indices `i ≠ j` of `CxxElemsAt` as a `CxxFocus2`. -/
theorem cxxElemsAt_lookup2_acc {T : Type} (elemSize : Nat)
    (elemRep : BitVec 64 → T → SepProp) (base : BitVec 64)
    (xs : List T) {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (hne : i ≠ j) :
    CxxElemsAt elemSize elemRep base xs ⊢
      CxxFocus2 elemRep elemRep (CxxElemsAt elemSize elemRep base)
        (fun x' y' => (xs.set i x').set j y')
        (base + BitVec.ofNat 64 (elemSize * i)) (xs[i]'hi)
        (base + BitVec.ofNat 64 (elemSize * j)) (xs[j]'hj) := by
  rcases Nat.lt_or_gt_of_ne hne with hij | hji
  · exact cxxElemsAt_lookup2_acc_lt elemSize elemRep base xs hij hj
  · have hswap := Entails.trans (cxxElemsAt_lookup2_acc_lt elemSize elemRep base xs hji hi)
      (CxxFocus2.swap elemRep elemRep (CxxElemsAt elemSize elemRep base)
        (fun y' x' => (xs.set j y').set i x')
        (base + BitVec.ofNat 64 (elemSize * j)) (xs[j]'hj)
        (base + BitVec.ofNat 64 (elemSize * i)) (xs[i]'hi))
    have hcomm : (fun x' y' => (xs.set j y').set i x') = (fun x' y' => (xs.set i x').set j y') := by
      funext x' y'
      exact List.set_comm y' x' (Ne.symm hne)
    simpa only [hcomm] using hswap

/-! ## 3. Higher-Order C++ Template Callback Contracts -/

/-- Higher-order AAPCS64 contract for a C++ destructor `T::~T()` at `dtorAddr` (`x0 = this`),
    consuming `elemRep p x ∗ pool` and releasing storage into `ptsToUninit p elemSize ∗ pool`. -/
structure CxxDtorContract {T : Type}
    (onExit : ProcessOutcome → Prop) (ctx : SepProp) (dtorAddr : BitVec 64)
    (elemRep : BitVec 64 → T → SepProp) (elemSize : Nat)
    (pool : SepProp := emp) (stackNeed : Nat := 0) : Prop where
  call_ok : ∀ (p : BitVec 64) (x : T),
    AbiCallOk onExit dtorAddr ctx
      { stackNeed := stackNeed
        pre := fun rb => ⌜rb.x0 = p⌝ ∗ elemRep p x ∗ pool
        post := fun _ _ => ptsToUninit p elemSize ∗ pool }

/-- Frame an additional spatial resource `extra` onto a `CxxDtorContract`'s `pool`. -/
theorem CxxDtorContract.frame_pool {T : Type}
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} {dtorAddr : BitVec 64}
    {elemRep : BitVec 64 → T → SepProp} {elemSize : Nat}
    {pool : SepProp} {stackNeed : Nat}
    (h : CxxDtorContract onExit ctx dtorAddr elemRep elemSize pool stackNeed) (extra : SepProp) :
    CxxDtorContract onExit ctx dtorAddr elemRep elemSize (pool ∗ extra) stackNeed where
  call_ok p x := by
    have hf := AbiCallOk.frame extra (h.call_ok p x)
    refine AbiCallOk.conseq (hneed := Nat.le_refl stackNeed) ?_ ?_ hf
    · intro rb; dsimp only [AbiSpec.frame]; sep_perm
    · intro rb rb'; dsimp only [AbiSpec.frame]; sep_perm

/-- Higher-order AAPCS64 contract for a C++ comparator `bool cmp(const T&, const T&)` at `cmpAddr`
    (`x0 = &a`, `x1 = &b`, returning `1#8` / `0#8` in `w0`), preserving both element views. -/
structure CxxCompareContract {T : Type}
    (onExit : ProcessOutcome → Prop) (ctx : SepProp) (cmpAddr : BitVec 64)
    (elemRep : BitVec 64 → T → SepProp) (lt : T → T → Bool)
    (stackNeed : Nat := 0) : Prop where
  call_ok : ∀ (p₁ p₂ : BitVec 64) (x₁ x₂ : T),
    AbiCallOk onExit cmpAddr ctx
      { stackNeed := stackNeed
        pre := fun rb => ⌜rb.x0 = p₁ ∧ rb.x1 = p₂⌝ ∗ elemRep p₁ x₁ ∗ elemRep p₂ x₂
        post := fun _ rb' =>
          ⌜rb'.x0.truncate 8 = (if lt x₁ x₂ then 1#8 else 0#8)⌝ ∗
          elemRep p₁ x₁ ∗ elemRep p₂ x₂ }

/-- Higher-order AAPCS64 contract for C++ `bool operator==(const T&, const T&)` at `eqAddr`
    (`x0 = &a`, `x1 = &b`, returning `1#8` / `0#8` in `w0`), preserving both element views. -/
structure CxxEqContract {T : Type}
    (onExit : ProcessOutcome → Prop) (ctx : SepProp) (eqAddr : BitVec 64)
    (elemRep : BitVec 64 → T → SepProp) (eq : T → T → Bool)
    (stackNeed : Nat := 0) : Prop where
  call_ok : ∀ (p₁ p₂ : BitVec 64) (x₁ x₂ : T),
    AbiCallOk onExit eqAddr ctx
      { stackNeed := stackNeed
        pre := fun rb => ⌜rb.x0 = p₁ ∧ rb.x1 = p₂⌝ ∗ elemRep p₁ x₁ ∗ elemRep p₂ x₂
        post := fun _ rb' =>
          ⌜rb'.x0.truncate 8 = (if eq x₁ x₂ then 1#8 else 0#8)⌝ ∗
          elemRep p₁ x₁ ∗ elemRep p₂ x₂ }

/-- Higher-order AAPCS64 contract for C++ `size_t hash(const T&)` (`std::hash<T>`) at `hashAddr`
    (`x0 = &x → x0 = hashFn x`), preserving `elemRep p x`. -/
structure CxxHashContract {T : Type}
    (onExit : ProcessOutcome → Prop) (ctx : SepProp) (hashAddr : BitVec 64)
    (elemRep : BitVec 64 → T → SepProp) (hashFn : T → BitVec 64)
    (stackNeed : Nat := 0) : Prop where
  call_ok : ∀ (p : BitVec 64) (x : T),
    AbiCallOk onExit hashAddr ctx
      { stackNeed := stackNeed
        pre := fun rb => ⌜rb.x0 = p⌝ ∗ elemRep p x
        post := fun _ rb' => ⌜rb'.x0 = hashFn x⌝ ∗ elemRep p x }

/-! ## 4. Parametric LLVM `libc++` Container Representations -/

/-- LLVM `libc++` `std::span<T>` (16 bytes: `{ T* data; size_t size; }`) at `spanPtr`. -/
@[expose] def CxxSpanAt {T : Type} (elemSize : Nat)
    (elemRep : BitVec 64 → T → SepProp) (spanPtr dataPtr : BitVec 64)
    (xs : List T) (dq : Dfrac := .full) : SepProp :=
  ⌜spanPtr ≠ 0#64 ∧ spanPtr.toNat % 8 = 0 ∧ spanPtr.toNat + 16 ≤ 2 ^ 64 ∧
    dataPtr.toNat + elemSize * xs.length < 2 ^ 63⌝ ∗
  ptsToU64 spanPtr dq dataPtr ∗
  ptsToU64 (spanPtr + 8#64) dq (BitVec.ofNat 64 xs.length) ∗
  CxxElemsAt elemSize elemRep dataPtr xs

/-- LLVM `libc++` `std::string_view` (16 bytes: `{ const char* __data_; size_t __size_; }`). -/
@[expose] def CxxStringViewAt (svPtr dataPtr : BitVec 64)
    (bs : List (BitVec 8)) (dqHdr : Dfrac := .full) (dqData : Dfrac := .discarded) : SepProp :=
  CxxSpanAt 1 (fun p b => ptsToU8 p dqData b) svPtr dataPtr bs dqHdr

/-- Expose header fields and backing `CxxElemsAt` of a `CxxSpanAt`. -/
theorem CxxSpanAt.data_size {T : Type} {elemSize : Nat}
    {elemRep : BitVec 64 → T → SepProp} {spanPtr dataPtr : BitVec 64}
    {xs : List T} {dq : Dfrac} :
    CxxSpanAt elemSize elemRep spanPtr dataPtr xs dq ⊢
      ⌜spanPtr ≠ 0#64 ∧ spanPtr.toNat % 8 = 0 ∧ spanPtr.toNat + 16 ≤ 2 ^ 64 ∧
        dataPtr.toNat + elemSize * xs.length < 2 ^ 63⌝ ∗
      ptsToU64 spanPtr dq dataPtr ∗
      ptsToU64 (spanPtr + 8#64) dq (BitVec.ofNat 64 xs.length) ∗
      CxxElemsAt elemSize elemRep dataPtr xs := Entails.rfl

/-- Bridge `CxxStringViewAt` to a contiguous byte slice `ptsTo dataPtr dqData bs`. -/
theorem cxxStringViewAt_to_ptsTo {svPtr dataPtr : BitVec 64} {bs : List (BitVec 8)}
    {dqHdr dqData : Dfrac} :
    CxxStringViewAt svPtr dataPtr bs dqHdr dqData ⊢
      ⌜dataPtr.toNat + bs.length < 2 ^ 63⌝ ∗
      ptsToU64 svPtr dqHdr dataPtr ∗
      ptsToU64 (svPtr + 8#64) dqHdr (BitVec.ofNat 64 bs.length) ∗
      ptsTo dataPtr dqData bs := by
  unfold CxxStringViewAt CxxSpanAt
  refine pure_sepConj_elim_left fun ⟨_, _, _, hbnd⟩ => ?_
  rw [cxxElemsAt_flatBytes_eq_ptsTo dqData dataPtr bs (by omega)]
  exact pure_sepConj_intro_left (by omega) Entails.rfl

/-- Focus element `i < xs.length` of `CxxSpanAt` as a `CxxFocus`. -/
theorem CxxSpanAt.lookup_acc {T : Type} {elemSize : Nat}
    {elemRep : BitVec 64 → T → SepProp} {spanPtr dataPtr : BitVec 64}
    {xs : List T} {dq : Dfrac} (i : Nat) (hi : i < xs.length) :
    CxxSpanAt elemSize elemRep spanPtr dataPtr xs dq ⊢
      CxxFocus elemRep (fun ys => CxxSpanAt elemSize elemRep spanPtr dataPtr ys dq)
        (xs.set i) (dataPtr + BitVec.ofNat 64 (elemSize * i)) (xs[i]'hi) := by
  unfold CxxSpanAt
  refine pure_sepConj_elim_left fun hpure => ?_
  let Welem : SepProp :=
    ∀ₛ y, elemRep (dataPtr + BitVec.ofNat 64 (elemSize * i)) y -∗
      CxxElemsAt elemSize elemRep dataPtr (xs.set i y)
  refine CxxFocus.intro
    (R := Welem ∗ ptsToU64 spanPtr dq dataPtr ∗
      ptsToU64 (spanPtr + 8#64) dq (BitVec.ofNat 64 xs.length)) ?_ ?_
  · refine Entails.trans (by sep_perm :
      (ptsToU64 spanPtr dq dataPtr ∗ ptsToU64 (spanPtr + 8#64) dq (BitVec.ofNat 64 xs.length) ∗
        CxxElemsAt elemSize elemRep dataPtr xs) ⊢
      CxxElemsAt elemSize elemRep dataPtr xs ∗
        (ptsToU64 spanPtr dq dataPtr ∗ ptsToU64 (spanPtr + 8#64) dq (BitVec.ofNat 64 xs.length))) ?_
    refine Entails.trans
      (sepConj_mono_left _ (cxxElemsAt_lookup_acc elemSize elemRep dataPtr xs i hi)) ?_
    unfold CxxFocus; sep_perm
  · intro x'
    simp only [List.length_set]
    refine pure_sepConj_intro_left hpure ?_
    refine Entails.trans (by sep_perm :
      ((Welem ∗ ptsToU64 spanPtr dq dataPtr ∗
          ptsToU64 (spanPtr + 8#64) dq (BitVec.ofNat 64 xs.length)) ∗
        elemRep (dataPtr + BitVec.ofNat 64 (elemSize * i)) x') ⊢
      (elemRep (dataPtr + BitVec.ofNat 64 (elemSize * i)) x' ∗ Welem) ∗
        (ptsToU64 spanPtr dq dataPtr ∗ ptsToU64 (spanPtr + 8#64) dq (BitVec.ofNat 64 xs.length))) ?_
    refine Entails.trans
      (sepConj_mono_left _
        (CxxFocus.close elemRep (CxxElemsAt elemSize elemRep dataPtr) (xs.set i)
          (dataPtr + BitVec.ofNat 64 (elemSize * i)) x')) ?_
    sep_perm

/-- Borrow a subspan `[offset, offset + count)` out of `CxxSpanAt`, returning a closing wand that
    accepts any updated subspan of equal length `count`. -/
theorem CxxSpanAt.subspan {T : Type} {elemSize : Nat}
    {elemRep : BitVec 64 → T → SepProp} {spanPtr dataPtr : BitVec 64}
    {xs : List T} {dq : Dfrac} {offset count : Nat}
    (hsub : offset + count ≤ xs.length) :
    CxxSpanAt elemSize elemRep spanPtr dataPtr xs dq ⊢
      CxxElemsAt elemSize elemRep
        (dataPtr + BitVec.ofNat 64 (elemSize * offset)) ((xs.drop offset).take count) ∗
      (∀ₛ ys, ⌜ys.length = count⌝ -∗
        CxxElemsAt elemSize elemRep (dataPtr + BitVec.ofNat 64 (elemSize * offset)) ys -∗
        CxxSpanAt elemSize elemRep spanPtr dataPtr
          (xs.take offset ++ ys ++ xs.drop (offset + count)) dq) := by
  unfold CxxSpanAt
  refine pure_sepConj_elim_left fun hpure => ?_
  have hoff : offset ≤ xs.length := by omega
  have hdecomp : xs = xs.take offset ++ (xs.drop offset).take count ++ xs.drop (offset + count) := by
    have h2 : xs.drop offset = (xs.drop offset).take count ++ xs.drop (offset + count) := by
      rw [← List.drop_drop, List.take_append_drop]
    calc
      xs = xs.take offset ++ xs.drop offset := (List.take_append_drop offset xs).symm
      _ = xs.take offset ++ ((xs.drop offset).take count ++ xs.drop (offset + count)) := by rw [← h2]
      _ = _ := by simp [List.append_assoc]
  have hlen1 : (xs.take offset).length = offset := by rw [List.length_take, Nat.min_eq_left hoff]
  have hlen2 : ((xs.drop offset).take count).length = count := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  have helems := congrArg (CxxElemsAt elemSize elemRep dataPtr) hdecomp
  rw [cxxElemsAt_append, cxxElemsAt_append, hlen1, List.length_append, hlen1, hlen2] at helems
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (Entails.of_eq helems))) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ CxxElemsAt elemSize elemRep (dataPtr + BitVec.ofNat 64 (elemSize * offset))
          ((xs.drop offset).take count) ∗
        (ptsToU64 spanPtr dq dataPtr ∗
          ptsToU64 (spanPtr + 8#64) dq (BitVec.ofNat 64 xs.length) ∗
          CxxElemsAt elemSize elemRep dataPtr (xs.take offset) ∗
          CxxElemsAt elemSize elemRep (dataPtr + BitVec.ofNat 64 (elemSize * (offset + count)))
            (xs.drop (offset + count)))) ?_
  refine sepConj_mono_right _ (sepForall_intro fun ys =>
    sepImp_intro (pure_sepConj_elim_right fun hys => sepImp_intro ?_))
  have htot : (xs.take offset ++ ys ++ xs.drop (offset + count)).length = xs.length := by
    simp only [List.length_append, hlen1, hys, List.length_drop]; omega
  rw [htot, cxxElemsAt_append, cxxElemsAt_append, hlen1, List.length_append, hlen1, hys]
  exact pure_sepConj_intro_left hpure (by sep_perm)

/-- Heap-buffer ownership for LLVM `libc++` `std::__1::vector<T>`: empty (`cap = 0`, `bufPtr = 0`)
    or owning `CxxElemsAt` prefix + uninitialized spare tail + allocator `block`. -/
@[expose] def CxxVecBufOwn {T : Type} (block : BitVec 64 → Nat → SepProp)
    (elemSize : Nat) (elemRep : BitVec 64 → T → SepProp)
    (cap : Nat) (bufPtr : BitVec 64) (xs : List T) : SepProp :=
  if cap = 0 then
    ⌜xs = [] ∧ bufPtr = 0#64⌝
  else
    ⌜xs.length ≤ cap ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + elemSize * cap < 2 ^ 63⌝ ∗
    CxxElemsAt elemSize elemRep bufPtr xs ∗
    ptsToUninit (bufPtr + BitVec.ofNat 64 (elemSize * xs.length))
      (elemSize * (cap - xs.length)) ∗
    block bufPtr (elemSize * cap)

/-- LLVM `libc++` 24-byte `std::__1::vector<T>` (`{ T* __begin_; T* __end_; T* __cap_; }`)
    at `vecPtr` with exposed capacity `cap` and buffer pointer `bufPtr`. -/
@[expose] def CxxVecAtPtr {T : Type} (block : BitVec 64 → Nat → SepProp)
    (elemSize : Nat) (elemRep : BitVec 64 → T → SepProp)
    (vecPtr : BitVec 64) (cap : Nat) (bufPtr : BitVec 64) (xs : List T) : SepProp :=
  ⌜vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
  ptsToU64 vecPtr .full bufPtr ∗
  ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 (elemSize * xs.length)) ∗
  ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 (elemSize * cap)) ∗
  CxxVecBufOwn block elemSize elemRep cap bufPtr xs

/-- Existential-`(cap, bufPtr)` LLVM `libc++` 24-byte `std::__1::vector<T>` at `vecPtr`. -/
@[expose] def CxxVecAt {T : Type} (block : BitVec 64 → Nat → SepProp)
    (elemSize : Nat) (elemRep : BitVec 64 → T → SepProp)
    (vecPtr : BitVec 64) (xs : List T) : SepProp :=
  ∃ₛ (cap : Nat) (bufPtr : BitVec 64),
    CxxVecAtPtr block elemSize elemRep vecPtr cap bufPtr xs

/-- Default-constructed empty `std::vector<T>` (`__begin_ = __end_ = __cap_ = nullptr`). -/
theorem cxxVecAt_empty {T : Type} {block : BitVec 64 → Nat → SepProp}
    {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp} {vecPtr : BitVec 64}
    (hne : vecPtr ≠ 0#64) (hal : vecPtr.toNat % 8 = 0) (hbnd : vecPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 vecPtr .full 0#64 ∗
      ptsToU64 (vecPtr + 8#64) .full 0#64 ∗
      ptsToU64 (vecPtr + 16#64) .full 0#64) ⊢
      CxxVecAt block elemSize elemRep vecPtr [] := by
  refine Entails.trans ?_
    (sepExists_intro (fun c => ∃ₛ b, CxxVecAtPtr block elemSize elemRep vecPtr c b []) 0)
  refine Entails.trans ?_
    (sepExists_intro (fun b => CxxVecAtPtr block elemSize elemRep vecPtr 0 b []) 0#64)
  unfold CxxVecAtPtr CxxVecBufOwn
  simp only [↓reduceIte, List.length_nil, Nat.mul_zero, BitVec.add_zero, true_and,
    pure_true, sepConj_emp]
  exact pure_sepConj_intro_left ⟨hne, hal, hbnd⟩ Entails.rfl

/-- Focus element `i < xs.length` of `CxxVecAtPtr` as a `CxxFocus`. -/
theorem cxxVecAtPtr_lookup_acc {T : Type} {block : BitVec 64 → Nat → SepProp}
    {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {vecPtr bufPtr : BitVec 64} {cap : Nat} {xs : List T}
    (i : Nat) (hi : i < xs.length) :
    CxxVecAtPtr block elemSize elemRep vecPtr cap bufPtr xs ⊢
      CxxFocus elemRep (CxxVecAtPtr block elemSize elemRep vecPtr cap bufPtr)
        (xs.set i) (bufPtr + BitVec.ofNat 64 (elemSize * i)) (xs[i]'hi) := by
  unfold CxxVecAtPtr CxxVecBufOwn
  refine pure_sepConj_elim_left fun hvec => ?_
  by_cases hcap : cap = 0
  · subst hcap; simp only [↓reduceIte]
    refine entails_pure_elim_last4 fun ⟨hxs, _⟩ => ?_
    subst hxs; cases hi
  · simp only [hcap, ↓reduceIte]
    refine entails_pure_elim_mid4 fun hbuf => ?_
    let Welem : SepProp :=
      ∀ₛ y, elemRep (bufPtr + BitVec.ofNat 64 (elemSize * i)) y -∗
        CxxElemsAt elemSize elemRep bufPtr (xs.set i y)
    refine CxxFocus.intro
      (R := Welem ∗
        ptsToU64 vecPtr .full bufPtr ∗
        ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 (elemSize * xs.length)) ∗
        ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 (elemSize * cap)) ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (elemSize * xs.length)) (elemSize * (cap - xs.length)) ∗
        block bufPtr (elemSize * cap)) ?_ ?_
    · refine Entails.trans (by sep_perm :
        _ ⊢ CxxElemsAt elemSize elemRep bufPtr xs ∗
          (ptsToU64 vecPtr .full bufPtr ∗
            ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 (elemSize * xs.length)) ∗
            ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 (elemSize * cap)) ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (elemSize * xs.length)) (elemSize * (cap - xs.length)) ∗
            block bufPtr (elemSize * cap))) ?_
      refine Entails.trans
        (sepConj_mono_left _ (cxxElemsAt_lookup_acc elemSize elemRep bufPtr xs i hi)) ?_
      unfold CxxFocus; sep_perm
    · intro x'
      simp only [List.length_set]
      refine pure_sepConj_intro_left hvec ?_
      refine Entails.trans (by sep_perm :
        _ ⊢ (elemRep (bufPtr + BitVec.ofNat 64 (elemSize * i)) x' ∗ Welem) ∗
          (ptsToU64 vecPtr .full bufPtr ∗
            ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 (elemSize * xs.length)) ∗
            ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 (elemSize * cap)) ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (elemSize * xs.length)) (elemSize * (cap - xs.length)) ∗
            block bufPtr (elemSize * cap))) ?_
      refine Entails.trans
        (sepConj_mono_left _
          (CxxFocus.close elemRep (CxxElemsAt elemSize elemRep bufPtr) (xs.set i)
            (bufPtr + BitVec.ofNat 64 (elemSize * i)) x')) ?_
      exact Entails.trans (pure_sepConj_intro_left hbuf Entails.rfl) (by sep_perm)

/-- Focus element `i < xs.length` of existential `CxxVecAt` as a `CxxFocus`. -/
theorem cxxVecAt_lookup_acc {T : Type} {block : BitVec 64 → Nat → SepProp}
    {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {vecPtr : BitVec 64} {xs : List T} (i : Nat) (hi : i < xs.length) :
    CxxVecAt block elemSize elemRep vecPtr xs ⊢
      ∃ₛ (bufPtr : BitVec 64),
        CxxFocus elemRep (CxxVecAt block elemSize elemRep vecPtr)
          (xs.set i) (bufPtr + BitVec.ofNat 64 (elemSize * i)) (xs[i]'hi) := by
  unfold CxxVecAt
  refine sepExists_elim fun cap => sepExists_elim fun bufPtr => ?_
  refine Entails.trans (cxxVecAtPtr_lookup_acc i hi) ?_
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine CxxFocus.mono_container (fun ys => ?_)
  exact Entails.trans
    (sepExists_intro (fun b => CxxVecAtPtr block elemSize elemRep vecPtr cap b ys) bufPtr)
    (sepExists_intro (fun c => ∃ₛ b, CxxVecAtPtr block elemSize elemRep vecPtr c b ys) cap)

/-- Fast-path `std::vector<T>::push_back` when `xs.length < cap`: exposes `__end_` and the spare
    uninitialized slot at `bufPtr + elemSize * xs.length` together with a closing wand for any `x`. -/
theorem cxxVecAt_push_back_spare {T : Type} {block : BitVec 64 → Nat → SepProp}
    {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {vecPtr bufPtr : BitVec 64} {cap : Nat} {xs : List T}
    (hlt : xs.length < cap) :
    CxxVecAtPtr block elemSize elemRep vecPtr cap bufPtr xs ⊢
      ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 (elemSize * xs.length)) ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (elemSize * xs.length)) elemSize ∗
      (∀ₛ x,
        (ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 (elemSize * (xs.length + 1))) ∗
         elemRep (bufPtr + BitVec.ofNat 64 (elemSize * xs.length)) x) -∗
        CxxVecAtPtr block elemSize elemRep vecPtr cap bufPtr (xs ++ [x])) := by
  have hcap_ne : cap ≠ 0 := by omega
  unfold CxxVecAtPtr CxxVecBufOwn
  simp only [hcap_ne, ↓reduceIte]
  refine pure_sepConj_elim_left fun hvec => entails_pure_elim_mid4 fun hbuf => ?_
  have hsub : elemSize * (cap - xs.length) = elemSize + elemSize * (cap - (xs.length + 1)) := by
    have : cap - xs.length = 1 + (cap - (xs.length + 1)) := by omega
    rw [this, Nat.mul_add, Nat.mul_one]
  have hle264 : elemSize + elemSize * (cap - (xs.length + 1)) ≤ 2 ^ 64 := by
    have : elemSize * (cap - xs.length) ≤ elemSize * cap := Nat.mul_le_mul_left _ (by omega)
    omega
  rw [hsub, ptsToUninit_add hle264, bv64_add_stride_succ]
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 (elemSize * xs.length)) ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (elemSize * xs.length)) elemSize ∗
      (ptsToU64 vecPtr .full bufPtr ∗
        ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 (elemSize * cap)) ∗
        CxxElemsAt elemSize elemRep bufPtr xs ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (elemSize * (xs.length + 1)))
          (elemSize * (cap - (xs.length + 1))) ∗
        block bufPtr (elemSize * cap))) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepForall_intro fun x => sepImp_intro ?_))
  simp only [List.length_append, List.length_singleton]
  rw [cxxElemsAt_snoc]
  refine pure_sepConj_intro_left hvec ?_
  exact Entails.trans
    (pure_sepConj_intro_left (⟨by omega, hbuf.2.1, hbuf.2.2⟩ :
      xs.length + 1 ≤ cap ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + elemSize * cap < 2 ^ 63) Entails.rfl)
    (by sep_perm)

/-- `std::vector<T>::pop_back`: exposes `__end_` and the last element `x` at
    `bufPtr + elemSize * xs.length` alongside a closing wand restoring `CxxVecAtPtr ... xs`. -/
theorem cxxVecAt_pop_back {T : Type} {block : BitVec 64 → Nat → SepProp}
    {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {vecPtr bufPtr : BitVec 64} {cap : Nat} {xs : List T} {x : T} :
    CxxVecAtPtr block elemSize elemRep vecPtr cap bufPtr (xs ++ [x]) ⊢
      ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 (elemSize * (xs.length + 1))) ∗
      elemRep (bufPtr + BitVec.ofNat 64 (elemSize * xs.length)) x ∗
      ((ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 (elemSize * xs.length)) ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (elemSize * xs.length)) elemSize) -∗
       CxxVecAtPtr block elemSize elemRep vecPtr cap bufPtr xs) := by
  unfold CxxVecAtPtr CxxVecBufOwn
  refine pure_sepConj_elim_left fun hvec => ?_
  by_cases hcap : cap = 0
  · subst hcap; simp only [↓reduceIte]
    refine entails_pure_elim_last4 fun ⟨hxs, _⟩ => ?_
    simp at hxs
  · simp only [hcap, ↓reduceIte, List.length_append, List.length_singleton]
    refine entails_pure_elim_mid4 fun hbuf => ?_
    rw [cxxElemsAt_snoc]
    refine Entails.trans (by sep_perm :
      _ ⊢ ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 (elemSize * (xs.length + 1))) ∗
        elemRep (bufPtr + BitVec.ofNat 64 (elemSize * xs.length)) x ∗
        (ptsToU64 vecPtr .full bufPtr ∗
          ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 (elemSize * cap)) ∗
          CxxElemsAt elemSize elemRep bufPtr xs ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (elemSize * (xs.length + 1)))
            (elemSize * (cap - (xs.length + 1))) ∗
          block bufPtr (elemSize * cap))) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
    have hsub : elemSize * (cap - xs.length) = elemSize + elemSize * (cap - (xs.length + 1)) := by
      have : cap - xs.length = 1 + (cap - (xs.length + 1)) := by omega
      rw [this, Nat.mul_add, Nat.mul_one]
    have hle264 : elemSize + elemSize * (cap - (xs.length + 1)) ≤ 2 ^ 64 := by
      have : elemSize * (cap - xs.length) ≤ elemSize * cap := Nat.mul_le_mul_left _ (by omega)
      omega
    rw [hsub, ptsToUninit_add hle264, bv64_add_stride_succ]
    refine pure_sepConj_intro_left hvec ?_
    exact Entails.trans
      (pure_sepConj_intro_left (⟨by omega, hbuf.2.1, hbuf.2.2⟩ :
        xs.length ≤ cap ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + elemSize * cap < 2 ^ 63) Entails.rfl)
      (by sep_perm)

/-- Borrow a `std::vector<T>` as a `std::span<T>` backed by a 16-byte span header at `spanPtr`,
    returning a closing wand that restores `CxxVecAtPtr` for any length-preserving mutation `ys`. -/
theorem cxxVecAt_to_span {T : Type} {block : BitVec 64 → Nat → SepProp}
    {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {vecPtr spanPtr bufPtr : BitVec 64} {cap : Nat} {xs : List T}
    (hne : spanPtr ≠ 0#64) (hal : spanPtr.toNat % 8 = 0) (hbnd : spanPtr.toNat + 16 ≤ 2 ^ 64) :
    (CxxVecAtPtr block elemSize elemRep vecPtr cap bufPtr xs ∗
      ptsToU64 spanPtr .full bufPtr ∗
      ptsToU64 (spanPtr + 8#64) .full (BitVec.ofNat 64 xs.length)) ⊢
      CxxSpanAt elemSize elemRep spanPtr bufPtr xs .full ∗
      (∀ₛ ys, ⌜ys.length = xs.length⌝ -∗
        CxxSpanAt elemSize elemRep spanPtr bufPtr ys .full -∗
        (CxxVecAtPtr block elemSize elemRep vecPtr cap bufPtr ys ∗
          ptsToU64 spanPtr .full bufPtr ∗
          ptsToU64 (spanPtr + 8#64) .full (BitVec.ofNat 64 xs.length))) := by
  unfold CxxVecAtPtr CxxVecBufOwn CxxSpanAt
  simp only [sepConj_assoc]
  refine pure_sepConj_elim_left fun hvec => ?_
  by_cases hcap : cap = 0
  · subst hcap; simp only [↓reduceIte]
    refine entails_pure_elim_mid4 fun ⟨hxs, hbuf⟩ => ?_
    subst hxs; subst hbuf
    simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero, CxxElemsAt]
    refine pure_sepConj_intro_left ⟨hne, hal, hbnd, by decide⟩ ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ ptsToU64 spanPtr .full 0#64 ∗ ptsToU64 (spanPtr + 8#64) .full 0#64 ∗ emp ∗
        (ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full 0#64 ∗
          ptsToU64 (vecPtr + 16#64) .full 0#64)) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine sepForall_intro fun ys => sepImp_intro (pure_sepConj_elim_right fun hys => sepImp_intro ?_)
    have hnil : ys = [] := List.eq_nil_of_length_eq_zero hys
    subst hnil
    simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero, CxxElemsAt, sepConj_emp,
      true_and, pure_true, sepConj_assoc]
    refine entails_pure_elim_mid4 fun _ => ?_
    exact Entails.trans (pure_sepConj_intro_left hvec Entails.rfl) (by sep_perm)
  · simp only [hcap, ↓reduceIte, sepConj_assoc]
    refine entails_pure_elim_mid4 fun hbuf => ?_
    have hsbnd : bufPtr.toNat + elemSize * xs.length < 2 ^ 63 := by
      have : elemSize * xs.length ≤ elemSize * cap := Nat.mul_le_mul_left _ hbuf.1
      omega
    refine pure_sepConj_intro_left ⟨hne, hal, hbnd, hsbnd⟩ ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ ptsToU64 spanPtr .full bufPtr ∗
        ptsToU64 (spanPtr + 8#64) .full (BitVec.ofNat 64 xs.length) ∗
        CxxElemsAt elemSize elemRep bufPtr xs ∗
        (ptsToU64 vecPtr .full bufPtr ∗
          ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 (elemSize * xs.length)) ∗
          ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 (elemSize * cap)) ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (elemSize * xs.length)) (elemSize * (cap - xs.length)) ∗
          block bufPtr (elemSize * cap))) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine sepForall_intro fun ys => sepImp_intro (pure_sepConj_elim_right fun hys => sepImp_intro ?_)
    rw [hys]
    refine entails_pure_elim_mid fun _ => ?_
    refine Entails.trans (pure_sepConj_intro_left hvec Entails.rfl) ?_
    exact Entails.trans (pure_sepConj_intro_left hbuf Entails.rfl) (by sep_perm)

/-- LLVM `libc++` `std::unique_ptr<T>` (8 bytes, default deleter via EBO): null (`none`) or owning
    a heap object `elemRep p x ∗ block p elemSize` (`some x`). -/
@[expose] def CxxUniquePtrAt {T : Type} (block : BitVec 64 → Nat → SepProp)
    (elemSize : Nat) (elemRep : BitVec 64 → T → SepProp)
    (selfPtr : BitVec 64) : Option T → SepProp
  | none =>
      ⌜selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 8 ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full 0#64
  | some x =>
      ∃ₛ (p : BitVec 64),
        ⌜selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 8 ≤ 2 ^ 64 ∧
          p ≠ 0#64 ∧ p.toNat + elemSize < 2 ^ 63⌝ ∗
        ptsToU64 selfPtr .full p ∗
        elemRep p x ∗
        block p elemSize

/-- Mutable dereference (`*u`) focus for a non-null `CxxUniquePtrAt`. -/
theorem CxxUniquePtrAt.lookup_acc {T : Type} {block : BitVec 64 → Nat → SepProp}
    {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {selfPtr : BitVec 64} {x : T} :
    CxxUniquePtrAt block elemSize elemRep selfPtr (some x) ⊢
      ∃ₛ (p : BitVec 64),
        CxxFocus elemRep (fun y => CxxUniquePtrAt block elemSize elemRep selfPtr (some y))
          id p x := by
  unfold CxxUniquePtrAt
  refine sepExists_elim fun p => Entails.trans ?_ (sepExists_intro _ p)
  refine pure_sepConj_elim_left fun hpure => ?_
  refine CxxFocus.intro (R := ptsToU64 selfPtr .full p ∗ block p elemSize) (by sep_perm) fun y => ?_
  dsimp only [id, CxxUniquePtrAt]
  refine Entails.trans ?_ (sepExists_intro _ p)
  exact pure_sepConj_intro_left hpure (by sep_perm)

/-- LLVM `libc++` `std::__1::__shared_weak_count` control block (24 bytes:
    `{ vptr; int64 __shared_owners_; int64 __shared_weak_owners_; }`), reusing `CxxVtableAt`. -/
@[expose] def CxxSharedWeakCountAt (cntrlPtr vtablePtr : BitVec 64)
    (vtableSlots : List (BitVec 64))
    (sharedOwners sharedWeakOwners : BitVec 64)
    (dq : Dfrac := .full) : SepProp :=
  ⌜cntrlPtr ≠ 0#64 ∧ cntrlPtr.toNat % 8 = 0 ∧ cntrlPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
  ptsToU64 cntrlPtr dq vtablePtr ∗
  ptsToU64 (cntrlPtr + 8#64) dq sharedOwners ∗
  ptsToU64 (cntrlPtr + 16#64) dq sharedWeakOwners ∗
  CxxVtableAt vtablePtr .discarded vtableSlots

/-- LLVM `libc++` `std::__1::shared_ptr<T>` (16 bytes: `{ T* __ptr_; __shared_weak_count* __cntrl_; }`)
    carrying a parametric control-block ownership predicate `cntrlRep cntrlPtr` (typically wrapping
    `CxxSharedWeakCountAt`). -/
@[expose] def CxxSharedPtrAt {T : Type} (elemRep : BitVec 64 → T → SepProp)
    (cntrlRep : BitVec 64 → SepProp)
    (selfPtr valPtr cntrlPtr : BitVec 64) (x : T) (dq : Dfrac := .full) : SepProp :=
  ⌜selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
    valPtr ≠ 0#64 ∧ cntrlPtr ≠ 0#64⌝ ∗
  ptsToU64 selfPtr dq valPtr ∗
  ptsToU64 (selfPtr + 8#64) dq cntrlPtr ∗
  elemRep valPtr x ∗
  cntrlRep cntrlPtr

/-- Focus the managed value of a `CxxSharedPtrAt` as a `CxxFocus`. -/
theorem CxxSharedPtrAt.lookup_acc {T : Type}
    {elemRep : BitVec 64 → T → SepProp} {cntrlRep : BitVec 64 → SepProp}
    {selfPtr valPtr cntrlPtr : BitVec 64} {x : T} {dq : Dfrac} :
    CxxSharedPtrAt elemRep cntrlRep selfPtr valPtr cntrlPtr x dq ⊢
      CxxFocus elemRep (fun y => CxxSharedPtrAt elemRep cntrlRep selfPtr valPtr cntrlPtr y dq)
        id valPtr x := by
  unfold CxxSharedPtrAt
  refine pure_sepConj_elim_left fun hpure => ?_
  refine CxxFocus.intro
    (R := ptsToU64 selfPtr dq valPtr ∗ ptsToU64 (selfPtr + 8#64) dq cntrlPtr ∗ cntrlRep cntrlPtr)
    (by sep_perm) (fun y => pure_sepConj_intro_left hpure (by sep_perm))

/-! ## 5. Pointer-Range Iterator Cursors & Generic Loop Rules -/

/-- Pointer-range contiguous iterator cursor `[cur, last)` owning `rem` via `CxxElemsAt`. -/
@[expose] def CxxPtrIterAt {T : Type} (elemSize : Nat)
    (elemRep : BitVec 64 → T → SepProp) (cur last : BitVec 64) (rem : List T) : SepProp :=
  ⌜last = cur + BitVec.ofNat 64 (elemSize * rem.length) ∧
    cur.toNat + elemSize * rem.length < 2 ^ 63⌝ ∗
  CxxElemsAt elemSize elemRep cur rem

theorem CxxPtrIterAt.of_elems {T : Type} {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {cur last : BitVec 64} {rem : List T}
    (hlast : last = cur + BitVec.ofNat 64 (elemSize * rem.length))
    (hbnd : cur.toNat + elemSize * rem.length < 2 ^ 63) :
    CxxElemsAt elemSize elemRep cur rem ⊢ CxxPtrIterAt elemSize elemRep cur last rem :=
  pure_sepConj_intro_left ⟨hlast, hbnd⟩ Entails.rfl

theorem CxxPtrIterAt.to_elems {T : Type} {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {cur last : BitVec 64} {rem : List T} :
    CxxPtrIterAt elemSize elemRep cur last rem ⊢ CxxElemsAt elemSize elemRep cur rem :=
  sepConj_elim_right _ _

/-- For positive element size (`0 < elemSize`), `[cur, last)` is empty iff `cur = last`. -/
theorem CxxPtrIterAt.nil_iff_eq {T : Type} {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {cur last : BitVec 64} {rem : List T} (helem : 0 < elemSize) :
    CxxPtrIterAt elemSize elemRep cur last rem ⊢ ⌜rem = [] ↔ cur = last⌝ := by
  unfold CxxPtrIterAt
  refine pure_sepConj_elim_left fun ⟨hlast, hbnd⟩ => pure_intro ?_
  subst hlast
  rw [bv64_eq_add_ofNat_iff_zero (by omega)]
  constructor
  · intro h; subst h; simp
  · intro h
    rcases Nat.mul_eq_zero.mp h with h0 | h0
    · omega
    · exact List.eq_nil_of_length_eq_zero h0

/-- Step `CxxPtrIterAt` forward (`++it`), peeling the head element at `cur`. -/
theorem CxxPtrIterAt.split_head {T : Type} {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {cur last : BitVec 64} {x : T} {rest : List T} :
    CxxPtrIterAt elemSize elemRep cur last (x :: rest) ⊢
      elemRep cur x ∗
      CxxPtrIterAt elemSize elemRep (cur + BitVec.ofNat 64 elemSize) last rest := by
  unfold CxxPtrIterAt
  refine pure_sepConj_elim_left fun ⟨hlast, hbnd⟩ => ?_
  simp only [CxxElemsAt, List.length_cons] at hlast hbnd ⊢
  have hmul : elemSize * (rest.length + 1) = elemSize + elemSize * rest.length := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
  have hcur_toNat : (cur + BitVec.ofNat 64 elemSize).toNat = cur.toNat + elemSize := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hlast' : last = (cur + BitVec.ofNat 64 elemSize) + BitVec.ofNat 64 (elemSize * rest.length) := by
    rw [bv64_add_stride_step]; exact hlast
  refine sepConj_mono_right _ (pure_sepConj_intro_left ⟨hlast', by omega⟩ Entails.rfl)

/-- Step `CxxPtrIterAt` backward (`--last`), peeling the last element at `last - elemSize`. -/
theorem CxxPtrIterAt.split_last {T : Type} {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {cur last : BitVec 64} {init : List T} {x : T} :
    CxxPtrIterAt elemSize elemRep cur last (init ++ [x]) ⊢
      CxxPtrIterAt elemSize elemRep cur (last - BitVec.ofNat 64 elemSize) init ∗
      elemRep (last - BitVec.ofNat 64 elemSize) x := by
  unfold CxxPtrIterAt
  refine pure_sepConj_elim_left fun ⟨hlast, hbnd⟩ => ?_
  simp only [List.length_append, List.length_singleton] at hlast hbnd
  have hlast' : last - BitVec.ofNat 64 elemSize = cur + BitVec.ofNat 64 (elemSize * init.length) := by
    rw [hlast, Nat.mul_add, Nat.mul_one, bv64_add_ofNat_sub_right]
  have hbnd' : cur.toNat + elemSize * init.length < 2 ^ 63 := by
    have : elemSize * init.length ≤ elemSize * (init.length + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  refine Entails.trans (Entails.of_eq (cxxElemsAt_snoc elemSize elemRep cur init x)) ?_
  refine sepConj_mono (pure_sepConj_intro_left ⟨hlast', hbnd'⟩ Entails.rfl) ?_
  rw [hlast']; exact Entails.rfl

/-- Zero-wand mutable pointer-range zipper `[base, cur)` (`done`) + `[cur, last)` (`rem`) for
    range-based `for (auto& x : vec)` loops. -/
@[expose] def CxxPtrIterMutAt {T : Type} (elemSize : Nat)
    (elemRep : BitVec 64 → T → SepProp) (base cur last : BitVec 64)
    (done rem : List T) : SepProp :=
  ⌜cur = base + BitVec.ofNat 64 (elemSize * done.length) ∧
    last = cur + BitVec.ofNat 64 (elemSize * rem.length) ∧
    base.toNat + elemSize * (done.length + rem.length) < 2 ^ 63⌝ ∗
  CxxElemsAt elemSize elemRep base done ∗
  CxxElemsAt elemSize elemRep cur rem

theorem CxxPtrIterMutAt.of_elems {T : Type} {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {base last : BitVec 64} {xs : List T}
    (hlast : last = base + BitVec.ofNat 64 (elemSize * xs.length))
    (hbnd : base.toNat + elemSize * xs.length < 2 ^ 63) :
    CxxElemsAt elemSize elemRep base xs ⊢
      CxxPtrIterMutAt elemSize elemRep base base last [] xs := by
  unfold CxxPtrIterMutAt
  simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, CxxElemsAt]
  exact pure_sepConj_intro_left ⟨by simp, hlast, hbnd⟩ (by sep_perm)

theorem CxxPtrIterMutAt.to_elems {T : Type} {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {base cur last : BitVec 64} {done rem : List T} :
    CxxPtrIterMutAt elemSize elemRep base cur last done rem ⊢
      CxxElemsAt elemSize elemRep base (done ++ rem) := by
  unfold CxxPtrIterMutAt
  refine pure_sepConj_elim_left fun ⟨hcur, _, _⟩ => ?_
  rw [cxxElemsAt_append, ← hcur]; exact Entails.rfl

theorem CxxPtrIterMutAt.finish {T : Type} {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {base cur last : BitVec 64} {done : List T} :
    CxxPtrIterMutAt elemSize elemRep base cur last done [] ⊢
      CxxElemsAt elemSize elemRep base done := by
  simpa using (CxxPtrIterMutAt.to_elems (done := done) (rem := []))

theorem CxxPtrIterMutAt.split_head {T : Type} {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {base cur last : BitVec 64} {done : List T} {x : T} {rest : List T} :
    CxxPtrIterMutAt elemSize elemRep base cur last done (x :: rest) ⊢
      ⌜cur = base + BitVec.ofNat 64 (elemSize * done.length) ∧
        last = cur + BitVec.ofNat 64 (elemSize * (rest.length + 1)) ∧
        base.toNat + elemSize * (done.length + (rest.length + 1)) < 2 ^ 63⌝ ∗
      elemRep cur x ∗
      CxxElemsAt elemSize elemRep base done ∗
      CxxElemsAt elemSize elemRep (cur + BitVec.ofNat 64 elemSize) rest := by
  unfold CxxPtrIterMutAt
  simp only [List.length_cons, CxxElemsAt]
  sep_perm

theorem CxxPtrIterMutAt.advance_head {T : Type} {elemSize : Nat}
    {elemRep : BitVec 64 → T → SepProp}
    {base cur last : BitVec 64} {done : List T} (x' : T) {rest : List T}
    (hcur : cur = base + BitVec.ofNat 64 (elemSize * done.length))
    (hlast : last = cur + BitVec.ofNat 64 (elemSize * (rest.length + 1)))
    (hbnd : base.toNat + elemSize * (done.length + (rest.length + 1)) < 2 ^ 63) :
    (elemRep cur x' ∗
      CxxElemsAt elemSize elemRep base done ∗
      CxxElemsAt elemSize elemRep (cur + BitVec.ofNat 64 elemSize) rest) ⊢
      CxxPtrIterMutAt elemSize elemRep base
        (cur + BitVec.ofNat 64 elemSize) last (done ++ [x']) rest := by
  unfold CxxPtrIterMutAt
  simp only [List.length_append, List.length_singleton]
  have hcur' : cur + BitVec.ofNat 64 elemSize = base + BitVec.ofNat 64 (elemSize * (done.length + 1)) := by
    rw [hcur, bv64_add_stride_succ]
  have hlast' : last = (cur + BitVec.ofNat 64 elemSize) + BitVec.ofNat 64 (elemSize * rest.length) := by
    rw [bv64_add_stride_step]; exact hlast
  have hbnd' : base.toNat + elemSize * (done.length + 1 + rest.length) < 2 ^ 63 := by
    have : done.length + 1 + rest.length = done.length + (rest.length + 1) := by omega
    rw [this]; exact hbnd
  rw [cxxElemsAt_snoc, ← hcur]
  exact pure_sepConj_intro_left ⟨hcur', hlast', hbnd'⟩ (by sep_perm)

private theorem reaches_bind_loop {onExit : ProcessOutcome → Prop} {loopPc : BitVec 64}
    {ctx P : SepProp} [SepPersistent ctx] {R : MachineRegs → SepProp}
    {post : BitVec 64 → SepProp}
    (h1 : Reaches onExit loopPc (ctx ∗ P)
      (fun pc' => ⌜pc' = loopPc⌝ ∗ ∃ₛ rb', regsOwn rb' ∗ R rb'))
    (h2 : ∀ rb', Reaches onExit loopPc (ctx ∗ regsOwn rb' ∗ R rb') post) :
    Reaches onExit loopPc (ctx ∗ P) post := by
  refine Reaches.dupl_pers ?_
  refine Reaches.bind (Reaches.frame_left ctx h1) (fun pc' => ?_)
  refine Reaches.conseq
    (P' := ⌜pc' = loopPc⌝ ∗ ∃ₛ rb', ctx ∗ regsOwn rb' ∗ R rb') ?_ (fun _ => Entails.rfl) ?_
  · refine Entails.trans (by sep_perm :
      (ctx ∗ ⌜pc' = loopPc⌝ ∗ ∃ₛ rb', regsOwn rb' ∗ R rb') ⊢
      ⌜pc' = loopPc⌝ ∗ (ctx ∗ ∃ₛ rb', regsOwn rb' ∗ R rb')) ?_
    rw [sepExists_sepConj_right]
    refine sepConj_mono_right _ (sepExists_mono fun rb' => by sep_perm)
  · refine Reaches.pure_left fun hpc => ?_
    subst hpc
    exact Reaches.exists_left h2

/-- Generic machine-code fold loop rule over a contiguous pointer range (`rem.foldl step acc`). -/
theorem reaches_cxx_ptr_fold {T C : Type}
    (onExit : ProcessOutcome → Prop) (loopPc : BitVec 64)
    (ctx : SepProp) [SepPersistent ctx]
    (inv : C → List T → MachineRegs → SepProp)
    (donePost : C → BitVec 64 → SepProp)
    (step : C → T → C)
    (hDone : ∀ acc rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv acc [] rb) (donePost acc))
    (hStep : ∀ acc x rest rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv acc (x :: rest) rb)
        (fun pc' => ⌜pc' = loopPc⌝ ∗ ∃ₛ rb', regsOwn rb' ∗ inv (step acc x) rest rb')) :
    ∀ (rem : List T) (acc : C) (rb : MachineRegs),
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv acc rem rb)
        (donePost (rem.foldl step acc)) := by
  intro rem
  induction rem with
  | nil => intro acc rb; exact hDone acc rb
  | cons x rest ih =>
      intro acc rb
      simpa only [List.foldl_cons] using
        reaches_bind_loop (hStep acc x rest rb) (fun rb' => ih (step acc x) rb')

/-- Generic machine-code `for_each` loop rule over a contiguous pointer range. -/
theorem reaches_cxx_ptr_for_each {T : Type}
    (onExit : ProcessOutcome → Prop) (loopPc : BitVec 64)
    (ctx : SepProp) [SepPersistent ctx]
    (inv : List T → MachineRegs → SepProp)
    (donePost : BitVec 64 → SepProp)
    (hDone : ∀ rb, Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv [] rb) donePost)
    (hStep : ∀ x rest rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv (x :: rest) rb)
        (fun pc' => ⌜pc' = loopPc⌝ ∗ ∃ₛ rb', regsOwn rb' ∗ inv rest rb')) :
    ∀ (rem : List T) (rb : MachineRegs),
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv rem rb) donePost := by
  intro rem rb
  exact reaches_cxx_ptr_fold onExit loopPc ctx (fun _ => inv) (fun _ => donePost)
    (fun _ _ => ()) (fun _ => hDone) (fun _ => hStep) rem () rb

/-- Generic forward element-destruction loop rule over `CxxElemsAt`, reclaiming all `rem` elements
    into a single contiguous `ptsToUninit base (elemSize * rem.length)`. -/
theorem reaches_cxx_destroy_elems {T : Type}
    (onExit : ProcessOutcome → Prop) (loopPc : BitVec 64)
    (ctx : SepProp) [SepPersistent ctx]
    (elemSize : Nat) (elemRep : BitVec 64 → T → SepProp)
    (extra : BitVec 64 → List T → MachineRegs → SepProp)
    (donePost : BitVec 64 → BitVec 64 → SepProp)
    (hDone : ∀ endCur rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ extra endCur [] rb) (donePost endCur))
    (hStep : ∀ cur x rest rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ elemRep cur x ∗ extra cur (x :: rest) rb)
        (fun pc' =>
          ⌜pc' = loopPc⌝ ∗ ∃ₛ rb',
            regsOwn rb' ∗ ptsToUninit cur elemSize ∗
            extra (cur + BitVec.ofNat 64 elemSize) rest rb')) :
    ∀ (base : BitVec 64) (rem : List T) (rb : MachineRegs),
      elemSize * rem.length ≤ 2 ^ 64 →
      Reaches onExit loopPc
        (ctx ∗ regsOwn rb ∗ CxxElemsAt elemSize elemRep base rem ∗ extra base rem rb)
        (fun pc' =>
          ptsToUninit base (elemSize * rem.length) ∗
          donePost (base + BitVec.ofNat 64 (elemSize * rem.length)) pc') := by
  intro base rem
  induction rem generalizing base with
  | nil =>
      intro rb _
      refine Reaches.conseq (P' := ctx ∗ regsOwn rb ∗ extra base [] rb)
        (post' := donePost base) ?_ ?_ (hDone base rb)
      · simp only [CxxElemsAt]; sep_perm
      · intro pc'
        simp only [List.length_nil, Nat.mul_zero, ptsToUninit_zero, BitVec.add_zero]
        sep_perm
  | cons x rest ih =>
      intro rb h264
      simp only [List.length_cons] at h264
      have hmul : elemSize * (rest.length + 1) = elemSize + elemSize * rest.length := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      rw [hmul] at h264
      let Tail : SepProp := CxxElemsAt elemSize elemRep (base + BitVec.ofNat 64 elemSize) rest
      have hstep' :
          Reaches onExit loopPc
            (ctx ∗ (regsOwn rb ∗ CxxElemsAt elemSize elemRep base (x :: rest) ∗ extra base (x :: rest) rb))
            (fun pc' => ⌜pc' = loopPc⌝ ∗ ∃ₛ rb',
              regsOwn rb' ∗ (ptsToUninit base elemSize ∗ Tail ∗
                extra (base + BitVec.ofNat 64 elemSize) rest rb')) := by
        refine Reaches.conseq
          (P' := (ctx ∗ regsOwn rb ∗ elemRep base x ∗ extra base (x :: rest) rb) ∗ Tail)
          (post' := fun pc' => (⌜pc' = loopPc⌝ ∗ ∃ₛ rb',
            regsOwn rb' ∗ ptsToUninit base elemSize ∗
              extra (base + BitVec.ofNat 64 elemSize) rest rb') ∗ Tail)
          ?_ ?_ (Reaches.frame Tail (hStep base x rest rb))
        · simp only [CxxElemsAt]; sep_perm
        · intro pc'
          rw [sepConj_assoc, sepExists_sepConj_left]
          refine sepConj_mono_right _ (sepExists_mono fun rb' => by sep_perm)
      refine reaches_bind_loop hstep' (fun rb' => ?_)
      refine Reaches.conseq
        (P' := (ctx ∗ regsOwn rb' ∗ Tail ∗ extra (base + BitVec.ofNat 64 elemSize) rest rb') ∗
          ptsToUninit base elemSize)
        (post' := fun pc' =>
          (ptsToUninit (base + BitVec.ofNat 64 elemSize) (elemSize * rest.length) ∗
            donePost ((base + BitVec.ofNat 64 elemSize) + BitVec.ofNat 64 (elemSize * rest.length)) pc') ∗
          ptsToUninit base elemSize)
        (by sep_perm) (fun pc' => ?_)
        (Reaches.frame (ptsToUninit base elemSize)
          (ih (base + BitVec.ofNat 64 elemSize) rb' (by omega)))
      simp only [List.length_cons]
      rw [bv64_add_stride_step, hmul, ptsToUninit_add h264]
      sep_perm

/-- Generic element-destruction loop rule over `CxxElemsAt` driven by a `CxxDtorContract`
    (for `std::vector<T>::~vector()` / `clear()` on any element type `T`). -/
theorem reaches_cxx_destroy_elems_of_contract {T : Type}
    (onExit : ProcessOutcome → Prop) (loopPc dtorAddr : BitVec 64)
    (ctx : SepProp) [SepPersistent ctx]
    (elemSize : Nat) (elemRep : BitVec 64 → T → SepProp)
    (pool : SepProp) (stackNeed cap : Nat) (hcap : stackNeed ≤ cap)
    (hDtor : CxxDtorContract onExit ctx dtorAddr elemRep elemSize pool stackNeed)
    (extra mid : BitVec 64 → List T → MachineRegs → SepProp)
    (donePost : BitVec 64 → BitVec 64 → SepProp)
    (hDone : ∀ endCur rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ extra endCur [] rb) (donePost endCur))
    (hBeforeCall : ∀ cur x rest rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ extra cur (x :: rest) rb)
        (fun pc' =>
          ⌜pc' = dtorAddr⌝ ∗ ∃ₛ rb1,
            ⌜rb1.x0 = cur ∧ rb1.sp.toNat % 16 = 0⌝ ∗
            regsOwn rb1 ∗ StackBelow rb1.sp cap ∗ mid cur (x :: rest) rb1))
    (hAfterCall : ∀ cur x rest rb1 rb2,
      rb1.x0 = cur → rb1.sp.toNat % 16 = 0 → CalleeSavedPreserved rb1 rb2 →
      Reaches onExit rb1.x30 (ctx ∗ regsOwn rb2 ∗ StackBelow rb1.sp cap ∗ mid cur (x :: rest) rb1)
        (fun pc' =>
          ⌜pc' = loopPc⌝ ∗ ∃ₛ rb3,
            regsOwn rb3 ∗ extra (cur + BitVec.ofNat 64 elemSize) rest rb3)) :
    ∀ (base : BitVec 64) (rem : List T) (rb : MachineRegs),
      elemSize * rem.length ≤ 2 ^ 64 →
      Reaches onExit loopPc
        (ctx ∗ regsOwn rb ∗ CxxElemsAt elemSize elemRep base rem ∗ pool ∗ extra base rem rb)
        (fun pc' =>
          ptsToUninit base (elemSize * rem.length) ∗ pool ∗
          donePost (base + BitVec.ofNat 64 (elemSize * rem.length)) pc') := by
  intro base rem rb h264
  have hmain := reaches_cxx_destroy_elems onExit loopPc ctx elemSize elemRep
    (fun cur xs rb => pool ∗ extra cur xs rb)
    (fun endCur pc' => pool ∗ donePost endCur pc')
    (fun endCur rb =>
      Reaches.conseq (P' := (ctx ∗ regsOwn rb ∗ extra endCur [] rb) ∗ pool)
        (post' := fun pc' => donePost endCur pc' ∗ pool)
        (by sep_perm) (fun _ => by sep_perm) (Reaches.frame pool (hDone endCur rb)))
    (fun cur x rest rb => by
      refine Reaches.dupl_pers ?_
      have h1 := Reaches.frame (ctx ∗ elemRep cur x ∗ pool) (hBeforeCall cur x rest rb)
      refine Reaches.conseq
        (P' := (ctx ∗ regsOwn rb ∗ extra cur (x :: rest) rb) ∗ (ctx ∗ elemRep cur x ∗ pool))
        (by sep_perm) (fun _ => Entails.rfl) ?_
      refine Reaches.bind h1 (fun pc1 => ?_)
      refine Reaches.conseq
        (P' := ⌜pc1 = dtorAddr⌝ ∗ ∃ₛ rb1, ⌜rb1.x0 = cur ∧ rb1.sp.toNat % 16 = 0⌝ ∗
          ctx ∗ regsOwn rb1 ∗ StackBelow rb1.sp cap ∗ elemRep cur x ∗ pool ∗
          mid cur (x :: rest) rb1) ?_ (fun _ => Entails.rfl) ?_
      · rw [sepConj_assoc, sepExists_sepConj_left]
        refine sepConj_mono_right _ (sepExists_mono fun rb1 => by sep_perm)
      · refine Reaches.pure_left fun hpc1 => ?_
        subst hpc1
        refine Reaches.exists_left fun rb1 => Reaches.pure_left fun ⟨hx0, hsp⟩ => ?_
        refine Reaches.dupl_pers ?_
        have h2 := Reaches.frame (ctx ∗ mid cur (x :: rest) rb1)
          (hDtor.call_ok cur x rb1 cap hsp hcap)
        refine Reaches.conseq
          (P' := (ctx ∗ regsOwn rb1 ∗ StackBelow rb1.sp cap ∗
            (⌜rb1.x0 = cur⌝ ∗ elemRep cur x ∗ pool)) ∗ (ctx ∗ mid cur (x :: rest) rb1))
          (Entails.trans (pure_sepConj_intro_left hx0 Entails.rfl) (by sep_perm))
          (fun _ => Entails.rfl) ?_
        refine Reaches.bind h2 (fun pc2 => ?_)
        refine Reaches.conseq
          (P' := ⌜pc2 = rb1.x30⌝ ∗ ∃ₛ rb2, ⌜CalleeSavedPreserved rb1 rb2⌝ ∗
            (ctx ∗ regsOwn rb2 ∗ StackBelow rb1.sp cap ∗ mid cur (x :: rest) rb1) ∗
            (ptsToUninit cur elemSize ∗ pool)) ?_ (fun _ => Entails.rfl) ?_
        · rw [sepConj_assoc, sepExists_sepConj_left]
          refine sepConj_mono_right _ (sepExists_mono fun rb2 => by dsimp only; sep_perm)
        · refine Reaches.pure_left fun hpc2 => ?_
          subst hpc2
          refine Reaches.exists_left fun rb2 => Reaches.pure_left fun hcs => ?_
          have h3 := Reaches.frame (ptsToUninit cur elemSize ∗ pool)
            (hAfterCall cur x rest rb1 rb2 hx0 hsp hcs)
          refine Reaches.conseq Entails.rfl ?_ h3
          intro pc'
          rw [sepConj_assoc, sepExists_sepConj_left]
          refine sepConj_mono_right _ (sepExists_mono fun rb3 => by sep_perm))
    base rem rb h264
  exact Reaches.conseq (by sep_perm) (fun _ => by sep_perm) hmain

end VerifiedLibraries.Libcxx

end
