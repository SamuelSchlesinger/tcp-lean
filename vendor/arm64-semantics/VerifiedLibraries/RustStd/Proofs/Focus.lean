/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib

/-!
# Generic Ramified-Frame / Mutable-Borrow Focus Combinators (`VerifiedLibraries.RustStd.Proofs.Focus`)

Higher-order ramified-frame combinators generalizing `ProofLib`'s `PtsToArrayHole` and Iris
`big_sepL_lookup_acc` / `big_sepM_lookup_acc` to arbitrary element representations
`elemRep : BitVec 64 → T → SepProp`:

1. `ContainerFocus`: single-element mutable borrow with introduction, closing, read-only closing,
   monotonicity, framing, transitive nesting (`ContainerFocus.compose`), and `Reaches` lifting.
2. `ContainerFocusBupd`: frame-preserving-update (`|==>`) variant when re-plugging requires a ghost
   view-shift.
3. `ContainerFocus2`: disjoint two-hole mutable borrow (`split_at_mut`, `swap`) with introduction,
   closing, side-forgetting (`focus_left` / `focus_right`), symmetry, and `Reaches` lifting.
4. Bridges from `ProofLib`'s `PtsToArray` and `PtsToArrayBelow` to `ContainerFocus` / `ContainerFocus2`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep

/-! ## 1. Core Definitions -/

/-- Single-hole ramified-frame mutable borrow of `x : T` at `elemPtr` inside a container
    represented by `containerRep : C → SepProp`, re-pluggable via `update : T → C`. -/
@[expose] def ContainerFocus {C T : Type}
    (elemRep : BitVec 64 → T → SepProp) (containerRep : C → SepProp)
    (update : T → C) (elemPtr : BitVec 64) (x : T) : SepProp :=
  elemRep elemPtr x ∗ (∀ₛ x', elemRep elemPtr x' -∗ containerRep (update x'))

/-- Frame-preserving-update (`|==>`) variant of `ContainerFocus` for containers whose restoration
    requires a ghost view-shift when re-plugging an updated element. -/
@[expose] def ContainerFocusBupd {C T : Type}
    (elemRep : BitVec 64 → T → SepProp) (containerRep : C → SepProp)
    (update : T → C) (elemPtr : BitVec 64) (x : T) : SepProp :=
  elemRep elemPtr x ∗ (∀ₛ x', elemRep elemPtr x' -∗ |==> containerRep (update x'))

/-- Disjoint two-hole ramified-frame mutable borrow of `x₁ : T₁` at `ptr₁` and `x₂ : T₂` at `ptr₂`
    inside a container represented by `containerRep : C → SepProp`. -/
@[expose] def ContainerFocus2 {C T₁ T₂ : Type}
    (elemRep₁ : BitVec 64 → T₁ → SepProp) (elemRep₂ : BitVec 64 → T₂ → SepProp)
    (containerRep : C → SepProp) (update : T₁ → T₂ → C)
    (ptr₁ : BitVec 64) (x₁ : T₁) (ptr₂ : BitVec 64) (x₂ : T₂) : SepProp :=
  elemRep₁ ptr₁ x₁ ∗ elemRep₂ ptr₂ x₂ ∗
    (∀ₛ x₁', ∀ₛ x₂', elemRep₁ ptr₁ x₁' -∗ elemRep₂ ptr₂ x₂' -∗ containerRep (update x₁' x₂'))

/-! ## 2. Core `ContainerFocus` Combinators -/

/-- Introduce a `ContainerFocus` from `P ⊢ elemRep p x ∗ R` and a re-plugging proof for any `x'`. -/
theorem ContainerFocus.intro {C T : Type} {P R : SepProp}
    {elemRep : BitVec 64 → T → SepProp} {containerRep : C → SepProp}
    {update : T → C} {p : BitVec 64} {x : T}
    (hsplit : P ⊢ elemRep p x ∗ R)
    (hclose : ∀ x', (R ∗ elemRep p x') ⊢ containerRep (update x')) :
    P ⊢ ContainerFocus elemRep containerRep update p x :=
  Entails.trans hsplit <| sepConj_mono_right (elemRep p x) <|
    sepForall_intro fun x' => sepImp_intro (hclose x')

/-- Re-plug an updated element `x'` into a `ContainerFocus` closing wand. -/
theorem ContainerFocus.close {C T : Type}
    (elemRep : BitVec 64 → T → SepProp) (containerRep : C → SepProp)
    (update : T → C) (p : BitVec 64) (x' : T) :
    (elemRep p x' ∗ (∀ₛ y, elemRep p y -∗ containerRep (update y))) ⊢
      containerRep (update x') :=
  Entails.trans
    (sepConj_mono_right (elemRep p x') (sepForall_elim _ x'))
    (sepImp_mp_symm (elemRep p x') (containerRep (update x')))

/-- Close a `ContainerFocus` without changing the focused element. -/
theorem ContainerFocus.close_self {C T : Type}
    (elemRep : BitVec 64 → T → SepProp) (containerRep : C → SepProp)
    (update : T → C) (p : BitVec 64) (x : T) :
    ContainerFocus elemRep containerRep update p x ⊢ containerRep (update x) :=
  ContainerFocus.close elemRep containerRep update p x

/-- Close a `ContainerFocus` after read-only access when `update x = c`. -/
theorem ContainerFocus.close_read {C T : Type}
    {elemRep : BitVec 64 → T → SepProp} {containerRep : C → SepProp}
    {update : T → C} {p : BitVec 64} {x : T} {c : C}
    (hread : update x = c) :
    ContainerFocus elemRep containerRep update p x ⊢ containerRep c := by
  subst hread
  exact ContainerFocus.close_self elemRep containerRep update p x

/-- Lift a pure `ContainerFocus` into `ContainerFocusBupd`. -/
theorem ContainerFocus.to_bupd {C T : Type}
    (elemRep : BitVec 64 → T → SepProp) (containerRep : C → SepProp)
    (update : T → C) (p : BitVec 64) (x : T) :
    ContainerFocus elemRep containerRep update p x ⊢
      ContainerFocusBupd elemRep containerRep update p x :=
  sepConj_mono_right (elemRep p x) <|
    sepForall_mono fun x' =>
      sepImp_mono Entails.rfl (bupd_intro (containerRep (update x')))

/-- Close a `ContainerFocusBupd` at its current element `x`, yielding `|==> containerRep (update x)`. -/
theorem ContainerFocus.close_bupd {C T : Type}
    (elemRep : BitVec 64 → T → SepProp) (containerRep : C → SepProp)
    (update : T → C) (p : BitVec 64) (x : T) :
    ContainerFocusBupd elemRep containerRep update p x ⊢ |==> containerRep (update x) :=
  Entails.trans
    (sepConj_mono_right (elemRep p x) (sepForall_elim _ x))
    (sepImp_mp_symm (elemRep p x) (|==> containerRep (update x)))

/-- Covariance of `ContainerFocus` in the outer container representation `containerRep`. -/
theorem ContainerFocus.mono_container {C T : Type}
    {elemRep : BitVec 64 → T → SepProp} {containerRep₁ containerRep₂ : C → SepProp}
    {update : T → C} {p : BitVec 64} {x : T}
    (hmono : ∀ c, containerRep₁ c ⊢ containerRep₂ c) :
    ContainerFocus elemRep containerRep₁ update p x ⊢
      ContainerFocus elemRep containerRep₂ update p x :=
  sepConj_mono_right (elemRep p x) <|
    sepForall_mono fun x' =>
      sepImp_mono Entails.rfl (hmono (update x'))

/-- Pointwise congruence in the container update function `update`. -/
theorem ContainerFocus.congr_update {C T : Type}
    {elemRep : BitVec 64 → T → SepProp} {containerRep : C → SepProp}
    {update₁ update₂ : T → C} {p : BitVec 64} {x : T}
    (heq : ∀ x', update₁ x' = update₂ x') :
    ContainerFocus elemRep containerRep update₁ p x =
      ContainerFocus elemRep containerRep update₂ p x := by
  have hfn : update₁ = update₂ := funext heq
  subst hfn
  rfl

/-- Absorb an external spatial frame `R` into a `ContainerFocus`'s container representation. -/
theorem ContainerFocus.reframe {C T : Type}
    (elemRep : BitVec 64 → T → SepProp) (containerRep : C → SepProp)
    (update : T → C) (p : BitVec 64) (x : T) (R : SepProp) :
    (ContainerFocus elemRep containerRep update p x ∗ R) ⊢
      ContainerFocus elemRep (fun c => containerRep c ∗ R) update p x := by
  refine ContainerFocus.intro (R := (∀ₛ x', elemRep p x' -∗ containerRep (update x')) ∗ R) ?_ ?_
  · unfold ContainerFocus
    sep_perm
  · intro x'
    exact Entails.trans (by sep_perm)
      (sepConj_mono_left R (ContainerFocus.close elemRep containerRep update p x'))

/-- Transitive composition of nested mutable borrows (e.g. `map.get_mut(k).get_mut(i)`):
    focus an inner element `y : U` at `innerPtr` inside an outer focused element `x : T` at
    `outerPtr`. -/
theorem ContainerFocus.compose {C T U : Type}
    {outerRep : BitVec 64 → T → SepProp}
    {innerRep : BitVec 64 → U → SepProp}
    {containerRep : C → SepProp}
    {outerUpdate : T → C} {innerUpdate : U → T}
    {outerPtr innerPtr : BitVec 64} {x : T} {y : U}
    (hinner : outerRep outerPtr x ⊢
      ContainerFocus innerRep (outerRep outerPtr) innerUpdate innerPtr y) :
    ContainerFocus outerRep containerRep outerUpdate outerPtr x ⊢
      ContainerFocus innerRep containerRep
        (fun y' => outerUpdate (innerUpdate y')) innerPtr y := by
  let wIn : SepProp := ∀ₛ y', innerRep innerPtr y' -∗ outerRep outerPtr (innerUpdate y')
  let wOut : SepProp := ∀ₛ x', outerRep outerPtr x' -∗ containerRep (outerUpdate x')
  refine ContainerFocus.intro (R := wIn ∗ wOut) ?_ ?_
  · refine Entails.trans (sepConj_mono_left wOut hinner) ?_
    unfold ContainerFocus
    sep_perm
  · intro y'
    exact Entails.trans (by sep_perm) <|
      Entails.trans
        (sepConj_mono_left wOut
          (ContainerFocus.close innerRep (outerRep outerPtr) innerUpdate innerPtr y'))
        (ContainerFocus.close outerRep containerRep outerUpdate outerPtr (innerUpdate y'))

/-! ## 3. Higher-Order `Reaches` Rules for `ContainerFocus` -/

/-- Lift a `Reaches` proof mutating a focused element `x` to `x'` directly to the enclosing
    container `containerRep (update x')`. -/
theorem ContainerFocus.reaches_update {C T : Type}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {elemRep : BitVec 64 → T → SepProp} {containerRep : C → SepProp}
    {update : T → C} {p : BitVec 64} {x x' : T}
    {F : SepProp} {Q : BitVec 64 → SepProp}
    (hbody : Reaches onExit pc (elemRep p x ∗ F) (fun pc' => elemRep p x' ∗ Q pc')) :
    Reaches onExit pc
      (ContainerFocus elemRep containerRep update p x ∗ F)
      (fun pc' => containerRep (update x') ∗ Q pc') := by
  let w : SepProp := ∀ₛ y, elemRep p y -∗ containerRep (update y)
  refine Reaches.conseq ?_ ?_ (Reaches.frame w hbody)
  · unfold ContainerFocus
    sep_perm
  · intro pc'
    exact Entails.trans (by sep_perm)
      (sepConj_mono_left (Q pc') (ContainerFocus.close elemRep containerRep update p x'))

/-- Existential variant of `ContainerFocus.reaches_update` when the updated element `x'` and pure
    side condition `φ x'` are produced existentially by the body. -/
theorem ContainerFocus.reaches_update_exists {C T : Type}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {elemRep : BitVec 64 → T → SepProp} {containerRep : C → SepProp}
    {update : T → C} {p : BitVec 64} {x : T}
    {F : SepProp} {φ : T → Prop} {Q : BitVec 64 → T → SepProp}
    (hbody : Reaches onExit pc (elemRep p x ∗ F)
      (fun pc' => ∃ₛ x', ⌜φ x'⌝ ∗ elemRep p x' ∗ Q pc' x')) :
    Reaches onExit pc
      (ContainerFocus elemRep containerRep update p x ∗ F)
      (fun pc' => ∃ₛ x', ⌜φ x'⌝ ∗ containerRep (update x') ∗ Q pc' x') := by
  let w : SepProp := ∀ₛ y, elemRep p y -∗ containerRep (update y)
  refine Reaches.conseq ?_ ?_ (Reaches.frame w hbody)
  · unfold ContainerFocus
    sep_perm
  · intro pc'
    refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ w)) ?_
    refine sepExists_mono fun x' => ?_
    exact Entails.trans (by sep_perm) <|
      sepConj_mono_right (⌜φ x'⌝)
        (sepConj_mono_left (Q pc' x') (ContainerFocus.close elemRep containerRep update p x'))

/-- Lift a read-only `Reaches` proof on a focused element back to `containerRep c` when
    `update x = c`. -/
theorem ContainerFocus.reaches_read {C T : Type}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {elemRep : BitVec 64 → T → SepProp} {containerRep : C → SepProp}
    {update : T → C} {p : BitVec 64} {x : T} {c : C}
    {F : SepProp} {Q : BitVec 64 → SepProp}
    (hread : update x = c)
    (hbody : Reaches onExit pc (elemRep p x ∗ F) (fun pc' => elemRep p x ∗ Q pc')) :
    Reaches onExit pc
      (ContainerFocus elemRep containerRep update p x ∗ F)
      (fun pc' => containerRep c ∗ Q pc') := by
  subst hread
  exact ContainerFocus.reaches_update hbody

/-! ## 4. `ContainerFocusBupd` Combinators -/

/-- Introduce a `ContainerFocusBupd` from `P ⊢ elemRep p x ∗ R` and a view-shifting close. -/
theorem ContainerFocusBupd.intro {C T : Type} {P R : SepProp}
    {elemRep : BitVec 64 → T → SepProp} {containerRep : C → SepProp}
    {update : T → C} {p : BitVec 64} {x : T}
    (hsplit : P ⊢ elemRep p x ∗ R)
    (hclose : ∀ x', (R ∗ elemRep p x') ⊢ |==> containerRep (update x')) :
    P ⊢ ContainerFocusBupd elemRep containerRep update p x :=
  Entails.trans hsplit <| sepConj_mono_right (elemRep p x) <|
    sepForall_intro fun x' => sepImp_intro (hclose x')

/-- Re-plug an updated element `x'` into a `ContainerFocusBupd` closing wand. -/
theorem ContainerFocusBupd.close {C T : Type}
    (elemRep : BitVec 64 → T → SepProp) (containerRep : C → SepProp)
    (update : T → C) (p : BitVec 64) (x' : T) :
    (elemRep p x' ∗ (∀ₛ y, elemRep p y -∗ |==> containerRep (update y))) ⊢
      |==> containerRep (update x') :=
  Entails.trans
    (sepConj_mono_right (elemRep p x') (sepForall_elim _ x'))
    (sepImp_mp_symm (elemRep p x') (|==> containerRep (update x')))

/-- Lift a `Reaches` proof mutating a `ContainerFocusBupd`-focused element, absorbing the closing
    view-shift `|==>` into `Reaches` automatically. -/
theorem ContainerFocusBupd.reaches_update {C T : Type}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {elemRep : BitVec 64 → T → SepProp} {containerRep : C → SepProp}
    {update : T → C} {p : BitVec 64} {x x' : T}
    {F : SepProp} {Q : BitVec 64 → SepProp}
    (hbody : Reaches onExit pc (elemRep p x ∗ F) (fun pc' => elemRep p x' ∗ Q pc')) :
    Reaches onExit pc
      (ContainerFocusBupd elemRep containerRep update p x ∗ F)
      (fun pc' => containerRep (update x') ∗ Q pc') := by
  let w : SepProp := ∀ₛ y, elemRep p y -∗ |==> containerRep (update y)
  refine Reaches.bupd_post (Reaches.conseq ?_ ?_ (Reaches.frame w hbody))
  · unfold ContainerFocusBupd
    sep_perm
  · intro pc'
    exact Entails.trans (by sep_perm) <|
      Entails.trans
        (sepConj_mono_left (Q pc') (ContainerFocusBupd.close elemRep containerRep update p x'))
        (bupd_frame_r (containerRep (update x')) (Q pc'))

/-! ## 5. Disjoint Two-Hole `ContainerFocus2` Combinators -/

/-- Introduce a `ContainerFocus2` from a two-element split and a joint re-plugging proof. -/
theorem ContainerFocus2.intro {C T₁ T₂ : Type} {P R : SepProp}
    {elemRep₁ : BitVec 64 → T₁ → SepProp} {elemRep₂ : BitVec 64 → T₂ → SepProp}
    {containerRep : C → SepProp} {update : T₁ → T₂ → C}
    {ptr₁ : BitVec 64} {x₁ : T₁} {ptr₂ : BitVec 64} {x₂ : T₂}
    (hsplit : P ⊢ elemRep₁ ptr₁ x₁ ∗ elemRep₂ ptr₂ x₂ ∗ R)
    (hclose : ∀ x₁' x₂',
      (R ∗ elemRep₁ ptr₁ x₁' ∗ elemRep₂ ptr₂ x₂') ⊢ containerRep (update x₁' x₂')) :
    P ⊢ ContainerFocus2 elemRep₁ elemRep₂ containerRep update ptr₁ x₁ ptr₂ x₂ :=
  Entails.trans hsplit <|
    sepConj_mono_right (elemRep₁ ptr₁ x₁) <|
      sepConj_mono_right (elemRep₂ ptr₂ x₂) <|
        sepForall_intro fun x₁' => sepForall_intro fun x₂' =>
          sepImp_intro <| sepImp_intro <|
            Entails.trans (by sep_perm) (hclose x₁' x₂')

/-- Re-plug updated elements `x₁'` and `x₂'` into a `ContainerFocus2` closing wand. -/
theorem ContainerFocus2.close {C T₁ T₂ : Type}
    (elemRep₁ : BitVec 64 → T₁ → SepProp) (elemRep₂ : BitVec 64 → T₂ → SepProp)
    (containerRep : C → SepProp) (update : T₁ → T₂ → C)
    (ptr₁ : BitVec 64) (x₁' : T₁) (ptr₂ : BitVec 64) (x₂' : T₂) :
    (elemRep₁ ptr₁ x₁' ∗ elemRep₂ ptr₂ x₂' ∗
      (∀ₛ y₁, ∀ₛ y₂, elemRep₁ ptr₁ y₁ -∗ elemRep₂ ptr₂ y₂ -∗ containerRep (update y₁ y₂))) ⊢
      containerRep (update x₁' x₂') := by
  have hinst :
      (∀ₛ y₁, ∀ₛ y₂, elemRep₁ ptr₁ y₁ -∗ elemRep₂ ptr₂ y₂ -∗ containerRep (update y₁ y₂)) ⊢
        (elemRep₁ ptr₁ x₁' -∗ elemRep₂ ptr₂ x₂' -∗ containerRep (update x₁' x₂')) :=
    Entails.trans (sepForall_elim _ x₁') (sepForall_elim _ x₂')
  refine Entails.trans
    (sepConj_mono_right (elemRep₁ ptr₁ x₁') (sepConj_mono_right (elemRep₂ ptr₂ x₂') hinst)) ?_
  exact Entails.trans (by sep_perm) <|
    Entails.trans
      (sepConj_mono_left (elemRep₂ ptr₂ x₂')
        (sepImp_mp_symm (elemRep₁ ptr₁ x₁')
          (elemRep₂ ptr₂ x₂' -∗ containerRep (update x₁' x₂'))))
      (sepImp_mp (elemRep₂ ptr₂ x₂') (containerRep (update x₁' x₂')))

/-- Close a `ContainerFocus2` without modifying either focused element. -/
theorem ContainerFocus2.close_self {C T₁ T₂ : Type}
    (elemRep₁ : BitVec 64 → T₁ → SepProp) (elemRep₂ : BitVec 64 → T₂ → SepProp)
    (containerRep : C → SepProp) (update : T₁ → T₂ → C)
    (ptr₁ : BitVec 64) (x₁ : T₁) (ptr₂ : BitVec 64) (x₂ : T₂) :
    ContainerFocus2 elemRep₁ elemRep₂ containerRep update ptr₁ x₁ ptr₂ x₂ ⊢
      containerRep (update x₁ x₂) :=
  ContainerFocus2.close elemRep₁ elemRep₂ containerRep update ptr₁ x₁ ptr₂ x₂

/-- Keep focus on the left element `(ptr₁, x₁)` while freezing the right element at `x₂`,
    demoting `ContainerFocus2` back into a single-hole `ContainerFocus`. -/
theorem ContainerFocus2.focus_left {C T₁ T₂ : Type}
    (elemRep₁ : BitVec 64 → T₁ → SepProp) (elemRep₂ : BitVec 64 → T₂ → SepProp)
    (containerRep : C → SepProp) (update : T₁ → T₂ → C)
    (ptr₁ : BitVec 64) (x₁ : T₁) (ptr₂ : BitVec 64) (x₂ : T₂) :
    ContainerFocus2 elemRep₁ elemRep₂ containerRep update ptr₁ x₁ ptr₂ x₂ ⊢
      ContainerFocus elemRep₁ containerRep (fun x₁' => update x₁' x₂) ptr₁ x₁ := by
  let w : SepProp :=
    ∀ₛ y₁, ∀ₛ y₂, elemRep₁ ptr₁ y₁ -∗ elemRep₂ ptr₂ y₂ -∗ containerRep (update y₁ y₂)
  refine ContainerFocus.intro (R := elemRep₂ ptr₂ x₂ ∗ w) Entails.rfl ?_
  intro x₁'
  exact Entails.trans (by sep_perm)
    (ContainerFocus2.close elemRep₁ elemRep₂ containerRep update ptr₁ x₁' ptr₂ x₂)

/-- Keep focus on the right element `(ptr₂, x₂)` while freezing the left element at `x₁`,
    demoting `ContainerFocus2` back into a single-hole `ContainerFocus`. -/
theorem ContainerFocus2.focus_right {C T₁ T₂ : Type}
    (elemRep₁ : BitVec 64 → T₁ → SepProp) (elemRep₂ : BitVec 64 → T₂ → SepProp)
    (containerRep : C → SepProp) (update : T₁ → T₂ → C)
    (ptr₁ : BitVec 64) (x₁ : T₁) (ptr₂ : BitVec 64) (x₂ : T₂) :
    ContainerFocus2 elemRep₁ elemRep₂ containerRep update ptr₁ x₁ ptr₂ x₂ ⊢
      ContainerFocus elemRep₂ containerRep (fun x₂' => update x₁ x₂') ptr₂ x₂ := by
  let w : SepProp :=
    ∀ₛ y₁, ∀ₛ y₂, elemRep₁ ptr₁ y₁ -∗ elemRep₂ ptr₂ y₂ -∗ containerRep (update y₁ y₂)
  refine ContainerFocus.intro (R := elemRep₁ ptr₁ x₁ ∗ w) (by unfold ContainerFocus2; sep_perm) ?_
  intro x₂'
  exact Entails.trans (by sep_perm)
    (ContainerFocus2.close elemRep₁ elemRep₂ containerRep update ptr₁ x₁ ptr₂ x₂')

/-- Swap the left and right focused positions of a `ContainerFocus2`. -/
theorem ContainerFocus2.swap {C T₁ T₂ : Type}
    (elemRep₁ : BitVec 64 → T₁ → SepProp) (elemRep₂ : BitVec 64 → T₂ → SepProp)
    (containerRep : C → SepProp) (update : T₁ → T₂ → C)
    (ptr₁ : BitVec 64) (x₁ : T₁) (ptr₂ : BitVec 64) (x₂ : T₂) :
    ContainerFocus2 elemRep₁ elemRep₂ containerRep update ptr₁ x₁ ptr₂ x₂ ⊢
      ContainerFocus2 elemRep₂ elemRep₁ containerRep (fun x₂' x₁' => update x₁' x₂')
        ptr₂ x₂ ptr₁ x₁ := by
  let w : SepProp :=
    ∀ₛ y₁, ∀ₛ y₂, elemRep₁ ptr₁ y₁ -∗ elemRep₂ ptr₂ y₂ -∗ containerRep (update y₁ y₂)
  refine ContainerFocus2.intro (R := w) (by unfold ContainerFocus2; sep_perm) ?_
  intro x₂' x₁'
  exact Entails.trans (by sep_perm)
    (ContainerFocus2.close elemRep₁ elemRep₂ containerRep update ptr₁ x₁' ptr₂ x₂')

/-- Lift a `Reaches` proof mutating both focused elements `(x₁, x₂)` to `(x₁', x₂')` directly back
    into `containerRep (update x₁' x₂')`. -/
theorem ContainerFocus2.reaches_update {C T₁ T₂ : Type}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {elemRep₁ : BitVec 64 → T₁ → SepProp} {elemRep₂ : BitVec 64 → T₂ → SepProp}
    {containerRep : C → SepProp} {update : T₁ → T₂ → C}
    {ptr₁ : BitVec 64} {x₁ x₁' : T₁} {ptr₂ : BitVec 64} {x₂ x₂' : T₂}
    {F : SepProp} {Q : BitVec 64 → SepProp}
    (hbody : Reaches onExit pc
      (elemRep₁ ptr₁ x₁ ∗ elemRep₂ ptr₂ x₂ ∗ F)
      (fun pc' => elemRep₁ ptr₁ x₁' ∗ elemRep₂ ptr₂ x₂' ∗ Q pc')) :
    Reaches onExit pc
      (ContainerFocus2 elemRep₁ elemRep₂ containerRep update ptr₁ x₁ ptr₂ x₂ ∗ F)
      (fun pc' => containerRep (update x₁' x₂') ∗ Q pc') := by
  let w : SepProp :=
    ∀ₛ y₁, ∀ₛ y₂, elemRep₁ ptr₁ y₁ -∗ elemRep₂ ptr₂ y₂ -∗ containerRep (update y₁ y₂)
  refine Reaches.conseq ?_ ?_ (Reaches.frame w hbody)
  · unfold ContainerFocus2
    sep_perm
  · intro pc'
    exact Entails.trans (by sep_perm)
      (sepConj_mono_left (Q pc')
        (ContainerFocus2.close elemRep₁ elemRep₂ containerRep update ptr₁ x₁' ptr₂ x₂'))

/-! ## 6. Bridges to `ProofLib/Sep/Array.lean` (`PtsToArray` & `PtsToArrayBelow`) -/

/-- Focus element `i < xs.length` of an upward-strided `PtsToArray` as a `ContainerFocus`. -/
theorem ptsToArray_to_containerFocus {α : Type}
    (base : BitVec 64) (dq : Dfrac) (stride : Nat)
    (encode : α → List (BitVec 8)) (xs : List α) (i : Nat) (hi : i < xs.length) :
    PtsToArray base dq stride encode xs ⊢
      ContainerFocus
        (fun p x => ptsTo p dq (encode x))
        (PtsToArray base dq stride encode)
        (xs.set i)
        (base + BitVec.ofNat 64 (stride * i))
        (xs[i]'hi) :=
  PtsToArray_focus_rw hi rfl

/-- Focus element `i < xs.length` of a downward-strided `PtsToArrayBelow` as a `ContainerFocus`. -/
theorem ptsToArrayBelow_to_containerFocus {α : Type}
    (topPtr : BitVec 64) (dq : Dfrac) (stride : Nat)
    (encode : α → List (BitVec 8)) (xs : List α) (i : Nat) (hi : i < xs.length) :
    PtsToArrayBelow topPtr dq stride encode xs ⊢
      ContainerFocus
        (fun p x => ptsTo p dq (encode x))
        (PtsToArrayBelow topPtr dq stride encode)
        (xs.set i)
        (topPtr - BitVec.ofNat 64 (stride * (i + 1)))
        (xs[i]'hi) :=
  PtsToArrayBelow_focus_rw hi rfl

/-- Pure list-split update identity for two disjoint indices `i < j < xs.length`. -/
private theorem list_take_drop_set_append {α : Type} (xs : List α) {i j : Nat}
    (hij : i < j) (hj : j < xs.length) (x₁' x₂' : α) :
    (xs.take (i + 1)).set i x₁' ++ (xs.drop (i + 1)).set (j - (i + 1)) x₂' =
      (xs.set i x₁').set j x₂' := by
  have hk_le : i + 1 ≤ xs.length := Nat.lt_of_lt_of_le hij (Nat.le_of_lt hj)
  have hlen1 : ((xs.take (i + 1)).set i x₁').length = i + 1 := by
    rw [List.length_set, List.length_take_of_le hk_le]
  apply List.ext_getElem
  · simp; omega
  · intro idx h1 h2
    by_cases hlt : idx < i + 1
    · rw [List.getElem_append_left (by omega), List.getElem_set,
        List.getElem_set_ne (by omega : j ≠ idx), List.getElem_set]
      by_cases heq : i = idx
      · subst heq; simp
      · simp [heq]
    · rw [List.getElem_append_right (by omega)]
      simp only [hlen1, List.getElem_set]
      by_cases heq : j = idx
      · subst heq; simp
      · have hne' : j - (i + 1) ≠ idx - (i + 1) := by omega
        have hne_i : i ≠ idx := by omega
        simp [hne', heq, hne_i, List.getElem_drop, Nat.add_sub_of_le (Nat.not_lt.mp hlt)]

/-- Focus two distinct indices `i < j < xs.length` of an upward-strided `PtsToArray` as a
    `ContainerFocus2`. -/
private theorem ptsToArray_to_containerFocus2_lt {α : Type}
    (base : BitVec 64) (dq : Dfrac) (stride : Nat)
    (encode : α → List (BitVec 8)) (xs : List α) {i j : Nat}
    (hij : i < j) (hj : j < xs.length) :
    PtsToArray base dq stride encode xs ⊢
      ContainerFocus2
        (fun p x => ptsTo p dq (encode x))
        (fun p x => ptsTo p dq (encode x))
        (PtsToArray base dq stride encode)
        (fun x₁' x₂' => (xs.set i x₁').set j x₂')
        (base + BitVec.ofNat 64 (stride * i)) (xs[i]'(Nat.lt_trans hij hj))
        (base + BitVec.ofNat 64 (stride * j)) (xs[j]'hj) := by
  let k := i + 1
  let xs₁ := xs.take k
  let xs₂ := xs.drop k
  have hk_le : k ≤ xs.length := Nat.lt_of_lt_of_le hij (Nat.le_of_lt hj)
  have hlen1 : xs₁.length = k := List.length_take_of_le hk_le
  have hi1 : i < xs₁.length := by rw [hlen1]; omega
  have hj2 : j - k < xs₂.length := by simp [xs₂, k]; omega
  have hget1 : xs₁[i]'hi1 = xs[i]'(Nat.lt_trans hij hj) := by simp [xs₁, k]
  have hget2 : xs₂[j - k]'hj2 = xs[j]'hj := by
    simp only [xs₂, List.getElem_drop]; congr 1; omega
  have haddr2 :
      (base + BitVec.ofNat 64 (stride * xs₁.length)) + BitVec.ofNat 64 (stride * (j - k)) =
        base + BitVec.ofNat 64 (stride * j) := by
    have hkj : k + (j - k) = j := by omega
    rw [hlen1, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add, hkj]
  let base₂ : BitVec 64 := base + BitVec.ofNat 64 (stride * xs₁.length)
  let w₁ : SepProp := ∀ₛ v, ptsTo (base + BitVec.ofNat 64 (stride * i)) dq (encode v) -∗
    PtsToArray base dq stride encode (xs₁.set i v)
  let w₂ : SepProp := ∀ₛ v, ptsTo (base + BitVec.ofNat 64 (stride * j)) dq (encode v) -∗
    PtsToArray base₂ dq stride encode (xs₂.set (j - k) v)
  refine ContainerFocus2.intro (R := w₁ ∗ w₂) ?_ ?_
  · have hsplit_arr :
        PtsToArray base dq stride encode xs =
          (PtsToArray base dq stride encode xs₁ ∗ PtsToArray base₂ dq stride encode xs₂) :=
      (congrArg (PtsToArray base dq stride encode) (List.take_append_drop k xs).symm).trans
        (PtsToArray_append base dq stride encode xs₁ xs₂)
    have hf₁ : PtsToArray base dq stride encode xs₁ ⊢
        ptsTo (base + BitVec.ofNat 64 (stride * i)) dq (encode (xs[i]'(Nat.lt_trans hij hj))) ∗ w₁ := by
      simpa only [hget1] using PtsToArray_focus_rw (base := base) (dq := dq) (stride := stride)
        (encode := encode) hi1 rfl
    have hf₂ : PtsToArray base₂ dq stride encode xs₂ ⊢
        ptsTo (base + BitVec.ofNat 64 (stride * j)) dq (encode (xs[j]'hj)) ∗ w₂ := by
      simpa only [hget2] using PtsToArray_focus_rw (base := base₂) (dq := dq) (stride := stride)
        (encode := encode) hj2 haddr2.symm
    exact Entails.trans (Entails.of_eq hsplit_arr) <|
      Entails.trans (sepConj_mono hf₁ hf₂) (by sep_perm)
  · intro x₁' x₂'
    have hclose₁ := ContainerFocus.close (fun p x => ptsTo p dq (encode x))
      (PtsToArray base dq stride encode) (xs₁.set i)
      (base + BitVec.ofNat 64 (stride * i)) x₁'
    have hclose₂ := ContainerFocus.close (fun p x => ptsTo p dq (encode x))
      (PtsToArray base₂ dq stride encode) (xs₂.set (j - k))
      (base + BitVec.ofNat 64 (stride * j)) x₂'
    have hrejoin :
        (PtsToArray base dq stride encode (xs₁.set i x₁') ∗
         PtsToArray base₂ dq stride encode (xs₂.set (j - k) x₂')) =
        PtsToArray base dq stride encode ((xs.set i x₁').set j x₂') := by
      have hbase₂ : base₂ = base + BitVec.ofNat 64 (stride * (xs₁.set i x₁').length) := by
        simp [base₂]
      rw [hbase₂, ← PtsToArray_append, list_take_drop_set_append xs hij hj x₁' x₂']
    exact Entails.trans (by sep_perm) <|
      Entails.trans (sepConj_mono hclose₁ hclose₂) (Entails.of_eq hrejoin)

/-- Focus any two distinct indices `i ≠ j` of an upward-strided `PtsToArray` as a
    `ContainerFocus2`. -/
theorem ptsToArray_to_containerFocus2 {α : Type}
    (base : BitVec 64) (dq : Dfrac) (stride : Nat)
    (encode : α → List (BitVec 8)) (xs : List α) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (hne : i ≠ j) :
    PtsToArray base dq stride encode xs ⊢
      ContainerFocus2
        (fun p x => ptsTo p dq (encode x))
        (fun p x => ptsTo p dq (encode x))
        (PtsToArray base dq stride encode)
        (fun x₁' x₂' => (xs.set i x₁').set j x₂')
        (base + BitVec.ofNat 64 (stride * i)) (xs[i]'hi)
        (base + BitVec.ofNat 64 (stride * j)) (xs[j]'hj) := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact ptsToArray_to_containerFocus2_lt base dq stride encode xs hlt hj
  · refine Entails.trans
      (ptsToArray_to_containerFocus2_lt base dq stride encode xs hgt hi) ?_
    refine Entails.trans (ContainerFocus2.swap _ _ _ _ _ _ _ _) ?_
    have hcomm :
        (fun x₁' x₂' => (xs.set j x₂').set i x₁') =
        (fun x₁' x₂' => (xs.set i x₁').set j x₂') := by
      funext x₁' x₂'
      exact List.set_comm x₂' x₁' (Ne.symm hne)
    rw [hcomm]
    exact Entails.rfl

end VerifiedLibraries.RustStd

end
