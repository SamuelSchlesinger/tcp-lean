/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure

/-!
# Pure Higher-Order Rust Iterator Semantics & Adapter Fusion Algebra

Pure functional model of Rust's `core::ops::ControlFlow`, `Iterator::try_fold`,
`DoubleEndedIterator::try_rfold`, zero-cost adapter fusion laws (`map`, `filter`,
`filter_map`, `flat_map`, `enumerate`/`zipIdx`, `zip`, `take`, `drop`, `chain`,
`chunks`, `windows`), and standard consumer specializations (`fold`, `find`, `any`,
`all`, `position`, `count`, `collect`, `try_collect` for `Option` and `Except`).

Imports **only** `ProofLib.Pure` (`pure-import-boundary`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Pure

/-! ## 1. `core::ops::ControlFlow` -/

/-- Pure model of Rust's `core::ops::ControlFlow<B, C>`: either early termination
with break payload `b : B` or continuation with accumulator `c : C`. -/
inductive ControlFlow (B C : Type) where
  | break_ (b : B)
  | continue_ (c : C)
  deriving DecidableEq, Repr, Inhabited

/-- Extracts the break payload (`ControlFlow::break_value`). -/
@[expose] def ControlFlow.breakValue? {B C : Type} : ControlFlow B C → Option B
  | .break_ b => some b
  | .continue_ _ => none

/-- Extracts the continue payload (`ControlFlow::continue_value`). -/
@[expose] def ControlFlow.continueValue? {B C : Type} : ControlFlow B C → Option C
  | .break_ _ => none
  | .continue_ c => some c

/-- Returns `true` iff this value is `.break_ _` (`ControlFlow::is_break`). -/
@[expose] def ControlFlow.isBreak {B C : Type} : ControlFlow B C → Bool
  | .break_ _ => true
  | .continue_ _ => false

/-- Returns `true` iff this value is `.continue_ _` (`ControlFlow::is_continue`). -/
@[expose] def ControlFlow.isContinue {B C : Type} : ControlFlow B C → Bool
  | .break_ _ => false
  | .continue_ _ => true

/-- Transforms the break payload while leaving `.continue_` unchanged. -/
@[expose] def ControlFlow.mapBreak {B B' C : Type} (f : B → B') :
    ControlFlow B C → ControlFlow B' C
  | .break_ b => .break_ (f b)
  | .continue_ c => .continue_ c

/-- Transforms the continue payload while leaving `.break_` unchanged. -/
@[expose] def ControlFlow.mapContinue {B C C' : Type} (f : C → C') :
    ControlFlow B C → ControlFlow B C'
  | .break_ b => .break_ b
  | .continue_ c => .continue_ (f c)

/-- Monadic bind on the continue branch, short-circuiting on `.break_`. -/
@[expose] def ControlFlow.bindContinue {B C C' : Type} (x : ControlFlow B C)
    (f : C → ControlFlow B C') : ControlFlow B C' :=
  match x with
  | .break_ b => .break_ b
  | .continue_ c => f c

/-- Converts `ControlFlow E A` to `Except E A` (mapping `.break_` to `.error` and
`.continue_` to `.ok`). -/
@[expose] def ControlFlow.toExcept {E A : Type} : ControlFlow E A → Except E A
  | .break_ e => .error e
  | .continue_ a => .ok a

@[simp] theorem ControlFlow.breakValue?_break {B C : Type} (b : B) :
    (ControlFlow.break_ b : ControlFlow B C).breakValue? = some b := rfl
@[simp] theorem ControlFlow.breakValue?_continue {B C : Type} (c : C) :
    (ControlFlow.continue_ c : ControlFlow B C).breakValue? = none := rfl
@[simp] theorem ControlFlow.continueValue?_break {B C : Type} (b : B) :
    (ControlFlow.break_ b : ControlFlow B C).continueValue? = none := rfl
@[simp] theorem ControlFlow.continueValue?_continue {B C : Type} (c : C) :
    (ControlFlow.continue_ c : ControlFlow B C).continueValue? = some c := rfl
@[simp] theorem ControlFlow.isBreak_break {B C : Type} (b : B) :
    (ControlFlow.break_ b : ControlFlow B C).isBreak = true := rfl
@[simp] theorem ControlFlow.isBreak_continue {B C : Type} (c : C) :
    (ControlFlow.continue_ c : ControlFlow B C).isBreak = false := rfl
@[simp] theorem ControlFlow.isContinue_break {B C : Type} (b : B) :
    (ControlFlow.break_ b : ControlFlow B C).isContinue = false := rfl
@[simp] theorem ControlFlow.isContinue_continue {B C : Type} (c : C) :
    (ControlFlow.continue_ c : ControlFlow B C).isContinue = true := rfl
@[simp] theorem ControlFlow.mapBreak_break {B B' C : Type} (f : B → B') (b : B) :
    (ControlFlow.break_ b : ControlFlow B C).mapBreak f = .break_ (f b) := rfl
@[simp] theorem ControlFlow.mapBreak_continue {B B' C : Type} (f : B → B') (c : C) :
    (ControlFlow.continue_ c : ControlFlow B C).mapBreak f = .continue_ c := rfl
@[simp] theorem ControlFlow.mapContinue_break {B C C' : Type} (f : C → C') (b : B) :
    (ControlFlow.break_ b : ControlFlow B C).mapContinue f = .break_ b := rfl
@[simp] theorem ControlFlow.mapContinue_continue {B C C' : Type} (f : C → C') (c : C) :
    (ControlFlow.continue_ c : ControlFlow B C).mapContinue f = .continue_ (f c) := rfl
@[simp] theorem ControlFlow.bindContinue_break {B C C' : Type} (b : B) (f : C → ControlFlow B C') :
    (ControlFlow.break_ b : ControlFlow B C).bindContinue f = .break_ b := rfl
@[simp] theorem ControlFlow.bindContinue_continue {B C C' : Type} (c : C) (f : C → ControlFlow B C') :
    (ControlFlow.continue_ c : ControlFlow B C).bindContinue f = f c := rfl
@[simp] theorem ControlFlow.toExcept_break {E A : Type} (e : E) :
    (ControlFlow.break_ e : ControlFlow E A).toExcept = .error e := rfl
@[simp] theorem ControlFlow.toExcept_continue {E A : Type} (a : A) :
    (ControlFlow.continue_ a : ControlFlow E A).toExcept = .ok a := rfl

theorem ControlFlow.isContinue_eq_not_isBreak {B C : Type} (x : ControlFlow B C) :
    x.isContinue = !x.isBreak := by
  cases x <;> rfl

@[simp] theorem ControlFlow.mapContinue_id {B C : Type} (x : ControlFlow B C) :
    x.mapContinue id = x := by
  cases x <;> rfl

@[simp] theorem ControlFlow.mapBreak_id {B C : Type} (x : ControlFlow B C) :
    x.mapBreak id = x := by
  cases x <;> rfl

theorem ControlFlow.mapContinue_comp {B C₁ C₂ C₃ : Type} (g : C₂ → C₃) (f : C₁ → C₂)
    (x : ControlFlow B C₁) :
    (x.mapContinue f).mapContinue g = x.mapContinue (g ∘ f) := by
  cases x <;> rfl

theorem ControlFlow.bindContinue_assoc {B C₁ C₂ C₃ : Type} (x : ControlFlow B C₁)
    (f : C₁ → ControlFlow B C₂) (g : C₂ → ControlFlow B C₃) :
    (x.bindContinue f).bindContinue g = x.bindContinue (fun c => (f c).bindContinue g) := by
  cases x <;> rfl

/-! ## 2. Core Short-Circuiting Folds (`listTryFold` and `listTryRFold`) -/

/-- Pure specification of `Iterator::try_fold` on a list of elements. -/
@[expose] def listTryFold {T B C : Type} (f : C → T → ControlFlow B C) (init : C) :
    List T → ControlFlow B C
  | [] => .continue_ init
  | x :: xs =>
    match f init x with
    | .break_ b => .break_ b
    | .continue_ c' => listTryFold f c' xs

/-- Pure specification of `DoubleEndedIterator::try_rfold` on a list of elements. -/
@[expose] def listTryRFold {T B C : Type} (f : C → T → ControlFlow B C) (init : C)
    (xs : List T) : ControlFlow B C :=
  listTryFold f init xs.reverse

/-! ## 3. Basic Structural Laws -/

@[simp] theorem listTryFold_nil {T B C : Type} (f : C → T → ControlFlow B C) (init : C) :
    listTryFold f init [] = .continue_ init := rfl

@[simp] theorem listTryFold_cons {T B C : Type} (f : C → T → ControlFlow B C) (init : C)
    (x : T) (xs : List T) :
    listTryFold f init (x :: xs) =
      match f init x with
      | .break_ b => .break_ b
      | .continue_ c' => listTryFold f c' xs := rfl

theorem listTryFold_cons_bind {T B C : Type} (f : C → T → ControlFlow B C) (init : C)
    (x : T) (xs : List T) :
    listTryFold f init (x :: xs) = (f init x).bindContinue (fun c' => listTryFold f c' xs) := rfl

@[simp] theorem listTryFold_singleton {T B C : Type} (f : C → T → ControlFlow B C) (init : C)
    (x : T) :
    listTryFold f init [x] = f init x := by
  simp only [listTryFold_cons, listTryFold_nil]
  cases f init x <;> rfl

theorem listTryFold_append {T B C : Type} (f : C → T → ControlFlow B C) (init : C)
    (xs ys : List T) :
    listTryFold f init (xs ++ ys) =
      (listTryFold f init xs).bindContinue (fun c' => listTryFold f c' ys) := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, listTryFold_cons]
    cases f init x with
    | break_ b => rfl
    | continue_ c' => exact ih c'

theorem listTryFold_snoc {T B C : Type} (f : C → T → ControlFlow B C) (init : C)
    (xs : List T) (x : T) :
    listTryFold f init (xs ++ [x]) =
      (listTryFold f init xs).bindContinue (fun c' => f c' x) := by
  rw [listTryFold_append]
  cases listTryFold f init xs with
  | break_ b => rfl
  | continue_ c' => exact listTryFold_singleton f c' x

@[simp] theorem listTryRFold_nil {T B C : Type} (f : C → T → ControlFlow B C) (init : C) :
    listTryRFold f init [] = .continue_ init := rfl

@[simp] theorem listTryRFold_singleton {T B C : Type} (f : C → T → ControlFlow B C) (init : C)
    (x : T) :
    listTryRFold f init [x] = f init x := by
  unfold listTryRFold
  rw [List.reverse_singleton, listTryFold_singleton]

theorem listTryRFold_snoc {T B C : Type} (f : C → T → ControlFlow B C) (init : C)
    (xs : List T) (x : T) :
    listTryRFold f init (xs ++ [x]) =
      match f init x with
      | .break_ b => .break_ b
      | .continue_ c' => listTryRFold f c' xs := by
  unfold listTryRFold
  simp [List.reverse_append]

theorem listTryRFold_append {T B C : Type} (f : C → T → ControlFlow B C) (init : C)
    (xs ys : List T) :
    listTryRFold f init (xs ++ ys) =
      (listTryRFold f init ys).bindContinue (fun c' => listTryRFold f c' xs) := by
  unfold listTryRFold
  rw [List.reverse_append, listTryFold_append]

theorem listTryRFold_cons {T B C : Type} (f : C → T → ControlFlow B C) (init : C)
    (x : T) (xs : List T) :
    listTryRFold f init (x :: xs) =
      (listTryRFold f init xs).bindContinue (fun c' => f c' x) := by
  unfold listTryRFold
  rw [List.reverse_cons, listTryFold_snoc]

theorem listTryFold_reverse {T B C : Type} (f : C → T → ControlFlow B C) (init : C)
    (xs : List T) :
    listTryFold f init xs.reverse = listTryRFold f init xs := rfl

theorem listTryRFold_reverse {T B C : Type} (f : C → T → ControlFlow B C) (init : C)
    (xs : List T) :
    listTryRFold f init xs.reverse = listTryFold f init xs := by
  unfold listTryRFold
  rw [List.reverse_reverse]

theorem listTryFold_congr {T B C : Type} {f g : C → T → ControlFlow B C}
    {init : C} {xs : List T}
    (h : ∀ c x, x ∈ xs → f c x = g c x) :
    listTryFold f init xs = listTryFold g init xs := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [listTryFold_cons]
    rw [h init x List.mem_cons_self]
    cases g init x with
    | break_ b => rfl
    | continue_ c' =>
      exact ih (fun c y hy => h c y (List.mem_cons_of_mem x hy))

theorem listTryFold_map_state {T B C₁ C₂ : Type}
    (f₁ : C₁ → T → ControlFlow B C₁) (f₂ : C₂ → T → ControlFlow B C₂)
    (g : C₁ → C₂)
    (h : ∀ c x, (f₁ c x).mapContinue g = f₂ (g c) x)
    (init : C₁) (xs : List T) :
    (listTryFold f₁ init xs).mapContinue g = listTryFold f₂ (g init) xs := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [listTryFold_cons]
    have hstep := h init x
    cases hfx : f₁ init x with
    | break_ b =>
      rw [hfx] at hstep
      simp only [ControlFlow.mapContinue_break] at hstep ⊢
      rw [← hstep]
    | continue_ c' =>
      rw [hfx] at hstep
      simp only [ControlFlow.mapContinue_continue] at hstep
      rw [← hstep]
      exact ih c'

theorem listTryFold_mapBreak {T B₁ B₂ C : Type}
    (f : C → T → ControlFlow B₁ C) (h : B₁ → B₂) (init : C) (xs : List T) :
    (listTryFold f init xs).mapBreak h =
      listTryFold (fun c x => (f c x).mapBreak h) init xs := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [listTryFold_cons]
    cases f init x with
    | break_ b => rfl
    | continue_ c' => exact ih c'

/-! ## 4. Zero-Cost Adapter Fusion Laws -/

/-- Fusion for `Iterator::map`: folding over `xs.map g` composes `g` into the step function. -/
theorem listTryFold_map {T U B C : Type} (f : C → U → ControlFlow B C) (g : T → U)
    (init : C) (xs : List T) :
    listTryFold f init (xs.map g) = listTryFold (fun c x => f c (g x)) init xs := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, listTryFold_cons]
    cases f init (g x) with
    | break_ b => rfl
    | continue_ c' => exact ih c'

/-- Fusion for `Iterator::filter`: skipped elements leave the accumulator unchanged. -/
theorem listTryFold_filter {T B C : Type} (f : C → T → ControlFlow B C) (p : T → Bool)
    (init : C) (xs : List T) :
    listTryFold f init (xs.filter p) =
      listTryFold (fun c x => if p x then f c x else .continue_ c) init xs := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, listTryFold_cons]
    cases hpx : p x with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih init
    | true =>
      simp only [↓reduceIte, listTryFold_cons]
      cases f init x with
      | break_ b => rfl
      | continue_ c' => exact ih c'

/-- Fusion for `Iterator::filter_map`. -/
theorem listTryFold_filterMap {T U B C : Type} (f : C → U → ControlFlow B C)
    (g : T → Option U) (init : C) (xs : List T) :
    listTryFold f init (xs.filterMap g) =
      listTryFold
        (fun c x => match g x with | some y => f c y | none => .continue_ c)
        init xs := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons, listTryFold_cons]
    cases hgx : g x with
    | none => exact ih init
    | some y =>
      simp only [listTryFold_cons]
      cases f init y with
      | break_ b => rfl
      | continue_ c' => exact ih c'

/-- Fusion for `Iterator::flat_map`: outer fold runs an inner `listTryFold` per element. -/
theorem listTryFold_flatMap {T U B C : Type} (f : C → U → ControlFlow B C)
    (g : T → List U) (init : C) (xs : List T) :
    listTryFold f init (xs.flatMap g) =
      listTryFold (fun c x => listTryFold f c (g x)) init xs := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, listTryFold_append, listTryFold_cons]
    cases listTryFold f init (g x) with
    | break_ b => rfl
    | continue_ c' => exact ih c'

/-- Stateful fusion for `Iterator::enumerate` (`List.zipIdx`), retaining the final index. -/
theorem listTryFold_zipIdx_state {T B C : Type} (f : C → T × Nat → ControlFlow B C)
    (init : C) (xs : List T) (k : Nat) :
    listTryFold
      (fun (st : C × Nat) x => (f st.1 (x, st.2)).mapContinue (fun c' => (c', st.2 + 1)))
      (init, k) xs =
      (listTryFold f init (xs.zipIdx k)).mapContinue (fun c' => (c', k + xs.length)) := by
  induction xs generalizing init k with
  | nil => simp
  | cons x xs ih =>
    simp only [List.zipIdx_cons, listTryFold_cons, List.length_cons]
    cases f init (x, k) with
    | break_ b => rfl
    | continue_ c' =>
      simp only [ControlFlow.mapContinue_continue]
      rw [ih c' (k + 1)]
      have hlen : k + 1 + xs.length = k + (xs.length + 1) := by omega
      rw [hlen]

/-- Fusion for `Iterator::enumerate` (`List.zipIdx`). -/
theorem listTryFold_zipIdx {T B C : Type} (f : C → T × Nat → ControlFlow B C)
    (init : C) (xs : List T) (k : Nat) :
    listTryFold f init (xs.zipIdx k) =
      (listTryFold
        (fun (st : C × Nat) x => (f st.1 (x, st.2)).mapContinue (fun c' => (c', st.2 + 1)))
        (init, k) xs).mapContinue Prod.fst := by
  rw [listTryFold_zipIdx_state, ControlFlow.mapContinue_comp]
  exact (ControlFlow.mapContinue_id _).symm

/-- Stateful fusion for `Iterator::zip`, retaining the unconsumed suffix of `ys`. -/
theorem listTryFold_zip_state {T U B C : Type} (f : C → T × U → ControlFlow B C)
    (init : C) (xs : List T) (ys : List U) :
    listTryFold
      (fun (st : C × List U) x =>
        match st.2 with
        | [] => .continue_ (st.1, [])
        | y :: ys' => (f st.1 (x, y)).mapContinue (fun c' => (c', ys')))
      (init, ys) xs =
      (listTryFold f init (xs.zip ys)).mapContinue (fun c' => (c', ys.drop xs.length)) := by
  induction xs generalizing init ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [List.zip_nil_right, listTryFold_cons, List.drop_nil, listTryFold_nil]
      simpa using ih init []
    | cons y ys' =>
      simp only [List.zip_cons_cons, listTryFold_cons, List.length_cons, List.drop_succ_cons]
      cases f init (x, y) with
      | break_ b => rfl
      | continue_ c' =>
        simp only [ControlFlow.mapContinue_continue]
        exact ih c' ys'

/-- Fusion for `Iterator::zip` via a stateful fold consuming `ys` from the accumulator. -/
theorem listTryFold_zip {T U B C : Type} (f : C → T × U → ControlFlow B C)
    (init : C) (xs : List T) (ys : List U) :
    listTryFold f init (xs.zip ys) =
      (listTryFold
        (fun (st : C × List U) x =>
          match st.2 with
          | [] => .continue_ (st.1, [])
          | y :: ys' => (f st.1 (x, y)).mapContinue (fun c' => (c', ys')))
        (init, ys) xs).mapContinue Prod.fst := by
  rw [listTryFold_zip_state, ControlFlow.mapContinue_comp]
  exact (ControlFlow.mapContinue_id _).symm

/-- Short-circuiting fusion for `Iterator::zip`, breaking immediately when `ys` is exhausted. -/
theorem listTryFold_zip_shortCircuit {T U B C : Type} (f : C → T × U → ControlFlow B C)
    (init : C) (xs : List T) (ys : List U) :
    listTryFold f init (xs.zip ys) =
      match listTryFold
        (fun (st : C × List U) x =>
          match st.2 with
          | [] => .break_ (.continue_ st.1)
          | y :: ys' =>
            match f st.1 (x, y) with
            | .break_ b => .break_ (.break_ b)
            | .continue_ c' => .continue_ (c', ys'))
        (init, ys) xs with
      | .break_ cf => cf
      | .continue_ (c, _) => .continue_ c := by
  induction xs generalizing init ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys' =>
      simp only [List.zip_cons_cons, listTryFold_cons]
      cases f init (x, y) with
      | break_ b => rfl
      | continue_ c' => exact ih c' ys'

/-- Short-circuiting fusion for `Iterator::take`: counts down `rem`, breaking as soon as the
budget reaches `0` (matching Rust `Take::try_fold` without polling past the `n`-th element). -/
theorem listTryFold_take {T B C : Type} (f : C → T → ControlFlow B C)
    (init : C) (n : Nat) (xs : List T) :
    listTryFold f init (xs.take n) =
      match listTryFold
        (fun (st : C × Nat) x =>
          match st.2 with
          | 0 => .break_ (.continue_ st.1)
          | rem + 1 =>
            match f st.1 x with
            | .break_ b => .break_ (.break_ b)
            | .continue_ c' =>
              if rem = 0 then .break_ (.continue_ c') else .continue_ (c', rem))
        (init, n) xs with
      | .break_ cf => cf
      | .continue_ (c, _) => .continue_ c := by
  induction xs generalizing init n with
  | nil => simp
  | cons x xs ih =>
    cases n with
    | zero => simp
    | succ rem =>
      simp only [List.take_succ_cons, listTryFold_cons]
      cases f init x with
      | break_ b => rfl
      | continue_ c' =>
        by_cases hrem : rem = 0
        · subst hrem; simp
        · simp only [hrem, ↓reduceIte]
          exact ih c' rem

/-- Stateful fusion for `Iterator::drop`, retaining the remaining skip count `n - xs.length`. -/
theorem listTryFold_drop_state {T B C : Type} (f : C → T → ControlFlow B C)
    (init : C) (n : Nat) (xs : List T) :
    listTryFold
      (fun (st : C × Nat) x =>
        match st.2 with
        | 0 => (f st.1 x).mapContinue (fun c' => (c', 0))
        | rem + 1 => .continue_ (st.1, rem))
      (init, n) xs =
      (listTryFold f init (xs.drop n)).mapContinue (fun c' => (c', n - xs.length)) := by
  induction xs generalizing init n with
  | nil => simp
  | cons x xs ih =>
    cases n with
    | zero =>
      simp only [List.drop_zero, listTryFold_cons, Nat.zero_sub]
      cases f init x with
      | break_ b => rfl
      | continue_ c' =>
        simp only [ControlFlow.mapContinue_continue]
        simpa using ih c' 0
    | succ rem =>
      simp only [List.drop_succ_cons, listTryFold_cons, List.length_cons, Nat.succ_sub_succ]
      exact ih init rem

/-- Fusion for `Iterator::drop` (`Iterator::skip`). -/
theorem listTryFold_drop {T B C : Type} (f : C → T → ControlFlow B C)
    (init : C) (n : Nat) (xs : List T) :
    listTryFold f init (xs.drop n) =
      (listTryFold
        (fun (st : C × Nat) x =>
          match st.2 with
          | 0 => (f st.1 x).mapContinue (fun c' => (c', 0))
          | rem + 1 => .continue_ (st.1, rem))
        (init, n) xs).mapContinue Prod.fst := by
  rw [listTryFold_drop_state, ControlFlow.mapContinue_comp]
  exact (ControlFlow.mapContinue_id _).symm

/-- Fusion for `Iterator::chain` (concatenation of two iterators). -/
theorem listTryFold_chain {T B C : Type} (f : C → T → ControlFlow B C) (init : C)
    (xs ys : List T) :
    listTryFold f init (xs ++ ys) =
      (listTryFold f init xs).bindContinue (fun c' => listTryFold f c' ys) :=
  listTryFold_append f init xs ys

/-- Pure model of `slice::chunks(n)` (returns `[]` when `n = 0`). -/
@[expose] def listChunks {T : Type} (n : Nat) : List T → List (List T)
  | [] => []
  | x :: xs =>
    if _ : n = 0 then []
    else (x :: xs).take n :: listChunks n ((x :: xs).drop n)
termination_by l => l.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

@[simp] theorem listChunks_nil {T : Type} (n : Nat) :
    listChunks n ([] : List T) = [] := by
  simp [listChunks]

@[simp] theorem listChunks_zero {T : Type} (xs : List T) :
    listChunks 0 xs = [] := by
  cases xs <;> simp [listChunks]

theorem listChunks_eq_cons {T : Type} (n : Nat) (hn : 0 < n) {xs : List T} (hxs : xs ≠ []) :
    listChunks n xs = xs.take n :: listChunks n (xs.drop n) := by
  cases xs with
  | nil => exact absurd rfl hxs
  | cons x xs' =>
    have hne : n ≠ 0 := by omega
    rw [listChunks]
    simp [hne]

theorem listChunks_flatten {T : Type} (n : Nat) (hn : 0 < n) (xs : List T) :
    (listChunks n xs).flatten = xs := by
  match xs with
  | [] => simp
  | x :: xs' =>
    rw [listChunks_eq_cons n hn (List.cons_ne_nil x xs'), List.flatten_cons]
    have ih := listChunks_flatten n hn ((x :: xs').drop n)
    rw [ih, List.take_append_drop]
termination_by xs.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

/-- Step unfolding for `listTryFold` over `listChunks n xs`. -/
theorem listTryFold_chunks_cons {T B C : Type} (f : C → List T → ControlFlow B C)
    (init : C) (n : Nat) (hn : 0 < n) {xs : List T} (hxs : xs ≠ []) :
    listTryFold f init (listChunks n xs) =
      (f init (xs.take n)).bindContinue (fun c' => listTryFold f c' (listChunks n (xs.drop n))) := by
  rw [listChunks_eq_cons n hn hxs, listTryFold_cons_bind]

/-- Chunk-fusion law: folding each chunk with `listTryFold f` equals folding `xs` directly. -/
theorem listTryFold_chunks {T B C : Type} (f : C → T → ControlFlow B C)
    (init : C) (n : Nat) (hn : 0 < n) (xs : List T) :
    listTryFold (fun c chunk => listTryFold f c chunk) init (listChunks n xs) =
      listTryFold f init xs := by
  calc listTryFold (fun c chunk => listTryFold f c chunk) init (listChunks n xs)
      = listTryFold f init ((listChunks n xs).flatMap id) :=
          (listTryFold_flatMap f id init (listChunks n xs)).symm
    _ = listTryFold f init xs := by
          rw [List.flatMap_id, listChunks_flatten n hn xs]

/-- Pure model of `slice::windows(n)` (sliding contiguous windows of exact length `n`;
returns `[]` when `n = 0` or `xs.length < n`). -/
@[expose] def listWindows {T : Type} (n : Nat) : List T → List (List T)
  | [] => []
  | x :: xs =>
    if n = 0 then []
    else if (x :: xs).length < n then []
    else (x :: xs).take n :: listWindows n xs

@[simp] theorem listWindows_nil {T : Type} (n : Nat) :
    listWindows n ([] : List T) = [] := rfl

@[simp] theorem listWindows_zero {T : Type} (xs : List T) :
    listWindows 0 xs = [] := by
  cases xs <;> simp [listWindows]

theorem listWindows_of_lt {T : Type} (n : Nat) {xs : List T} (h : xs.length < n) :
    listWindows n xs = [] := by
  cases xs with
  | nil => rfl
  | cons x xs' =>
    have hne : n ≠ 0 := by simp only [List.length_cons] at h; omega
    simp only [listWindows, hne, h, ↓reduceIte]

theorem listWindows_length {T : Type} (n : Nat) (hn : 0 < n) (xs : List T) :
    (listWindows n xs).length = if xs.length < n then 0 else xs.length - n + 1 := by
  induction xs with
  | nil =>
    simp [hn]
  | cons x xs ih =>
    have hne : n ≠ 0 := by omega
    simp only [listWindows, hne, ↓reduceIte, List.length_cons]
    by_cases hlt : xs.length + 1 < n
    · simp [hlt]
    · simp only [hlt, ↓reduceIte, List.length_cons, ih]
      split <;> omega

theorem listWindows_eq_range_map {T : Type} (n : Nat) (hn : 0 < n) (xs : List T) :
    listWindows n xs =
      (List.range (if xs.length < n then 0 else xs.length - n + 1)).map
        (fun i => (xs.drop i).take n) := by
  induction xs with
  | nil =>
    simp [hn]
  | cons x xs ih =>
    have hne : n ≠ 0 := by omega
    simp only [listWindows, hne, ↓reduceIte, List.length_cons]
    by_cases hlt : xs.length + 1 < n
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      have hpos : xs.length + 1 - n + 1 = (if xs.length < n then 0 else xs.length - n + 1) + 1 := by
        split <;> omega
      rw [hpos, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [List.drop_zero, Function.comp_def, List.drop_succ_cons]
      rw [← ih]

/-- Step unfolding for `listTryFold` over `listWindows n (x :: xs)`. -/
theorem listTryFold_windows_cons {T B C : Type} (f : C → List T → ControlFlow B C)
    (init : C) (n : Nat) (hn : 0 < n) (x : T) (xs : List T)
    (hlen : n ≤ (x :: xs).length) :
    listTryFold f init (listWindows n (x :: xs)) =
      (f init ((x :: xs).take n)).bindContinue (fun c' => listTryFold f c' (listWindows n xs)) := by
  have hne : n ≠ 0 := by omega
  have hnotlt : ¬ (x :: xs).length < n := by omega
  simp only [listWindows, hne, hnotlt, ↓reduceIte, listTryFold_cons_bind]

/-- Indexed fusion law for `slice::windows(n)`: folding over all sliding windows equals
folding over window start offsets `0 .. xs.length - n`. -/
theorem listTryFold_windows {T B C : Type} (f : C → List T → ControlFlow B C)
    (init : C) (n : Nat) (hn : 0 < n) (xs : List T) :
    listTryFold f init (listWindows n xs) =
      listTryFold (fun c i => f c ((xs.drop i).take n)) init
        (List.range (if xs.length < n then 0 else xs.length - n + 1)) := by
  rw [listWindows_eq_range_map n hn xs, listTryFold_map]

/-! ## 5. Standard Rust Iterator Consumer Specializations -/

/-- Specialization for `Iterator::fold` (and `Iterator::for_each` with `C = Unit`). -/
theorem listTryFold_eq_foldl {T B C : Type} (g : C → T → C) (init : C) (xs : List T) :
    listTryFold (B := B) (fun c x => .continue_ (g c x)) init xs =
      .continue_ (xs.foldl g init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [listTryFold_cons, List.foldl_cons]
    exact ih (g init x)

/-- Specialization for `Iterator::find`. -/
theorem listTryFold_find? {T : Type} (p : T → Bool) (xs : List T) :
    (listTryFold (fun _ x => if p x then .break_ x else .continue_ ()) () xs).breakValue? =
      xs.find? p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [listTryFold_cons, List.find?_cons]
    cases p x with
    | false => exact ih
    | true => rfl

/-- Specialization for `Iterator::any`. -/
theorem listTryFold_any {T : Type} (p : T → Bool) (xs : List T) :
    (listTryFold (fun _ x => if p x then .break_ () else .continue_ ()) () xs).isBreak =
      xs.any p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [listTryFold_cons, List.any_cons]
    cases p x with
    | false => simpa using ih
    | true => rfl

/-- Specialization for `Iterator::all`. -/
theorem listTryFold_all {T : Type} (p : T → Bool) (xs : List T) :
    (listTryFold (fun _ x => if p x then .continue_ () else .break_ ()) () xs).isContinue =
      xs.all p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [listTryFold_cons, List.all_cons]
    cases p x with
    | false => rfl
    | true => simpa using ih

/-- Generalized `Iterator::position` starting from offset `k`. -/
theorem listTryFold_position_from {T : Type} (p : T → Bool) (k : Nat) (xs : List T) :
    (listTryFold (fun i x => if p x then .break_ i else .continue_ (i + 1)) k xs).breakValue? =
      (xs.findIdx? p).map (k + ·) := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
    simp only [listTryFold_cons, List.findIdx?_cons]
    cases p x with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (k + 1), Option.map_map]
      congr 1
      funext i
      dsimp only [Function.comp_def]
      omega

/-- Specialization for `Iterator::position`. -/
theorem listTryFold_position {T : Type} (p : T → Bool) (xs : List T) :
    (listTryFold (fun i x => if p x then .break_ i else .continue_ (i + 1)) 0 xs).breakValue? =
      xs.findIdx? p := by
  rw [listTryFold_position_from]
  simp

/-- Specialization for `Iterator::count`. -/
theorem listTryFold_count {T B : Type} (k : Nat) (xs : List T) :
    listTryFold (B := B) (fun n _ => .continue_ (n + 1)) k xs =
      .continue_ (k + xs.length) := by
  induction xs generalizing k with
  | nil => simp
  | cons _ xs ih =>
    simp only [listTryFold_cons, List.length_cons]
    rw [ih (k + 1)]
    congr 1
    omega

/-- Specialization for `Iterator::collect` appending elements onto `acc0`. -/
theorem listTryFold_collect {T B : Type} (acc0 xs : List T) :
    listTryFold (B := B) (fun acc x => .continue_ (acc ++ [x])) acc0 xs =
      .continue_ (acc0 ++ xs) := by
  induction xs generalizing acc0 with
  | nil => simp
  | cons x xs ih =>
    simp only [listTryFold_cons]
    rw [ih (acc0 ++ [x]), List.append_assoc, List.singleton_append]

/-- Specialization for reverse-cons collection (prepending elements onto `acc0`). -/
theorem listTryFold_collect_rev {T B : Type} (acc0 xs : List T) :
    listTryFold (B := B) (fun acc x => .continue_ (x :: acc)) acc0 xs =
      .continue_ (xs.reverse ++ acc0) := by
  induction xs generalizing acc0 with
  | nil => simp
  | cons x xs ih =>
    simp only [listTryFold_cons, List.reverse_cons]
    rw [ih (x :: acc0), List.append_assoc, List.singleton_append]

/-- Corollary: reverse-cons collection from `[]` followed by `List.reverse` yields `xs`. -/
theorem listTryFold_collect_rev_nil {T B : Type} (xs : List T) :
    (listTryFold (B := B) (fun acc x => .continue_ (x :: acc)) [] xs).mapContinue List.reverse =
      .continue_ xs := by
  rw [listTryFold_collect_rev]
  simp

/-- Generalized short-circuiting `Option` collection with initial prefix `acc0`. -/
theorem listTryFold_tryCollect_option_acc {T U : Type} (f : T → Option U)
    (acc0 : List U) (xs : List T) :
    (listTryFold
      (fun acc x => match f x with | none => .break_ () | some y => .continue_ (acc ++ [y]))
      acc0 xs).continueValue? =
      (xs.mapM f).map (acc0 ++ ·) := by
  induction xs generalizing acc0 with
  | nil => simp
  | cons x xs ih =>
    simp only [listTryFold_cons, List.mapM_cons]
    cases hfx : f x with
    | none => rfl
    | some y =>
      simp only [bind, Option.bind_some]
      rw [ih (acc0 ++ [y])]
      cases xs.mapM f with
      | none => rfl
      | some ys =>
        simp only [Option.map_some, List.append_assoc, List.singleton_append]
        rfl

/-- Specialization for short-circuiting `Option` `Iterator::try_collect` (`List.mapM`). -/
theorem listTryFold_tryCollect_option {T U : Type} (f : T → Option U) (xs : List T) :
    (listTryFold
      (fun acc x => match f x with | none => .break_ () | some y => .continue_ (acc ++ [y]))
      [] xs).continueValue? = xs.mapM f := by
  rw [listTryFold_tryCollect_option_acc]
  simp

/-- Generalized short-circuiting `Except` collection with initial prefix `acc0`. -/
theorem listTryFold_tryCollect_except_acc {T U E : Type} (f : T → Except E U)
    (acc0 : List U) (xs : List T) :
    (listTryFold
      (fun acc x => match f x with | .error e => .break_ e | .ok y => .continue_ (acc ++ [y]))
      acc0 xs).toExcept =
      (xs.mapM f).map (acc0 ++ ·) := by
  induction xs generalizing acc0 with
  | nil => simp [pure, Except.pure, Except.map]
  | cons x xs ih =>
    simp only [listTryFold_cons, List.mapM_cons]
    cases hfx : f x with
    | error e => rfl
    | ok y =>
      simp only [bind, Except.bind]
      rw [ih (acc0 ++ [y])]
      cases xs.mapM f with
      | error e => rfl
      | ok ys =>
        simp [pure, Except.pure, Except.map, List.append_assoc]

/-- Specialization for short-circuiting `Except` `Iterator::try_collect` (`List.mapM`). -/
theorem listTryFold_tryCollect_except {T U E : Type} (f : T → Except E U) (xs : List T) :
    (listTryFold
      (fun acc x => match f x with | .error e => .break_ e | .ok y => .continue_ (acc ++ [y]))
      [] xs).toExcept = xs.mapM f := by
  rw [listTryFold_tryCollect_except_acc]
  cases xs.mapM f <;> simp [Except.map]

end VerifiedLibraries.RustStd.Pure
