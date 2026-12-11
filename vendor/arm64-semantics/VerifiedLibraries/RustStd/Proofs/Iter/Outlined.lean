/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Proofs.Pure.IterPure
public import VerifiedLibraries.RustStd.Proofs.Containers.ElemRep
public import VerifiedLibraries.RustStd.Proofs.Iter.Cursor
public import VerifiedLibraries.RustStd.Proofs.Iter.LoopRules

/-!
# Outlined `Iterator::next` / `DoubleEndedIterator::next_back` Contracts (`VerifiedLibraries.RustStd.Proofs.Iter.Outlined`)

AAPCS64 specification combinators and loop-induction bridges for outlined Rust iterator methods:

1. **Standard AAPCS64 `Option` / `Result` return encodings**: `iterRetOptionNonNull64`,
   `iterRetOptionSlice`, `iterRetOptionU64`, `iterRetOptionU32`, `iterRetOptionU8`,
   `iterRetResultU64`, `iterRetResultU32`, and `iterRetResultU8`.
2. **Outlined `Iterator::next` / `next_back` / `sret` `AbiSpec` combinators & contract bundles**:
   `iterNextAbiSpec`, `iterNextBackAbiSpec`, `iterNextSretAbiSpec` (each with `FrameX16` and
   `FrameX30` lemmas), together with `OutlinedIterContract`, `OutlinedDoubleEndedIterContract`,
   and `OutlinedIterSretContract`.
3. **Loop-induction bridges**: `reaches_outlined_iter_try_fold`,
   `reaches_outlined_iter_try_rfold`, and `reaches_outlined_iter_sret_try_fold`, composing
   outlined `next` / `next_back` calls with `reaches_iter_try_fold` and `reaches_iter_try_rfold`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep VerifiedLibraries.RustStd.Pure

/-! ## 1. Standard AAPCS64 `Option` / `Result` Return Encodings -/

/-- Niche-encoded `Option<&T>` / `Option<&mut T>` / `Option<Box<T>>` / `Option<NonNull<T>>` return
    in `X0` (`none` iff `x0 = 0`, `some x` iff `x0 ≠ 0` with `itemRep rb'.x0 x`). -/
@[expose] def iterRetOptionNonNull64 {T : Type}
    (itemRep : BitVec 64 → T → SepProp) (rb' : MachineRegs) : Option T → SepProp
  | none => ⌜rb'.x0 = 0#64⌝
  | some x => ⌜rb'.x0 ≠ 0#64⌝ ∗ itemRep rb'.x0 x

@[simp] theorem iterRetOptionNonNull64_none {T : Type} (itemRep : BitVec 64 → T → SepProp)
    (rb' : MachineRegs) : iterRetOptionNonNull64 itemRep rb' none = ⌜rb'.x0 = 0#64⌝ := rfl

@[simp] theorem iterRetOptionNonNull64_some {T : Type} (itemRep : BitVec 64 → T → SepProp)
    (rb' : MachineRegs) (x : T) :
    iterRetOptionNonNull64 itemRep rb' (some x) = (⌜rb'.x0 ≠ 0#64⌝ ∗ itemRep rb'.x0 x) := rfl

/-- Niche-encoded `Option<&[U]>` / `Option<&str>` fat-pointer return in `(X0, X1)`
    (`none` iff `x0 = 0`, `some x` iff `x0 ≠ 0` with `sliceRep rb'.x0 rb'.x1 x`). -/
@[expose] def iterRetOptionSlice {T : Type}
    (sliceRep : BitVec 64 → BitVec 64 → T → SepProp) (rb' : MachineRegs) : Option T → SepProp
  | none => ⌜rb'.x0 = 0#64⌝
  | some x => ⌜rb'.x0 ≠ 0#64⌝ ∗ sliceRep rb'.x0 rb'.x1 x

@[simp] theorem iterRetOptionSlice_none {T : Type}
    (sliceRep : BitVec 64 → BitVec 64 → T → SepProp) (rb' : MachineRegs) :
    iterRetOptionSlice sliceRep rb' none = ⌜rb'.x0 = 0#64⌝ := rfl

@[simp] theorem iterRetOptionSlice_some {T : Type}
    (sliceRep : BitVec 64 → BitVec 64 → T → SepProp) (rb' : MachineRegs) (x : T) :
    iterRetOptionSlice sliceRep rb' (some x) = (⌜rb'.x0 ≠ 0#64⌝ ∗ sliceRep rb'.x0 rb'.x1 x) := rfl

/-- `ScalarPair` `Option<u64>` / `Option<i64>` / `Option<usize>` return in `(X0, X1)`. -/
@[expose] def iterRetOptionU64 (rb' : MachineRegs) : Option (BitVec 64) → SepProp
  | none => ⌜rb'.x0 = 0#64⌝
  | some v => ⌜rb'.x0 = 1#64 ∧ rb'.x1 = v⌝

@[simp] theorem iterRetOptionU64_none (rb' : MachineRegs) :
    iterRetOptionU64 rb' none = ⌜rb'.x0 = 0#64⌝ := rfl
@[simp] theorem iterRetOptionU64_some (rb' : MachineRegs) (v : BitVec 64) :
    iterRetOptionU64 rb' (some v) = ⌜rb'.x0 = 1#64 ∧ rb'.x1 = v⌝ := rfl

/-- `ScalarPair` `Option<u32>` / `Option<i32>` return in `(X0, W1)`. -/
@[expose] def iterRetOptionU32 (rb' : MachineRegs) : Option (BitVec 32) → SepProp
  | none => ⌜rb'.x0 = 0#64⌝
  | some v => ⌜rb'.x0 = 1#64 ∧ rb'.x1.truncate 32 = v⌝

@[simp] theorem iterRetOptionU32_none (rb' : MachineRegs) :
    iterRetOptionU32 rb' none = ⌜rb'.x0 = 0#64⌝ := rfl
@[simp] theorem iterRetOptionU32_some (rb' : MachineRegs) (v : BitVec 32) :
    iterRetOptionU32 rb' (some v) = ⌜rb'.x0 = 1#64 ∧ rb'.x1.truncate 32 = v⌝ := rfl

/-- `ScalarPair` `Option<u8>` / `Option<i8>` return in `(X0, W1[7:0])`. -/
@[expose] def iterRetOptionU8 (rb' : MachineRegs) : Option (BitVec 8) → SepProp
  | none => ⌜rb'.x0 = 0#64⌝
  | some v => ⌜rb'.x0 = 1#64 ∧ rb'.x1.truncate 8 = v⌝

@[simp] theorem iterRetOptionU8_none (rb' : MachineRegs) :
    iterRetOptionU8 rb' none = ⌜rb'.x0 = 0#64⌝ := rfl
@[simp] theorem iterRetOptionU8_some (rb' : MachineRegs) (v : BitVec 8) :
    iterRetOptionU8 rb' (some v) = ⌜rb'.x0 = 1#64 ∧ rb'.x1.truncate 8 = v⌝ := rfl

/-- `ScalarPair` `Result<u64, u64>` return in `(X0, X1)` (`0` = `Ok`, `1` = `Err`). -/
@[expose] def iterRetResultU64 (rb' : MachineRegs) : Except (BitVec 64) (BitVec 64) → SepProp
  | .ok v => ⌜rb'.x0 = 0#64 ∧ rb'.x1 = v⌝
  | .error e => ⌜rb'.x0 = 1#64 ∧ rb'.x1 = e⌝

@[simp] theorem iterRetResultU64_ok (rb' : MachineRegs) (v : BitVec 64) :
    iterRetResultU64 rb' (.ok v) = ⌜rb'.x0 = 0#64 ∧ rb'.x1 = v⌝ := rfl
@[simp] theorem iterRetResultU64_error (rb' : MachineRegs) (e : BitVec 64) :
    iterRetResultU64 rb' (.error e) = ⌜rb'.x0 = 1#64 ∧ rb'.x1 = e⌝ := rfl

/-- `ScalarPair` `Result<u32, u32>` return in `(X0, W1)` (`0` = `Ok`, `1` = `Err`). -/
@[expose] def iterRetResultU32 (rb' : MachineRegs) : Except (BitVec 32) (BitVec 32) → SepProp
  | .ok v => ⌜rb'.x0 = 0#64 ∧ rb'.x1.truncate 32 = v⌝
  | .error e => ⌜rb'.x0 = 1#64 ∧ rb'.x1.truncate 32 = e⌝

@[simp] theorem iterRetResultU32_ok (rb' : MachineRegs) (v : BitVec 32) :
    iterRetResultU32 rb' (.ok v) = ⌜rb'.x0 = 0#64 ∧ rb'.x1.truncate 32 = v⌝ := rfl
@[simp] theorem iterRetResultU32_error (rb' : MachineRegs) (e : BitVec 32) :
    iterRetResultU32 rb' (.error e) = ⌜rb'.x0 = 1#64 ∧ rb'.x1.truncate 32 = e⌝ := rfl

/-- `ScalarPair` `Result<u8, u8>` return in `(X0, W1[7:0])` (`0` = `Ok`, `1` = `Err`). -/
@[expose] def iterRetResultU8 (rb' : MachineRegs) : Except (BitVec 8) (BitVec 8) → SepProp
  | .ok v => ⌜rb'.x0 = 0#64 ∧ rb'.x1.truncate 8 = v⌝
  | .error e => ⌜rb'.x0 = 1#64 ∧ rb'.x1.truncate 8 = e⌝

@[simp] theorem iterRetResultU8_ok (rb' : MachineRegs) (v : BitVec 8) :
    iterRetResultU8 rb' (.ok v) = ⌜rb'.x0 = 0#64 ∧ rb'.x1.truncate 8 = v⌝ := rfl
@[simp] theorem iterRetResultU8_error (rb' : MachineRegs) (e : BitVec 8) :
    iterRetResultU8 rb' (.error e) = ⌜rb'.x0 = 1#64 ∧ rb'.x1.truncate 8 = e⌝ := rfl

/-! ## 2. Outlined `Iterator::next`, `next_back`, & `sret` `AbiSpec` Combinators -/

/-- Postcondition helper for `Iterator::next`: leaves `iterRep selfPtr []` with `retItem rb' none`
    when exhausted, or advances to `iterRep selfPtr rest` with `retItem rb' (some x)`. -/
@[expose] def iterNextPost {T : Type}
    (iterRep : BitVec 64 → List T → SepProp) (retItem : MachineRegs → Option T → SepProp)
    (selfPtr : BitVec 64) (rb' : MachineRegs) : List T → SepProp
  | [] => iterRep selfPtr [] ∗ retItem rb' none
  | x :: rest => iterRep selfPtr rest ∗ retItem rb' (some x)

@[simp] theorem iterNextPost_nil {T : Type} (iterRep : BitVec 64 → List T → SepProp)
    (retItem : MachineRegs → Option T → SepProp) (selfPtr : BitVec 64) (rb' : MachineRegs) :
    iterNextPost iterRep retItem selfPtr rb' [] = (iterRep selfPtr [] ∗ retItem rb' none) := rfl

@[simp] theorem iterNextPost_cons {T : Type} (iterRep : BitVec 64 → List T → SepProp)
    (retItem : MachineRegs → Option T → SepProp) (selfPtr : BitVec 64) (rb' : MachineRegs)
    (x : T) (rest : List T) :
    iterNextPost iterRep retItem selfPtr rb' (x :: rest) =
      (iterRep selfPtr rest ∗ retItem rb' (some x)) := rfl

/-- AAPCS64 `AbiSpec` for an outlined `Iterator::next(&mut self) -> Option<T>` taking `selfPtr`
    in `X0` and returning `Option<T>` encoded by `retItem`. -/
@[expose] def iterNextAbiSpec {T : Type}
    (iterRep : BitVec 64 → List T → SepProp) (retItem : MachineRegs → Option T → SepProp)
    (stackNeed : Nat) (selfPtr : BitVec 64) (rem : List T) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜rb.x0 = selfPtr⌝ ∗ iterRep selfPtr rem
  post := fun _ rb' => iterNextPost iterRep retItem selfPtr rb' rem

#derive_abi_frames iterNextAbiSpec

/-- Postcondition helper for `DoubleEndedIterator::next_back`: consumes the last element of `rem`
    (`rem.dropLast` and `rem.getLast?`). -/
@[expose] def iterNextBackPost {T : Type}
    (iterRep : BitVec 64 → List T → SepProp) (retItem : MachineRegs → Option T → SepProp)
    (selfPtr : BitVec 64) (rb' : MachineRegs) (rem : List T) : SepProp :=
  iterRep selfPtr rem.dropLast ∗ retItem rb' rem.getLast?

@[simp] theorem iterNextBackPost_nil {T : Type} (iterRep : BitVec 64 → List T → SepProp)
    (retItem : MachineRegs → Option T → SepProp) (selfPtr : BitVec 64) (rb' : MachineRegs) :
    iterNextBackPost iterRep retItem selfPtr rb' [] =
      (iterRep selfPtr [] ∗ retItem rb' none) := rfl

@[simp] theorem iterNextBackPost_singleton {T : Type} (iterRep : BitVec 64 → List T → SepProp)
    (retItem : MachineRegs → Option T → SepProp) (selfPtr : BitVec 64) (rb' : MachineRegs)
    (x : T) :
    iterNextBackPost iterRep retItem selfPtr rb' [x] =
      (iterRep selfPtr [] ∗ retItem rb' (some x)) := rfl

@[simp] theorem iterNextBackPost_snoc {T : Type} (iterRep : BitVec 64 → List T → SepProp)
    (retItem : MachineRegs → Option T → SepProp) (selfPtr : BitVec 64) (rb' : MachineRegs)
    (init : List T) (x : T) :
    iterNextBackPost iterRep retItem selfPtr rb' (init ++ [x]) =
      (iterRep selfPtr init ∗ retItem rb' (some x)) := by
  simp [iterNextBackPost]

/-- AAPCS64 `AbiSpec` for an outlined `DoubleEndedIterator::next_back(&mut self) -> Option<T>`
    taking `selfPtr` in `X0` and returning `Option<T>` encoded by `retItem`. -/
@[expose] def iterNextBackAbiSpec {T : Type}
    (iterRep : BitVec 64 → List T → SepProp) (retItem : MachineRegs → Option T → SepProp)
    (stackNeed : Nat) (selfPtr : BitVec 64) (rem : List T) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜rb.x0 = selfPtr⌝ ∗ iterRep selfPtr rem
  post := fun _ rb' => iterNextBackPost iterRep retItem selfPtr rb' rem

#derive_abi_frames iterNextBackAbiSpec

/-- Postcondition helper for an `x8` `sret`-returning `Iterator::next` writing `Option<T>` into
    caller-allocated buffer `sretPtr`. -/
@[expose] def iterNextSretPost {T : Type}
    (iterRep : BitVec 64 → List T → SepProp) (sretItem : BitVec 64 → Option T → SepProp)
    (selfPtr sretPtr : BitVec 64) : List T → SepProp
  | [] => iterRep selfPtr [] ∗ sretItem sretPtr none
  | x :: rest => iterRep selfPtr rest ∗ sretItem sretPtr (some x)

@[simp] theorem iterNextSretPost_nil {T : Type} (iterRep : BitVec 64 → List T → SepProp)
    (sretItem : BitVec 64 → Option T → SepProp) (selfPtr sretPtr : BitVec 64) :
    iterNextSretPost iterRep sretItem selfPtr sretPtr [] =
      (iterRep selfPtr [] ∗ sretItem sretPtr none) := rfl

@[simp] theorem iterNextSretPost_cons {T : Type} (iterRep : BitVec 64 → List T → SepProp)
    (sretItem : BitVec 64 → Option T → SepProp) (selfPtr sretPtr : BitVec 64)
    (x : T) (rest : List T) :
    iterNextSretPost iterRep sretItem selfPtr sretPtr (x :: rest) =
      (iterRep selfPtr rest ∗ sretItem sretPtr (some x)) := rfl

/-- AAPCS64 `x8` `sret` `AbiSpec` for an outlined large-item `Iterator::next(&mut self) -> Option<T>`
    built on `AbiSpec.sretUninit`: takes `selfPtr` in `X0`, uninitialized `sretSize`-byte output
    buffer at `sretPtr` in `X8`, and writes `sretItem sretPtr (rem.head?)`. -/
@[expose] def iterNextSretAbiSpec {T : Type}
    (iterRep : BitVec 64 → List T → SepProp) (sretSize : Nat)
    (sretItem : BitVec 64 → Option T → SepProp) (stackNeed : Nat)
    (selfPtr sretPtr : BitVec 64) (rem : List T) : AbiSpec :=
  AbiSpec.sretUninit stackNeed sretSize
    (fun rb => ⌜rb.x0 = selfPtr ∧ rb.x8 = sretPtr⌝ ∗ iterRep selfPtr rem)
    (fun _ _ _ => iterNextSretPost iterRep sretItem selfPtr sretPtr rem)

#derive_abi_frames iterNextSretAbiSpec

/-- Higher-order AAPCS64 contract bundle for an outlined `Iterator::next` subroutine at `nextPc`. -/
structure OutlinedIterContract {T : Type}
    (iterRep : BitVec 64 → List T → SepProp) (retItem : MachineRegs → Option T → SepProp)
    (onExit : ProcessOutcome → Prop) (ctx : SepProp)
    (nextPc : BitVec 64) (stackNeed : Nat) : Prop where
  call_ok : ∀ (selfPtr : BitVec 64) (rem : List T),
    AbiCallOk onExit nextPc ctx (iterNextAbiSpec iterRep retItem stackNeed selfPtr rem)

theorem OutlinedIterContract.mono_ctx {T : Type}
    {iterRep : BitVec 64 → List T → SepProp} {retItem : MachineRegs → Option T → SepProp}
    {onExit : ProcessOutcome → Prop} {ctx ctx' : SepProp} {nextPc : BitVec 64} {stackNeed : Nat}
    (hctx : ctx' ⊢ ctx)
    (h : OutlinedIterContract iterRep retItem onExit ctx nextPc stackNeed) :
    OutlinedIterContract iterRep retItem onExit ctx' nextPc stackNeed :=
  ⟨fun selfPtr rem => (h.call_ok selfPtr rem).mono_ctx hctx⟩

theorem OutlinedIterContract.mono_stackNeed {T : Type}
    {iterRep : BitVec 64 → List T → SepProp} {retItem : MachineRegs → Option T → SepProp}
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} {nextPc : BitVec 64}
    {stackNeed stackNeed' : Nat} (hneed : stackNeed ≤ stackNeed')
    (h : OutlinedIterContract iterRep retItem onExit ctx nextPc stackNeed) :
    OutlinedIterContract iterRep retItem onExit ctx nextPc stackNeed' :=
  ⟨fun selfPtr rem => (h.call_ok selfPtr rem).mono_stackNeed hneed⟩

/-- Higher-order AAPCS64 contract bundle for an outlined `DoubleEndedIterator`, extending
    `OutlinedIterContract` with `next_back` at `nextBackPc`. -/
structure OutlinedDoubleEndedIterContract {T : Type}
    (iterRep : BitVec 64 → List T → SepProp) (retItem : MachineRegs → Option T → SepProp)
    (onExit : ProcessOutcome → Prop) (ctx : SepProp)
    (nextPc : BitVec 64) (stackNeed : Nat)
    (nextBackPc : BitVec 64) (nextBackStackNeed : Nat) : Prop
    extends OutlinedIterContract iterRep retItem onExit ctx nextPc stackNeed where
  call_back_ok : ∀ (selfPtr : BitVec 64) (rem : List T),
    AbiCallOk onExit nextBackPc ctx
      (iterNextBackAbiSpec iterRep retItem nextBackStackNeed selfPtr rem)

theorem OutlinedDoubleEndedIterContract.mono_ctx {T : Type}
    {iterRep : BitVec 64 → List T → SepProp} {retItem : MachineRegs → Option T → SepProp}
    {onExit : ProcessOutcome → Prop} {ctx ctx' : SepProp}
    {nextPc : BitVec 64} {stackNeed : Nat} {nextBackPc : BitVec 64} {nextBackStackNeed : Nat}
    (hctx : ctx' ⊢ ctx)
    (h : OutlinedDoubleEndedIterContract iterRep retItem onExit ctx
      nextPc stackNeed nextBackPc nextBackStackNeed) :
    OutlinedDoubleEndedIterContract iterRep retItem onExit ctx'
      nextPc stackNeed nextBackPc nextBackStackNeed :=
  ⟨h.toOutlinedIterContract.mono_ctx hctx,
    fun selfPtr rem => (h.call_back_ok selfPtr rem).mono_ctx hctx⟩

/-- Higher-order AAPCS64 contract bundle for an outlined `x8` `sret`-returning `Iterator::next`
    subroutine at `nextPc`. -/
structure OutlinedIterSretContract {T : Type}
    (iterRep : BitVec 64 → List T → SepProp) (sretSize : Nat)
    (sretItem : BitVec 64 → Option T → SepProp)
    (onExit : ProcessOutcome → Prop) (ctx : SepProp)
    (nextPc : BitVec 64) (stackNeed : Nat) : Prop where
  call_ok : ∀ (selfPtr sretPtr : BitVec 64) (rem : List T),
    AbiCallOk onExit nextPc ctx
      (iterNextSretAbiSpec iterRep sretSize sretItem stackNeed selfPtr sretPtr rem)

theorem OutlinedIterSretContract.mono_ctx {T : Type}
    {iterRep : BitVec 64 → List T → SepProp} {sretSize : Nat}
    {sretItem : BitVec 64 → Option T → SepProp}
    {onExit : ProcessOutcome → Prop} {ctx ctx' : SepProp} {nextPc : BitVec 64} {stackNeed : Nat}
    (hctx : ctx' ⊢ ctx)
    (h : OutlinedIterSretContract iterRep sretSize sretItem onExit ctx nextPc stackNeed) :
    OutlinedIterSretContract iterRep sretSize sretItem onExit ctx' nextPc stackNeed :=
  ⟨fun selfPtr sretPtr rem => (h.call_ok selfPtr sretPtr rem).mono_ctx hctx⟩

/-! ## 3. Bridges from Outlined `Iterator::next` / `next_back` to `reaches_iter_try_fold` -/

private theorem entails_insert_pure {φ : Prop} {P Q : SepProp} (hφ : φ) (h : (⌜φ⌝ ∗ P) ⊢ Q) :
    P ⊢ Q := by
  have hp : P ⊢ (⌜φ⌝ ∗ P) := by
    have h' := pure_sepConj_intro_right (P := P) (Q := P) hφ (by sep_perm)
    rw [sepConj_pure_swap] at h'
    exact h'
  exact Entails.trans hp h

private theorem reaches_elim_pure_mid {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B : SepProp} {φ : Prop} {post : BitVec 64 → SepProp}
    (h : φ → Reaches onExit pc (A ∗ B) post) :
    Reaches onExit pc (A ∗ ⌜φ⌝ ∗ B) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left h)

private theorem reaches_bind_target_exists2 {α β : Type _}
    {onExit : ProcessOutcome → Prop} {pc target : BitVec 64}
    {ctx P : SepProp} [SepPersistent ctx] {Φ : α → β → SepProp} {post : BitVec 64 → SepProp}
    (h1 : Reaches onExit pc (ctx ∗ P) (fun pc' => ⌜pc' = target⌝ ∗ ∃ₛ a b, Φ a b))
    (h2 : ∀ a b, Reaches onExit target (ctx ∗ Φ a b) post) :
    Reaches onExit pc (ctx ∗ P) post := by
  refine Reaches.dupl_pers ?_
  refine Reaches.bind (Reaches.frame_left ctx h1) fun pc1 => ?_
  refine reaches_elim_pure_mid ?_
  rintro rfl
  rw [sepExists_sepConj_right]
  refine Reaches.exists_left fun a => ?_
  rw [sepExists_sepConj_right]
  exact Reaches.exists_left (h2 a)

private theorem reaches_bind_abi_call
    {onExit : ProcessOutcome → Prop} {entry afterPc : BitVec 64}
    {ctx frame : SepProp} [SepPersistent ctx]
    {spec : AbiSpec} {rbCall : MachineRegs} {cap : Nat} {post : BitVec 64 → SepProp}
    (hsp : rbCall.spAligned = true) (hcap : spec.stackNeed ≤ cap) (hx30 : rbCall.x30 = afterPc)
    (hok : AbiCallOk onExit entry ctx spec)
    (hcont : ∀ rbRet, CalleeSavedPreserved rbCall rbRet →
      Reaches onExit afterPc
        (ctx ∗ regsOwn rbRet ∗ StackBelow rbCall.sp cap ∗ spec.post rbCall rbRet ∗ frame) post) :
    Reaches onExit entry
      (ctx ∗ regsOwn rbCall ∗ StackBelow rbCall.sp cap ∗ spec.pre rbCall ∗ frame) post := by
  refine Reaches.dupl_pers ?_
  refine Reaches.mono_pre
    (by sep_perm :
      (ctx ∗ ctx ∗ regsOwn rbCall ∗ StackBelow rbCall.sp cap ∗ spec.pre rbCall ∗ frame) ⊢
      ((ctx ∗ regsOwn rbCall ∗ StackBelow rbCall.sp cap ∗ spec.pre rbCall) ∗ (ctx ∗ frame))) ?_
  refine Reaches.bind (Reaches.frame (ctx ∗ frame) (hok rbCall cap (mod16_of_spAligned hsp) hcap))
    fun pc1 => ?_
  refine Reaches.mono_pre
    (by sep_perm :
      ((⌜pc1 = rbCall.x30⌝ ∗ ∃ₛ rbRet, ⌜CalleeSavedPreserved rbCall rbRet⌝ ∗
          regsOwn rbRet ∗ StackBelow rbCall.sp cap ∗ spec.post rbCall rbRet) ∗ (ctx ∗ frame)) ⊢
      (⌜pc1 = rbCall.x30⌝ ∗
        (∃ₛ rbRet, ⌜CalleeSavedPreserved rbCall rbRet⌝ ∗
          regsOwn rbRet ∗ StackBelow rbCall.sp cap ∗ spec.post rbCall rbRet) ∗ (ctx ∗ frame))) ?_
  refine Reaches.pure_left ?_
  rintro rfl
  rw [hx30, sepExists_sepConj_left]
  refine Reaches.exists_left fun rbRet => ?_
  refine Reaches.mono_pre
    (by sep_perm :
      ((⌜CalleeSavedPreserved rbCall rbRet⌝ ∗
          regsOwn rbRet ∗ StackBelow rbCall.sp cap ∗ spec.post rbCall rbRet) ∗ (ctx ∗ frame)) ⊢
      (⌜CalleeSavedPreserved rbCall rbRet⌝ ∗
        (ctx ∗ regsOwn rbRet ∗ StackBelow rbCall.sp cap ∗ spec.post rbCall rbRet ∗ frame))) ?_
  exact Reaches.pure_left (hcont rbRet)

private theorem reaches_outlined_call_step
    {onExit : ProcessOutcome → Prop} {loopPc callPc afterPc : BitVec 64}
    {ctx P_rem : SepProp} [SepPersistent ctx]
    {stackNeed : Nat} {selfPtr : BitVec 64}
    {postCall : MachineRegs → MachineRegs → SepProp}
    {accInv callFrame : MachineRegs → SepProp} {post : BitVec 64 → SepProp} {rb : MachineRegs}
    (hPre : Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ P_rem ∗ accInv rb)
      (fun pc' => ⌜pc' = callPc⌝ ∗ ∃ₛ rbCall cap,
        ⌜rbCall.x0 = selfPtr ∧ rbCall.spAligned = true ∧
          stackNeed ≤ cap ∧ rbCall.x30 = afterPc⌝ ∗
        regsOwn rbCall ∗ StackBelow rbCall.sp cap ∗ P_rem ∗ callFrame rbCall))
    (hCall : AbiCallOk onExit callPc ctx
      { stackNeed := stackNeed
        pre := fun rbCall => ⌜rbCall.x0 = selfPtr⌝ ∗ P_rem
        post := postCall })
    (hAfter : ∀ rbCall rbRet cap,
      rbCall.x0 = selfPtr → rbCall.spAligned = true → stackNeed ≤ cap →
      rbCall.x30 = afterPc → CalleeSavedPreserved rbCall rbRet →
      Reaches onExit afterPc
        (ctx ∗ regsOwn rbRet ∗ StackBelow rbCall.sp cap ∗ postCall rbCall rbRet ∗ callFrame rbCall)
        post) :
    Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ P_rem ∗ accInv rb) post := by
  refine reaches_bind_target_exists2 hPre fun rbCall cap => ?_
  refine reaches_elim_pure_mid fun ⟨hx0, hsp, hcap, hx30⟩ => ?_
  have hpre :
      (ctx ∗ regsOwn rbCall ∗ StackBelow rbCall.sp cap ∗ P_rem ∗ callFrame rbCall) ⊢
      (ctx ∗ regsOwn rbCall ∗ StackBelow rbCall.sp cap ∗
        (⌜rbCall.x0 = selfPtr⌝ ∗ P_rem) ∗ callFrame rbCall) :=
    entails_insert_pure hx0 (by sep_perm)
  exact Reaches.mono_pre hpre
    (reaches_bind_abi_call hsp hcap hx30 hCall fun rbRet hcs =>
      hAfter rbCall rbRet cap hx0 hsp hcap hx30 hcs)

private theorem reaches_outlined_sret_call_step
    {onExit : ProcessOutcome → Prop} {loopPc callPc afterPc : BitVec 64}
    {ctx P_rem : SepProp} [SepPersistent ctx]
    {stackNeed sretSize : Nat} {selfPtr sretPtr : BitVec 64} {postCall : SepProp}
    {accInv callFrame : MachineRegs → SepProp} {post : BitVec 64 → SepProp} {rb : MachineRegs}
    (hPre : Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ P_rem ∗ accInv rb)
      (fun pc' => ⌜pc' = callPc⌝ ∗ ∃ₛ rbCall cap,
        ⌜rbCall.x0 = selfPtr ∧ rbCall.x8 = sretPtr ∧ rbCall.spAligned = true ∧
          stackNeed ≤ cap ∧ rbCall.x30 = afterPc⌝ ∗
        regsOwn rbCall ∗ StackBelow rbCall.sp cap ∗ ptsToUninit sretPtr sretSize ∗
        P_rem ∗ callFrame rbCall))
    (hCall : AbiCallOk onExit callPc ctx
      (AbiSpec.sretUninit stackNeed sretSize
        (fun rbCall => ⌜rbCall.x0 = selfPtr ∧ rbCall.x8 = sretPtr⌝ ∗ P_rem)
        (fun _ _ _ => postCall)))
    (hAfter : ∀ rbCall rbRet cap,
      rbCall.x0 = selfPtr → rbCall.x8 = sretPtr → rbCall.spAligned = true → stackNeed ≤ cap →
      rbCall.x30 = afterPc → CalleeSavedPreserved rbCall rbRet →
      Reaches onExit afterPc
        (ctx ∗ regsOwn rbRet ∗ StackBelow rbCall.sp cap ∗ postCall ∗ callFrame rbCall) post) :
    Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ P_rem ∗ accInv rb) post := by
  refine reaches_bind_target_exists2 hPre fun rbCall cap => ?_
  refine reaches_elim_pure_mid fun ⟨hx0, hx8, hsp, hcap, hx30⟩ => ?_
  have hpre :
      (ctx ∗ regsOwn rbCall ∗ StackBelow rbCall.sp cap ∗ ptsToUninit sretPtr sretSize ∗
        P_rem ∗ callFrame rbCall) ⊢
      (ctx ∗ regsOwn rbCall ∗ StackBelow rbCall.sp cap ∗
        (ptsToUninit rbCall.x8 sretSize ∗
          (⌜rbCall.x0 = selfPtr ∧ rbCall.x8 = sretPtr⌝ ∗ P_rem) ∗ emp) ∗
        callFrame rbCall) := by
    rw [hx8]
    exact entails_insert_pure (And.intro hx0 (rfl : sretPtr = sretPtr)) (by sep_perm)
  refine Reaches.mono_pre hpre ?_
  refine reaches_bind_abi_call hsp hcap hx30 hCall fun rbRet hcs => ?_
  refine Reaches.mono_pre (by dsimp [AbiSpec.sretUninit]; sep_perm) ?_
  exact hAfter rbCall rbRet cap hx0 hx8 hsp hcap hx30 hcs

/-- Loop-induction bridge composing an outlined `Iterator::next` contract (`OutlinedIterContract`)
    with `reaches_iter_try_fold`: splits each loop iteration into pre-call setup reaching `nextPc`
    (`hPreCall`), automatic invocation of `hNext.call_ok`, and post-call handling of `none`
    (`hAfterNone`) and `some x` (`hAfterSome`) at `afterNextPc`, concluding
    `donePost (listTryFold f c rem)`. -/
theorem reaches_outlined_iter_try_fold {T B C : Type}
    (onExit : ProcessOutcome → Prop) (loopPc nextPc afterNextPc : BitVec 64)
    (ctx : SepProp) [SepPersistent ctx]
    (iterRep : BitVec 64 → List T → SepProp) (retItem : MachineRegs → Option T → SepProp)
    (stackNeed : Nat) (selfPtr : BitVec 64)
    (hNext : OutlinedIterContract iterRep retItem onExit ctx nextPc stackNeed)
    (accInv callFrame : C → MachineRegs → SepProp)
    (donePost : ControlFlow B C → BitVec 64 → SepProp)
    (f : C → T → ControlFlow B C)
    (hPreCall : ∀ c rem rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ iterRep selfPtr rem ∗ accInv c rb)
        (fun pc' => ⌜pc' = nextPc⌝ ∗ ∃ₛ rbCall cap,
          ⌜rbCall.x0 = selfPtr ∧ rbCall.spAligned = true ∧
            stackNeed ≤ cap ∧ rbCall.x30 = afterNextPc⌝ ∗
          regsOwn rbCall ∗ StackBelow rbCall.sp cap ∗ iterRep selfPtr rem ∗ callFrame c rbCall))
    (hAfterNone : ∀ c rbCall rbRet cap,
      rbCall.x0 = selfPtr → rbCall.spAligned = true → stackNeed ≤ cap →
      rbCall.x30 = afterNextPc → CalleeSavedPreserved rbCall rbRet →
      Reaches onExit afterNextPc
        (ctx ∗ regsOwn rbRet ∗ StackBelow rbCall.sp cap ∗
          iterRep selfPtr [] ∗ retItem rbRet none ∗ callFrame c rbCall)
        (donePost (.continue_ c)))
    (hAfterSome : ∀ c x rest rbCall rbRet cap,
      rbCall.x0 = selfPtr → rbCall.spAligned = true → stackNeed ≤ cap →
      rbCall.x30 = afterNextPc → CalleeSavedPreserved rbCall rbRet →
      Reaches onExit afterNextPc
        (ctx ∗ regsOwn rbRet ∗ StackBelow rbCall.sp cap ∗
          iterRep selfPtr rest ∗ retItem rbRet (some x) ∗ callFrame c rbCall)
        (fun pc' =>
          match f c x with
          | .break_ b => donePost (.break_ b) pc'
          | .continue_ c' =>
              ⌜pc' = loopPc⌝ ∗ ∃ₛ rb', regsOwn rb' ∗ iterRep selfPtr rest ∗ accInv c' rb')) :
    ∀ (rem : List T) (c : C) (rb : MachineRegs),
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ iterRep selfPtr rem ∗ accInv c rb)
        (donePost (listTryFold f c rem)) := by
  refine reaches_iter_try_fold onExit loopPc ctx
    (fun c rem rb => iterRep selfPtr rem ∗ accInv c rb) donePost f ?_ ?_
  · intro c rb
    refine reaches_outlined_call_step (hPreCall c [] rb) (hNext.call_ok selfPtr [])
      fun rbCall rbRet cap hx0 hsp hcap hx30 hcs => ?_
    refine Reaches.mono_pre (by dsimp [iterNextPost]; sep_perm) ?_
    exact hAfterNone c rbCall rbRet cap hx0 hsp hcap hx30 hcs
  · intro c x rest rb
    refine reaches_outlined_call_step (hPreCall c (x :: rest) rb) (hNext.call_ok selfPtr (x :: rest))
      fun rbCall rbRet cap hx0 hsp hcap hx30 hcs => ?_
    refine Reaches.mono_pre (by dsimp [iterNextPost]; sep_perm) ?_
    exact hAfterSome c x rest rbCall rbRet cap hx0 hsp hcap hx30 hcs

/-- Reverse loop-induction bridge composing an outlined `DoubleEndedIterator::next_back` contract
    with `reaches_iter_try_rfold`, concluding `donePost (listTryRFold f c rem)`. -/
theorem reaches_outlined_iter_try_rfold {T B C : Type}
    (onExit : ProcessOutcome → Prop) (loopPc nextPc nextBackPc afterBackPc : BitVec 64)
    (ctx : SepProp) [SepPersistent ctx]
    (iterRep : BitVec 64 → List T → SepProp) (retItem : MachineRegs → Option T → SepProp)
    (stackNeed nextBackStackNeed : Nat) (selfPtr : BitVec 64)
    (hIter : OutlinedDoubleEndedIterContract iterRep retItem onExit ctx
      nextPc stackNeed nextBackPc nextBackStackNeed)
    (accInv callFrame : C → MachineRegs → SepProp)
    (donePost : ControlFlow B C → BitVec 64 → SepProp)
    (f : C → T → ControlFlow B C)
    (hPreCall : ∀ c rem rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ iterRep selfPtr rem ∗ accInv c rb)
        (fun pc' => ⌜pc' = nextBackPc⌝ ∗ ∃ₛ rbCall cap,
          ⌜rbCall.x0 = selfPtr ∧ rbCall.spAligned = true ∧
            nextBackStackNeed ≤ cap ∧ rbCall.x30 = afterBackPc⌝ ∗
          regsOwn rbCall ∗ StackBelow rbCall.sp cap ∗ iterRep selfPtr rem ∗ callFrame c rbCall))
    (hAfterNone : ∀ c rbCall rbRet cap,
      rbCall.x0 = selfPtr → rbCall.spAligned = true → nextBackStackNeed ≤ cap →
      rbCall.x30 = afterBackPc → CalleeSavedPreserved rbCall rbRet →
      Reaches onExit afterBackPc
        (ctx ∗ regsOwn rbRet ∗ StackBelow rbCall.sp cap ∗
          iterRep selfPtr [] ∗ retItem rbRet none ∗ callFrame c rbCall)
        (donePost (.continue_ c)))
    (hAfterSome : ∀ c init x rbCall rbRet cap,
      rbCall.x0 = selfPtr → rbCall.spAligned = true → nextBackStackNeed ≤ cap →
      rbCall.x30 = afterBackPc → CalleeSavedPreserved rbCall rbRet →
      Reaches onExit afterBackPc
        (ctx ∗ regsOwn rbRet ∗ StackBelow rbCall.sp cap ∗
          iterRep selfPtr init ∗ retItem rbRet (some x) ∗ callFrame c rbCall)
        (fun pc' =>
          match f c x with
          | .break_ b => donePost (.break_ b) pc'
          | .continue_ c' =>
              ⌜pc' = loopPc⌝ ∗ ∃ₛ rb', regsOwn rb' ∗ iterRep selfPtr init ∗ accInv c' rb')) :
    ∀ (rem : List T) (c : C) (rb : MachineRegs),
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ iterRep selfPtr rem ∗ accInv c rb)
        (donePost (listTryRFold f c rem)) := by
  refine reaches_iter_try_rfold onExit loopPc ctx
    (fun c rem rb => iterRep selfPtr rem ∗ accInv c rb) donePost f ?_ ?_
  · intro c rb
    refine reaches_outlined_call_step (hPreCall c [] rb) (hIter.call_back_ok selfPtr [])
      fun rbCall rbRet cap hx0 hsp hcap hx30 hcs => ?_
    refine Reaches.mono_pre (by simp only [iterNextBackPost_nil]; sep_perm) ?_
    exact hAfterNone c rbCall rbRet cap hx0 hsp hcap hx30 hcs
  · intro c init x rb
    refine reaches_outlined_call_step (hPreCall c (init ++ [x]) rb)
      (hIter.call_back_ok selfPtr (init ++ [x]))
      fun rbCall rbRet cap hx0 hsp hcap hx30 hcs => ?_
    refine Reaches.mono_pre (by simp only [iterNextBackPost_snoc]; sep_perm) ?_
    exact hAfterSome c init x rbCall rbRet cap hx0 hsp hcap hx30 hcs

/-- Loop-induction bridge composing an outlined `x8` `sret`-returning `Iterator::next` contract
    (`OutlinedIterSretContract`) with `reaches_iter_try_fold`. -/
theorem reaches_outlined_iter_sret_try_fold {T B C : Type}
    (onExit : ProcessOutcome → Prop) (loopPc nextPc afterNextPc : BitVec 64)
    (ctx : SepProp) [SepPersistent ctx]
    (iterRep : BitVec 64 → List T → SepProp) (sretSize : Nat)
    (sretItem : BitVec 64 → Option T → SepProp) (stackNeed : Nat) (selfPtr sretPtr : BitVec 64)
    (hNext : OutlinedIterSretContract iterRep sretSize sretItem onExit ctx nextPc stackNeed)
    (accInv callFrame : C → MachineRegs → SepProp)
    (donePost : ControlFlow B C → BitVec 64 → SepProp)
    (f : C → T → ControlFlow B C)
    (hPreCall : ∀ c rem rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ iterRep selfPtr rem ∗ accInv c rb)
        (fun pc' => ⌜pc' = nextPc⌝ ∗ ∃ₛ rbCall cap,
          ⌜rbCall.x0 = selfPtr ∧ rbCall.x8 = sretPtr ∧ rbCall.spAligned = true ∧
            stackNeed ≤ cap ∧ rbCall.x30 = afterNextPc⌝ ∗
          regsOwn rbCall ∗ StackBelow rbCall.sp cap ∗ ptsToUninit sretPtr sretSize ∗
          iterRep selfPtr rem ∗ callFrame c rbCall))
    (hAfterNone : ∀ c rbCall rbRet cap,
      rbCall.x0 = selfPtr → rbCall.x8 = sretPtr → rbCall.spAligned = true → stackNeed ≤ cap →
      rbCall.x30 = afterNextPc → CalleeSavedPreserved rbCall rbRet →
      Reaches onExit afterNextPc
        (ctx ∗ regsOwn rbRet ∗ StackBelow rbCall.sp cap ∗
          iterRep selfPtr [] ∗ sretItem sretPtr none ∗ callFrame c rbCall)
        (donePost (.continue_ c)))
    (hAfterSome : ∀ c x rest rbCall rbRet cap,
      rbCall.x0 = selfPtr → rbCall.x8 = sretPtr → rbCall.spAligned = true → stackNeed ≤ cap →
      rbCall.x30 = afterNextPc → CalleeSavedPreserved rbCall rbRet →
      Reaches onExit afterNextPc
        (ctx ∗ regsOwn rbRet ∗ StackBelow rbCall.sp cap ∗
          iterRep selfPtr rest ∗ sretItem sretPtr (some x) ∗ callFrame c rbCall)
        (fun pc' =>
          match f c x with
          | .break_ b => donePost (.break_ b) pc'
          | .continue_ c' =>
              ⌜pc' = loopPc⌝ ∗ ∃ₛ rb', regsOwn rb' ∗ iterRep selfPtr rest ∗ accInv c' rb')) :
    ∀ (rem : List T) (c : C) (rb : MachineRegs),
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ iterRep selfPtr rem ∗ accInv c rb)
        (donePost (listTryFold f c rem)) := by
  refine reaches_iter_try_fold onExit loopPc ctx
    (fun c rem rb => iterRep selfPtr rem ∗ accInv c rb) donePost f ?_ ?_
  · intro c rb
    refine reaches_outlined_sret_call_step (hPreCall c [] rb) (hNext.call_ok selfPtr sretPtr [])
      fun rbCall rbRet cap hx0 hx8 hsp hcap hx30 hcs => ?_
    refine Reaches.mono_pre (by dsimp [iterNextSretPost]; sep_perm) ?_
    exact hAfterNone c rbCall rbRet cap hx0 hx8 hsp hcap hx30 hcs
  · intro c x rest rb
    refine reaches_outlined_sret_call_step (hPreCall c (x :: rest) rb)
      (hNext.call_ok selfPtr sretPtr (x :: rest))
      fun rbCall rbRet cap hx0 hx8 hsp hcap hx30 hcs => ?_
    refine Reaches.mono_pre (by dsimp [iterNextSretPost]; sep_perm) ?_
    exact hAfterSome c x rest rbCall rbRet cap hx0 hx8 hsp hcap hx30 hcs

end VerifiedLibraries.RustStd

end
