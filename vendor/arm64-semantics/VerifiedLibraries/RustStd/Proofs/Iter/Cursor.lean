/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Proofs.Focus
public import VerifiedLibraries.RustStd.Proofs.Containers.ElemRep

/-!
# Higher-Order Iterator Cursor Predicates (`VerifiedLibraries.RustStd.Proofs.Iter.Cursor`)

Unified separation-logic cursor predicates over arbitrary element representations
`elemRep : BitVec 64 → T → SepProp`, supporting forward (`next`), double-ended (`next_back` /
`rev`), exact-size (`len`), owning (`Vec::IntoIter` / `Drain` + drop), concrete mutable-borrow
zipper (`slice::IterMut`), and chunked (`slice::Chunks`) loops:

1. `SliceIterAt`, `SliceIterLenAt`, and `SliceIterZstAt`: shared / read-only slice cursors
   covering pointer-pair `(cur, endPtr)`, countdown `(cur, len)`, and ZST counter loops.
2. `VecIntoIterAt`: owning `Vec::IntoIter` / `Drain` cursor with forward/back stepping and full
   uninit reclamation for `__rust_dealloc`.
3. `SliceIterMutAt` and `SliceIterMutDEAt`: zero-wand concrete prefix and double-ended 3-way
   zipper cursors for mutable slice iteration, plus a `ContainerFocus` bridge.
4. `ChunksIterAt`: chunked slice cursor (`slice::Chunks`) carving `rem.take chunkLen` slices.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep

/-! ## Private Pointer-Arithmetic & Separation Helpers -/

private theorem bv64_add_sub_cancel (x y : BitVec 64) : x + y - y = x := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt; have hy := y.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add]
  omega

private theorem bv64_add_ofNat_add (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem bv64_add_ofNat_sub_right (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 (a + b) - BitVec.ofNat 64 b = p + BitVec.ofNat 64 a := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, bv64_add_sub_cancel]

private theorem bv64_sub_ofNat_add_cancel (p : BitVec 64) (a : Nat) :
    p - BitVec.ofNat 64 a + BitVec.ofNat 64 a = p :=
  BitVec.sub_add_cancel p (BitVec.ofNat 64 a)

private theorem bv64_toNat_add_ofNat {p : BitVec 64} {a : Nat} (h : p.toNat + a < 2 ^ 64) :
    (p + BitVec.ofNat 64 a).toNat = p.toNat + a := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem bv64_toNat_sub_self_add {p : BitVec 64} {a : Nat} (h : a < 2 ^ 64) :
    (p + BitVec.ofNat 64 a - p).toNat = a := by
  rw [BitVec.add_comm p, bv64_add_sub_cancel]
  simp only [BitVec.toNat_ofNat]; omega

private theorem bv64_eq_add_ofNat_iff_zero {p : BitVec 64} {a : Nat} (h : a < 2 ^ 64) :
    p = p + BitVec.ofNat 64 a ↔ a = 0 := by
  constructor
  · intro heq
    have hsub : (p + BitVec.ofNat 64 a - p).toNat = (p - p).toNat := by rw [← heq]
    rw [bv64_toNat_sub_self_add h, BitVec.sub_self] at hsub
    simpa using hsub
  · intro ha; subst ha; simp

private theorem bv64_ofNat_succ_sub_one (n : Nat) :
    BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
  have h1 : BitVec.ofNat 64 1 = 1#64 := rfl
  rw [BitVec.ofNat_add, h1, bv64_add_sub_cancel]

private theorem sep_split_wand {P A R Q W : SepProp}
    (hsplit : P ⊢ A ∗ R) (hclose : R ∗ Q ⊢ W) : P ⊢ A ∗ (Q -∗ W) :=
  Entails.trans hsplit (sepConj_mono_right _ (sepImp_intro hclose))

private theorem sep_bupd_frame_step {P A R B Q : SepProp}
    (hsplit : P ⊢ A ∗ R) (hupd : A ⊢ |==> B) (hpost : B ∗ R ⊢ Q) : P ⊢ |==> Q :=
  Entails.trans hsplit <|
  Entails.trans (sepConj_mono_left _ hupd) <|
  Entails.trans (bupd_frame_r _ _) (bupd_mono hpost)

/-! ## 1. Shared / Read-Only Slice Cursors (`SliceIterAt`, `SliceIterLenAt`, `SliceIterZstAt`) -/

/-- Pointer-pair slice iterator cursor `(cur, endPtr)` owning `rem` via `RustElemsAt`. -/
@[expose] def SliceIterAt {T : Type} (elemSize : Nat)
    (elemRep : BitVec 64 → T → SepProp) (cur endPtr : BitVec 64) (rem : List T) : SepProp :=
  ⌜endPtr = cur + BitVec.ofNat 64 (elemSize * rem.length) ∧
    cur.toNat + elemSize * rem.length < 2 ^ 63⌝ ∗
  RustElemsAt elemSize elemRep cur rem

/-- Introduce a `SliceIterAt` cursor from a `RustElemsAt` array. -/
theorem SliceIterAt.of_elems {T : Type} {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {cur endPtr : BitVec 64} {rem : List T}
    (hend : endPtr = cur + BitVec.ofNat 64 (elemSize * rem.length))
    (hbnd : cur.toNat + elemSize * rem.length < 2 ^ 63) :
    RustElemsAt elemSize elemRep cur rem ⊢ SliceIterAt elemSize elemRep cur endPtr rem :=
  pure_sepConj_intro_left ⟨hend, hbnd⟩ Entails.rfl

/-- Forget the cursor bounds and recover the underlying `RustElemsAt` array. -/
theorem SliceIterAt.to_elems {T : Type} {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {cur endPtr : BitVec 64} {rem : List T} :
    SliceIterAt elemSize elemRep cur endPtr rem ⊢ RustElemsAt elemSize elemRep cur rem :=
  sepConj_elim_right _ _

/-- For non-ZST elements (`0 < elemSize`), a `SliceIterAt` cursor is empty iff `cur = endPtr`. -/
theorem SliceIterAt.nil_iff_eq {T : Type} {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {cur endPtr : BitVec 64} {rem : List T} (helem : 0 < elemSize) :
    SliceIterAt elemSize elemRep cur endPtr rem ⊢ ⌜rem = [] ↔ cur = endPtr⌝ := by
  apply pure_sepConj_elim_left; rintro ⟨hend, hbnd⟩; apply pure_intro
  rw [hend, bv64_eq_add_ofNat_iff_zero (by omega)]
  constructor
  · intro h; subst h; simp
  · intro h
    rcases Nat.mul_eq_zero.mp h with h0 | h0
    · omega
    · exact List.eq_nil_of_length_eq_zero h0

/-- For non-ZST elements (`0 < elemSize`), a non-empty `SliceIterAt` satisfies `cur ≠ endPtr`. -/
theorem SliceIterAt.ne_of_cons {T : Type} {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {cur endPtr : BitVec 64} {x : T} {rest : List T} (helem : 0 < elemSize) :
    SliceIterAt elemSize elemRep cur endPtr (x :: rest) ⊢ ⌜cur ≠ endPtr⌝ := by
  refine Entails.trans (SliceIterAt.nil_iff_eq helem) (pure_elim fun hiff => pure_intro fun h => ?_)
  exact List.cons_ne_nil x rest (hiff.mpr h)

/-- Step a `SliceIterAt` cursor forward (`Iterator::next`), peeling the head element at `cur`. -/
theorem SliceIterAt.split_head {T : Type} {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {cur endPtr : BitVec 64} {x : T} {rest : List T} :
    SliceIterAt elemSize elemRep cur endPtr (x :: rest) ⊢
      elemRep cur x ∗
      SliceIterAt elemSize elemRep (cur + BitVec.ofNat 64 elemSize) endPtr rest := by
  unfold SliceIterAt
  apply pure_sepConj_elim_left; rintro ⟨hend, hbnd⟩
  simp only [List.length_cons, Nat.mul_succ, Nat.add_comm (elemSize * rest.length) elemSize] at hend hbnd
  have hend' : endPtr = (cur + BitVec.ofNat 64 elemSize) + BitVec.ofNat 64 (elemSize * rest.length) := by
    rw [bv64_add_ofNat_add, hend]
  have hbnd' : (cur + BitVec.ofNat 64 elemSize).toNat + elemSize * rest.length < 2 ^ 63 := by
    rw [bv64_toNat_add_ofNat (by omega)]; omega
  rw [RustElemsAt_cons]
  exact sepConj_mono_right _ (pure_sepConj_intro_left ⟨hend', hbnd'⟩ Entails.rfl)

/-- Step a `SliceIterAt` cursor backward (`DoubleEndedIterator::next_back`), peeling the last
    element at `endPtr - elemSize`. -/
theorem SliceIterAt.split_last {T : Type} {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {cur endPtr : BitVec 64} {init : List T} {x : T} :
    SliceIterAt elemSize elemRep cur endPtr (init ++ [x]) ⊢
      SliceIterAt elemSize elemRep cur (endPtr - BitVec.ofNat 64 elemSize) init ∗
      elemRep (endPtr - BitVec.ofNat 64 elemSize) x := by
  unfold SliceIterAt
  apply pure_sepConj_elim_left; rintro ⟨hend, hbnd⟩
  simp only [List.length_append, List.length_singleton, Nat.mul_succ] at hend hbnd
  have hlast : endPtr - BitVec.ofNat 64 elemSize = cur + BitVec.ofNat 64 (elemSize * init.length) := by
    rw [hend, bv64_add_ofNat_sub_right]
  rw [RustElemsAt_snoc, ← hlast]
  exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, by omega⟩ Entails.rfl)

/-- Exact byte-span invariant `(endPtr - cur).toNat = elemSize * rem.length` for
    `ExactSizeIterator::len`. -/
theorem SliceIterAt.exact_len {T : Type} {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {cur endPtr : BitVec 64} {rem : List T} :
    SliceIterAt elemSize elemRep cur endPtr rem ⊢
      ⌜(endPtr - cur).toNat = elemSize * rem.length⌝ := by
  apply pure_sepConj_elim_left; rintro ⟨hend, hbnd⟩; apply pure_intro
  rw [hend]; exact bv64_toNat_sub_self_add (by omega)

/-- Exact element count `(endPtr - cur).toNat / elemSize = rem.length` for non-ZST slices. -/
theorem SliceIterAt.exact_len_div {T : Type} {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {cur endPtr : BitVec 64} {rem : List T} (helem : 0 < elemSize) :
    SliceIterAt elemSize elemRep cur endPtr rem ⊢
      ⌜(endPtr - cur).toNat / elemSize = rem.length⌝ :=
  Entails.trans SliceIterAt.exact_len <|
    pure_elim fun h => pure_intro (by rw [h, Nat.mul_div_cancel_left _ helem])

/-- Covariance of `SliceIterAt` in the element representation `elemRep`. -/
theorem SliceIterAt.mono_elemRep {T : Type} {elemSize : Nat}
    {rep₁ rep₂ : BitVec 64 → T → SepProp} (hmono : ∀ p x, rep₁ p x ⊢ rep₂ p x)
    (cur endPtr : BitVec 64) (rem : List T) :
    SliceIterAt elemSize rep₁ cur endPtr rem ⊢ SliceIterAt elemSize rep₂ cur endPtr rem :=
  sepConj_mono_right _ (RustElemsAt_mono hmono cur rem)

/-- Countdown `(cur, len)` slice cursor matching LLVM `-O2` induction-variable loops. -/
@[expose] def SliceIterLenAt {T : Type} (elemSize : Nat)
    (elemRep : BitVec 64 → T → SepProp) (cur len : BitVec 64) (rem : List T) : SepProp :=
  ⌜len = BitVec.ofNat 64 rem.length ∧ cur.toNat + elemSize * rem.length < 2 ^ 63⌝ ∗
  RustElemsAt elemSize elemRep cur rem

/-- Introduce a `SliceIterLenAt` cursor from a `RustElemsAt` array. -/
theorem SliceIterLenAt.of_elems {T : Type} {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {cur len : BitVec 64} {rem : List T}
    (hlen : len = BitVec.ofNat 64 rem.length)
    (hbnd : cur.toNat + elemSize * rem.length < 2 ^ 63) :
    RustElemsAt elemSize elemRep cur rem ⊢ SliceIterLenAt elemSize elemRep cur len rem :=
  pure_sepConj_intro_left ⟨hlen, hbnd⟩ Entails.rfl

/-- Forget the countdown invariant and recover the underlying `RustElemsAt` array. -/
theorem SliceIterLenAt.to_elems {T : Type} {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {cur len : BitVec 64} {rem : List T} :
    SliceIterLenAt elemSize elemRep cur len rem ⊢ RustElemsAt elemSize elemRep cur rem :=
  sepConj_elim_right _ _

/-- Step a countdown `SliceIterLenAt` cursor forward (`cur + elemSize`, `len - 1`). -/
theorem SliceIterLenAt.split_head {T : Type} {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {cur len : BitVec 64} {x : T} {rest : List T} :
    SliceIterLenAt elemSize elemRep cur len (x :: rest) ⊢
      elemRep cur x ∗
      SliceIterLenAt elemSize elemRep (cur + BitVec.ofNat 64 elemSize) (len - 1#64) rest := by
  unfold SliceIterLenAt
  apply pure_sepConj_elim_left; rintro ⟨hlen, hbnd⟩
  simp only [List.length_cons, Nat.mul_succ] at hlen hbnd
  have hbnd' : (cur + BitVec.ofNat 64 elemSize).toNat + elemSize * rest.length < 2 ^ 63 := by
    rw [bv64_toNat_add_ofNat (by omega)]; omega
  rw [RustElemsAt_cons]
  exact sepConj_mono_right _
    (pure_sepConj_intro_left ⟨by rw [hlen, bv64_ofNat_succ_sub_one], hbnd'⟩ Entails.rfl)

/-- Step a countdown `SliceIterLenAt` cursor backward, peeling the last element and decrementing
    `len` by `1`. -/
theorem SliceIterLenAt.split_last {T : Type} {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {cur len : BitVec 64} {init : List T} {x : T} :
    SliceIterLenAt elemSize elemRep cur len (init ++ [x]) ⊢
      SliceIterLenAt elemSize elemRep cur (len - 1#64) init ∗
      elemRep (cur + BitVec.ofNat 64 (elemSize * init.length)) x := by
  unfold SliceIterLenAt
  apply pure_sepConj_elim_left; rintro ⟨hlen, hbnd⟩
  simp only [List.length_append, List.length_singleton, Nat.mul_succ] at hlen hbnd
  rw [RustElemsAt_snoc]
  exact sepConj_mono_left _
    (pure_sepConj_intro_left ⟨by rw [hlen, bv64_ofNat_succ_sub_one], by omega⟩ Entails.rfl)

/-- Convert a countdown `SliceIterLenAt` cursor into a pointer-pair `SliceIterAt` cursor. -/
theorem SliceIterLenAt.to_ptrEnd {T : Type} {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {cur len : BitVec 64} {rem : List T} :
    SliceIterLenAt elemSize elemRep cur len rem ⊢
      SliceIterAt elemSize elemRep cur (cur + BitVec.ofNat 64 elemSize * len) rem := by
  unfold SliceIterLenAt SliceIterAt
  apply pure_sepConj_elim_left; rintro ⟨hlen, hbnd⟩
  exact pure_sepConj_intro_left ⟨by rw [hlen, ← BitVec.ofNat_mul], hbnd⟩ Entails.rfl

/-- Convert a pointer-pair `SliceIterAt` cursor into a countdown `SliceIterLenAt` cursor. -/
theorem SliceIterLenAt.of_ptrEnd {T : Type} {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {cur endPtr : BitVec 64} {rem : List T} :
    SliceIterAt elemSize elemRep cur endPtr rem ⊢
      SliceIterLenAt elemSize elemRep cur (BitVec.ofNat 64 rem.length) rem := by
  unfold SliceIterAt SliceIterLenAt
  apply pure_sepConj_elim_left; rintro ⟨_, hbnd⟩
  exact pure_sepConj_intro_left ⟨rfl, hbnd⟩ Entails.rfl

/-- Zero-sized-type (ZST) `slice::Iter<T>` cursor where `ptr` stays fixed and `endPtr` steps by
    `1` per element as an integer counter with zero memory loads. -/
@[expose] def SliceIterZstAt {T : Type}
    (elemRep : BitVec 64 → T → SepProp) (ptr endPtr : BitVec 64) (rem : List T) : SepProp :=
  ⌜endPtr = ptr + BitVec.ofNat 64 rem.length ∧ ptr.toNat + rem.length < 2 ^ 63⌝ ∗
  RustElemsAt 0 elemRep ptr rem

/-- Introduce a `SliceIterZstAt` cursor from a zero-stride `RustElemsAt` array. -/
theorem SliceIterZstAt.of_elems {T : Type} {elemRep : BitVec 64 → T → SepProp}
    {ptr endPtr : BitVec 64} {rem : List T}
    (hend : endPtr = ptr + BitVec.ofNat 64 rem.length)
    (hbnd : ptr.toNat + rem.length < 2 ^ 63) :
    RustElemsAt 0 elemRep ptr rem ⊢ SliceIterZstAt elemRep ptr endPtr rem :=
  pure_sepConj_intro_left ⟨hend, hbnd⟩ Entails.rfl

/-- Recover the zero-stride `RustElemsAt` array from a `SliceIterZstAt` cursor. -/
theorem SliceIterZstAt.to_elems {T : Type} {elemRep : BitVec 64 → T → SepProp}
    {ptr endPtr : BitVec 64} {rem : List T} :
    SliceIterZstAt elemRep ptr endPtr rem ⊢ RustElemsAt 0 elemRep ptr rem :=
  sepConj_elim_right _ _

/-- A ZST `SliceIterZstAt` cursor is empty iff `ptr = endPtr`. -/
theorem SliceIterZstAt.nil_iff_eq {T : Type} {elemRep : BitVec 64 → T → SepProp}
    {ptr endPtr : BitVec 64} {rem : List T} :
    SliceIterZstAt elemRep ptr endPtr rem ⊢ ⌜rem = [] ↔ ptr = endPtr⌝ := by
  apply pure_sepConj_elim_left; rintro ⟨hend, hbnd⟩; apply pure_intro
  rw [hend, bv64_eq_add_ofNat_iff_zero (by omega)]
  exact List.length_eq_zero_iff.symm

/-- Step a ZST `SliceIterZstAt` cursor forward (`next`), decrementing `endPtr` by `1`. -/
theorem SliceIterZstAt.split_head {T : Type} {elemRep : BitVec 64 → T → SepProp}
    {ptr endPtr : BitVec 64} {x : T} {rest : List T} :
    SliceIterZstAt elemRep ptr endPtr (x :: rest) ⊢
      elemRep ptr x ∗ SliceIterZstAt elemRep ptr (endPtr - 1#64) rest := by
  unfold SliceIterZstAt
  apply pure_sepConj_elim_left; rintro ⟨hend, hbnd⟩
  simp only [List.length_cons] at hend hbnd
  have hend' : endPtr - 1#64 = ptr + BitVec.ofNat 64 rest.length := by
    have h1 : BitVec.ofNat 64 1 = 1#64 := rfl
    rw [hend, ← h1, bv64_add_ofNat_sub_right]
  rw [RustElemsAt_zst_cons]
  exact sepConj_mono_right _ (pure_sepConj_intro_left ⟨hend', by omega⟩ Entails.rfl)

/-- Step a ZST `SliceIterZstAt` cursor backward (`next_back`), decrementing `endPtr` by `1`. -/
theorem SliceIterZstAt.split_last {T : Type} {elemRep : BitVec 64 → T → SepProp}
    {ptr endPtr : BitVec 64} {init : List T} {x : T} :
    SliceIterZstAt elemRep ptr endPtr (init ++ [x]) ⊢
      SliceIterZstAt elemRep ptr (endPtr - 1#64) init ∗ elemRep ptr x := by
  unfold SliceIterZstAt
  apply pure_sepConj_elim_left; rintro ⟨hend, hbnd⟩
  simp only [List.length_append, List.length_singleton] at hend hbnd
  have hend' : endPtr - 1#64 = ptr + BitVec.ofNat 64 init.length := by
    have h1 : BitVec.ofNat 64 1 = 1#64 := rfl
    rw [hend, ← h1, bv64_add_ofNat_sub_right]
  rw [RustElemsAt_snoc]
  simp only [Nat.zero_mul, BitVec.add_zero]
  exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨hend', by omega⟩ Entails.rfl)

/-! ## 2. Owning `Vec::IntoIter` / `Drain` Cursor (`VecIntoIterAt`) -/

/-- Owning `Vec::IntoIter` / `Drain` cursor over buffer `bufPtr` of capacity `cap`, tracking
    `consumed` uninit prefix slots, active elements `rem` spanning `[cur, endPtr)`, uninit spare
    tail slots, and allocator `block` ownership (handling `cap = 0` dangling buffers uniformly). -/
@[expose] def VecIntoIterAt {T : Type} (block : BitVec 64 → Nat → SepProp)
    (elemSize : Nat) (elemRep : BitVec 64 → T → SepProp)
    (bufPtr cur endPtr : BitVec 64) (cap consumed : Nat) (rem : List T)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : SepProp :=
  if cap = 0 then
    ⌜consumed = 0 ∧ rem = [] ∧ cur = bufPtr ∧ endPtr = bufPtr ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat < 2 ^ 63⌝
  else
    ⌜consumed + rem.length ≤ cap ∧ elemSize * cap ≤ maxReq ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧ bufPtr.toNat + elemSize * cap < 2 ^ 63 ∧
      cur = bufPtr + BitVec.ofNat 64 (elemSize * consumed) ∧
      endPtr = cur + BitVec.ofNat 64 (elemSize * rem.length)⌝ ∗
    ptsToUninit bufPtr (elemSize * consumed) ∗
    RustElemsAt elemSize elemRep cur rem ∗
    ptsToUninit endPtr (elemSize * (cap - consumed - rem.length)) ∗
    block bufPtr (elemSize * cap)

@[simp] theorem VecIntoIterAt.zero_eq {T : Type} (block : BitVec 64 → Nat → SepProp)
    (elemSize : Nat) (elemRep : BitVec 64 → T → SepProp)
    (bufPtr cur endPtr : BitVec 64) (consumed : Nat) (rem : List T) (maxReq : Nat) :
    VecIntoIterAt block elemSize elemRep bufPtr cur endPtr 0 consumed rem maxReq =
      ⌜consumed = 0 ∧ rem = [] ∧ cur = bufPtr ∧ endPtr = bufPtr ∧
        bufPtr ≠ 0#64 ∧ bufPtr.toNat < 2 ^ 63⌝ := by
  simp [VecIntoIterAt]

theorem VecIntoIterAt.pos_eq {T : Type} {block : BitVec 64 → Nat → SepProp}
    {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {bufPtr cur endPtr : BitVec 64} {cap consumed : Nat} (hpos : 0 < cap)
    (rem : List T) {maxReq : Nat} :
    VecIntoIterAt block elemSize elemRep bufPtr cur endPtr cap consumed rem maxReq =
      (⌜consumed + rem.length ≤ cap ∧ elemSize * cap ≤ maxReq ∧
        bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧ bufPtr.toNat + elemSize * cap < 2 ^ 63 ∧
        cur = bufPtr + BitVec.ofNat 64 (elemSize * consumed) ∧
        endPtr = cur + BitVec.ofNat 64 (elemSize * rem.length)⌝ ∗
       ptsToUninit bufPtr (elemSize * consumed) ∗
       RustElemsAt elemSize elemRep cur rem ∗
       ptsToUninit endPtr (elemSize * (cap - consumed - rem.length)) ∗
       block bufPtr (elemSize * cap)) := by
  simp [VecIntoIterAt, Nat.ne_of_gt hpos]

/-- Convert an owned `RustHOVecBufOwn` into a fresh `VecIntoIterAt` cursor (`consumed = 0`). -/
theorem VecIntoIterAt.of_vecBufOwn {T : Type} {block : BitVec 64 → Nat → SepProp}
    {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {cap : Nat} {bufPtr : BitVec 64} {xs : List T} {maxReq : Nat} :
    RustHOVecBufOwn block elemSize elemRep cap bufPtr xs maxReq ⊢
      VecIntoIterAt block elemSize elemRep bufPtr bufPtr
        (bufPtr + BitVec.ofNat 64 (elemSize * xs.length)) cap 0 xs maxReq := by
  by_cases hcap : cap = 0
  · subst hcap; rw [RustHOVecBufOwn.zero_eq, VecIntoIterAt.zero_eq]
    apply pure_elim; rintro ⟨rfl, hnz, hlt⟩
    exact pure_intro ⟨rfl, rfl, rfl, by simp, hnz, hlt⟩
  · have hpos : 0 < cap := Nat.pos_of_ne_zero hcap
    rw [RustHOVecBufOwn.pos_eq hpos, VecIntoIterAt.pos_eq hpos]
    apply pure_sepConj_elim_left; rintro ⟨hlen, hreq, hnz, hal, hbnd⟩
    apply pure_sepConj_intro_left ⟨by omega, hreq, hnz, hal, hbnd, by simp, rfl⟩
    simp only [Nat.mul_zero, ptsToUninit_zero, emp_sepConj, Nat.sub_zero]
    exact Entails.rfl

/-- For non-ZST elements (`0 < elemSize`), a `VecIntoIterAt` cursor is empty iff `cur = endPtr`. -/
theorem VecIntoIterAt.nil_iff_eq {T : Type} {block : BitVec 64 → Nat → SepProp}
    {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {bufPtr cur endPtr : BitVec 64} {cap consumed : Nat} {rem : List T} {maxReq : Nat}
    (helem : 0 < elemSize) :
    VecIntoIterAt block elemSize elemRep bufPtr cur endPtr cap consumed rem maxReq ⊢
      ⌜rem = [] ↔ cur = endPtr⌝ := by
  by_cases hcap : cap = 0
  · subst hcap; rw [VecIntoIterAt.zero_eq]
    exact pure_elim fun ⟨_, hrem, hcur, hend, _⟩ =>
      pure_intro ⟨fun _ => by rw [hcur, hend], fun _ => hrem⟩
  · rw [VecIntoIterAt.pos_eq (Nat.pos_of_ne_zero hcap)]
    apply pure_sepConj_elim_left; rintro ⟨hle, _, _, _, hbnd, _, hend⟩
    have hrem_lt : elemSize * rem.length < 2 ^ 64 := by
      have : elemSize * rem.length ≤ elemSize * cap := Nat.mul_le_mul_left elemSize (by omega)
      omega
    apply pure_intro
    rw [hend, bv64_eq_add_ofNat_iff_zero hrem_lt]
    constructor
    · intro h; subst h; simp
    · intro h
      rcases Nat.mul_eq_zero.mp h with h0 | h0
      · omega
      · exact List.eq_nil_of_length_eq_zero h0

/-- Step `VecIntoIterAt` forward (`IntoIter::next`), yielding `elemRep cur x` alongside a wand
    that absorbs the freed/moved slot `ptsToUninit cur elemSize` into the consumed prefix. -/
theorem VecIntoIterAt.split_head {T : Type} {block : BitVec 64 → Nat → SepProp}
    {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {bufPtr cur endPtr : BitVec 64} {cap consumed : Nat}
    {x : T} {rest : List T} {maxReq : Nat} :
    VecIntoIterAt block elemSize elemRep bufPtr cur endPtr cap consumed (x :: rest) maxReq ⊢
      elemRep cur x ∗
      (ptsToUninit cur elemSize -∗
        VecIntoIterAt block elemSize elemRep bufPtr
          (cur + BitVec.ofNat 64 elemSize) endPtr cap (consumed + 1) rest maxReq) := by
  by_cases hcap : cap = 0
  · subst hcap; rw [VecIntoIterAt.zero_eq]
    exact pure_elim fun ⟨_, hnil, _⟩ => absurd hnil (List.cons_ne_nil x rest)
  · have hpos : 0 < cap := Nat.pos_of_ne_zero hcap
    rw [VecIntoIterAt.pos_eq hpos, VecIntoIterAt.pos_eq hpos]
    apply pure_sepConj_elim_left; rintro ⟨hle, hreq, hnz, hal, hbnd, hcur, hend⟩
    simp only [List.length_cons] at hle hend ⊢
    have hcur' : cur + BitVec.ofNat 64 elemSize =
        bufPtr + BitVec.ofNat 64 (elemSize * (consumed + 1)) := by
      rw [hcur, bv64_add_ofNat_add, Nat.mul_succ]
    have hend' : endPtr =
        (cur + BitVec.ofNat 64 elemSize) + BitVec.ofNat 64 (elemSize * rest.length) := by
      rw [bv64_add_ofNat_add, hend, Nat.mul_succ, Nat.add_comm elemSize (elemSize * rest.length)]
    have hmul_le : elemSize * consumed + elemSize ≤ elemSize * cap := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left elemSize (by omega)
    have huninit : ptsToUninit bufPtr (elemSize * (consumed + 1)) =
        (ptsToUninit bufPtr (elemSize * consumed) ∗ ptsToUninit cur elemSize) := by
      rw [Nat.mul_succ, ptsToUninit_add (by omega), hcur]
    have htail : cap - (consumed + 1) - rest.length = cap - consumed - (rest.length + 1) := by omega
    rw [RustElemsAt_cons]
    refine sep_split_wand (R :=
        ptsToUninit bufPtr (elemSize * consumed) ∗
        RustElemsAt elemSize elemRep (cur + BitVec.ofNat 64 elemSize) rest ∗
        ptsToUninit endPtr (elemSize * (cap - consumed - (rest.length + 1))) ∗
        block bufPtr (elemSize * cap)) (by sep_perm) ?_
    apply pure_sepConj_intro_left ⟨by omega, hreq, hnz, hal, hbnd, hcur', hend'⟩
    rw [huninit, htail]; sep_perm

/-- Step `VecIntoIterAt` backward (`IntoIter::next_back`), yielding the last element at
    `endPtr - elemSize` alongside a wand returning its uninit slot to the spare suffix. -/
theorem VecIntoIterAt.split_last {T : Type} {block : BitVec 64 → Nat → SepProp}
    {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {bufPtr cur endPtr : BitVec 64} {cap consumed : Nat}
    {init : List T} {x : T} {maxReq : Nat} :
    VecIntoIterAt block elemSize elemRep bufPtr cur endPtr cap consumed (init ++ [x]) maxReq ⊢
      elemRep (endPtr - BitVec.ofNat 64 elemSize) x ∗
      (ptsToUninit (endPtr - BitVec.ofNat 64 elemSize) elemSize -∗
        VecIntoIterAt block elemSize elemRep bufPtr
          cur (endPtr - BitVec.ofNat 64 elemSize) cap consumed init maxReq) := by
  by_cases hcap : cap = 0
  · subst hcap; rw [VecIntoIterAt.zero_eq]
    exact pure_elim fun ⟨_, hnil, _⟩ =>
      absurd hnil (List.append_ne_nil_of_right_ne_nil init (List.cons_ne_nil x []))
  · have hpos : 0 < cap := Nat.pos_of_ne_zero hcap
    rw [VecIntoIterAt.pos_eq hpos, VecIntoIterAt.pos_eq hpos]
    apply pure_sepConj_elim_left; rintro ⟨hle, hreq, hnz, hal, hbnd, hcur, hend⟩
    simp only [List.length_append, List.length_singleton] at hle hend ⊢
    have hlast : endPtr - BitVec.ofNat 64 elemSize =
        cur + BitVec.ofNat 64 (elemSize * init.length) := by
      rw [hend, Nat.mul_succ, bv64_add_ofNat_sub_right]
    have hrem : cap - consumed - init.length = 1 + (cap - consumed - (init.length + 1)) := by omega
    have hmul_le : elemSize + elemSize * (cap - consumed - (init.length + 1)) ≤ elemSize * cap := by
      have : elemSize * (cap - consumed - init.length) ≤ elemSize * cap :=
        Nat.mul_le_mul_left elemSize (by omega)
      rwa [hrem, Nat.mul_add, Nat.mul_one] at this
    have huninit :
        ptsToUninit (endPtr - BitVec.ofNat 64 elemSize) (elemSize * (cap - consumed - init.length)) =
          (ptsToUninit (endPtr - BitVec.ofNat 64 elemSize) elemSize ∗
            ptsToUninit endPtr (elemSize * (cap - consumed - (init.length + 1)))) := by
      rw [hrem, Nat.mul_add, Nat.mul_one, ptsToUninit_add (by omega), bv64_sub_ofNat_add_cancel]
    rw [RustElemsAt_snoc, ← hlast]
    refine sep_split_wand (R :=
        ptsToUninit bufPtr (elemSize * consumed) ∗
        RustElemsAt elemSize elemRep cur init ∗
        ptsToUninit endPtr (elemSize * (cap - consumed - (init.length + 1))) ∗
        block bufPtr (elemSize * cap)) (by sep_perm) ?_
    apply pure_sepConj_intro_left ⟨by omega, hreq, hnz, hal, hbnd, hcur, rfl⟩
    rw [huninit]; sep_perm

/-- Reclaim an exhausted (`rem = []`) heap-backed (`0 < cap`) `VecIntoIterAt` into a single
    contiguous `ptsToUninit bufPtr (elemSize * cap) ∗ block bufPtr (elemSize * cap)` ready for
    `__rust_dealloc`. -/
theorem VecIntoIterAt.reclaim_empty {T : Type} {block : BitVec 64 → Nat → SepProp}
    {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {bufPtr cur endPtr : BitVec 64} {cap consumed : Nat} {maxReq : Nat} (hcap : 0 < cap) :
    VecIntoIterAt block elemSize elemRep bufPtr cur endPtr cap consumed ([] : List T) maxReq ⊢
      ⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧ elemSize * cap ≤ maxReq ∧
        bufPtr.toNat + elemSize * cap < 2 ^ 63⌝ ∗
      ptsToUninit bufPtr (elemSize * cap) ∗
      block bufPtr (elemSize * cap) := by
  rw [VecIntoIterAt.pos_eq hcap]
  apply pure_sepConj_elim_left; rintro ⟨hle, hreq, hnz, hal, hbnd, hcur, hend⟩
  simp only [List.length_nil, Nat.add_zero, Nat.sub_zero, Nat.mul_zero, BitVec.add_zero,
    RustElemsAt_nil] at hle hend ⊢
  have hsum : elemSize * consumed + elemSize * (cap - consumed) = elemSize * cap := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hle]
  have huninit : ptsToUninit bufPtr (elemSize * cap) =
      (ptsToUninit bufPtr (elemSize * consumed) ∗ ptsToUninit endPtr (elemSize * (cap - consumed))) := by
    rw [← hsum, ptsToUninit_add (by omega), hend, hcur]
  apply pure_sepConj_intro_left ⟨hnz, hal, hreq, hbnd⟩
  rw [huninit]; sep_perm

/-- Reclaim all remaining elements plus prefix/suffix uninit regions of a heap-backed (`0 < cap`)
    `VecIntoIterAt` via `|==>` into `ptsToUninit bufPtr (elemSize * cap) ∗ block bufPtr (elemSize * cap)`. -/
theorem VecIntoIterAt.reclaim_all_bupd {T : Type} {block : BitVec 64 → Nat → SepProp}
    {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {bufPtr cur endPtr : BitVec 64} {cap consumed : Nat} {rem : List T} {maxReq : Nat}
    (hcap : 0 < cap) (hreclaim : ∀ p x, elemRep p x ⊢ |==> ptsToUninit p elemSize) :
    VecIntoIterAt block elemSize elemRep bufPtr cur endPtr cap consumed rem maxReq ⊢
      |==> (⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧ elemSize * cap ≤ maxReq ∧
          bufPtr.toNat + elemSize * cap < 2 ^ 63⌝ ∗
        ptsToUninit bufPtr (elemSize * cap) ∗
        block bufPtr (elemSize * cap)) := by
  rw [VecIntoIterAt.pos_eq hcap]
  apply pure_sepConj_elim_left; rintro ⟨hle, hreq, hnz, hal, hbnd, hcur, hend⟩
  have hrem_le : elemSize * rem.length ≤ elemSize * cap :=
    Nat.mul_le_mul_left elemSize (by omega)
  have hmid_le : elemSize * consumed + elemSize * rem.length ≤ elemSize * cap := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left elemSize hle
  have htot :
      elemSize * (consumed + rem.length) + elemSize * (cap - consumed - rem.length) =
        elemSize * cap := by
    rw [← Nat.mul_add]; congr 1; omega
  have huninit1 : ptsToUninit bufPtr (elemSize * (consumed + rem.length)) =
      (ptsToUninit bufPtr (elemSize * consumed) ∗ ptsToUninit cur (elemSize * rem.length)) := by
    rw [Nat.mul_add, ptsToUninit_add (by omega), hcur]
  have huninit2 : ptsToUninit bufPtr (elemSize * cap) =
      (ptsToUninit bufPtr (elemSize * (consumed + rem.length)) ∗
        ptsToUninit endPtr (elemSize * (cap - consumed - rem.length))) := by
    rw [← htot, ptsToUninit_add (by omega), hend, hcur, bv64_add_ofNat_add, ← Nat.mul_add]
  refine sep_bupd_frame_step
    (R := ptsToUninit bufPtr (elemSize * consumed) ∗
          ptsToUninit endPtr (elemSize * (cap - consumed - rem.length)) ∗
          block bufPtr (elemSize * cap))
    (by sep_perm) (RustElemsAt_to_ptsToUninit hreclaim cur rem (by omega)) ?_
  apply pure_sepConj_intro_left ⟨hnz, hal, hreq, hbnd⟩
  rw [huninit2, huninit1]; sep_perm

/-! ## 3. Concrete Mutable-Borrow Zipper Cursors (`SliceIterMutAt`, `SliceIterMutDEAt`) -/

/-- Zero-wand concrete prefix zipper cursor for sequential mutable iteration (`slice::IterMut`),
    splitting a slice at `base` into mutated prefix `done` and remaining `rem` starting at `cur`. -/
@[expose] def SliceIterMutAt {T : Type} (elemSize : Nat)
    (elemRep : BitVec 64 → T → SepProp) (base cur : BitVec 64)
    (done rem : List T) : SepProp :=
  ⌜cur = base + BitVec.ofNat 64 (elemSize * done.length) ∧
    base.toNat + elemSize * (done.length + rem.length) < 2 ^ 63⌝ ∗
  RustElemsAt elemSize elemRep base done ∗
  RustElemsAt elemSize elemRep cur rem

/-- Start a `SliceIterMutAt` zipper at the beginning of a `RustElemsAt` array (`done = []`). -/
theorem SliceIterMutAt.of_elems {T : Type} {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {base : BitVec 64} {xs : List T} (hbnd : base.toNat + elemSize * xs.length < 2 ^ 63) :
    RustElemsAt elemSize elemRep base xs ⊢ SliceIterMutAt elemSize elemRep base base [] xs := by
  unfold SliceIterMutAt
  apply pure_sepConj_intro_left ⟨by simp, by simpa using hbnd⟩
  simp only [RustElemsAt_nil, emp_sepConj]; exact Entails.rfl

/-- Recombine `done` and `rem` of a `SliceIterMutAt` zipper back into `RustElemsAt`. -/
theorem SliceIterMutAt.to_elems {T : Type} {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {base cur : BitVec 64} {done rem : List T} :
    SliceIterMutAt elemSize elemRep base cur done rem ⊢
      RustElemsAt elemSize elemRep base (done ++ rem) := by
  unfold SliceIterMutAt
  apply pure_sepConj_elim_left; rintro ⟨hcur, _⟩
  rw [RustElemsAt_append, ← hcur]; exact Entails.rfl

/-- Finish an exhausted (`rem = []`) `SliceIterMutAt` zipper, recovering `RustElemsAt`. -/
theorem SliceIterMutAt.finish {T : Type} {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {base cur : BitVec 64} {done : List T} :
    SliceIterMutAt elemSize elemRep base cur done [] ⊢
      RustElemsAt elemSize elemRep base done := by
  simpa using (SliceIterMutAt.to_elems (elemSize := elemSize) (elemRep := elemRep)
    (base := base) (cur := cur) (done := done) (rem := []))

/-- Expose the head element `elemRep cur x` of a `SliceIterMutAt` zipper alongside `done` and
    the remaining tail `rest`. -/
theorem SliceIterMutAt.split_head {T : Type} {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {base cur : BitVec 64} {done : List T} {x : T} {rest : List T} :
    SliceIterMutAt elemSize elemRep base cur done (x :: rest) ⊢
      ⌜cur = base + BitVec.ofNat 64 (elemSize * done.length) ∧
        base.toNat + elemSize * (done.length + (rest.length + 1)) < 2 ^ 63⌝ ∗
      elemRep cur x ∗
      RustElemsAt elemSize elemRep base done ∗
      RustElemsAt elemSize elemRep (cur + BitVec.ofNat 64 elemSize) rest := by
  unfold SliceIterMutAt
  apply pure_sepConj_elim_left; rintro ⟨hcur, hbnd⟩
  simp only [List.length_cons] at hbnd
  apply pure_sepConj_intro_left ⟨hcur, hbnd⟩
  rw [RustElemsAt_cons]; sep_perm

/-- Re-pack an updated head element `elemRep cur x'` directly into the advanced `SliceIterMutAt`
    zipper `(cur + elemSize, done ++ [x'], rest)`. -/
theorem SliceIterMutAt.advance_head {T : Type} {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {base cur : BitVec 64} {done : List T} (x' : T) {rest : List T}
    (hcur : cur = base + BitVec.ofNat 64 (elemSize * done.length))
    (hbnd : base.toNat + elemSize * (done.length + (rest.length + 1)) < 2 ^ 63) :
    (elemRep cur x' ∗
      RustElemsAt elemSize elemRep base done ∗
      RustElemsAt elemSize elemRep (cur + BitVec.ofNat 64 elemSize) rest) ⊢
      SliceIterMutAt elemSize elemRep base
        (cur + BitVec.ofNat 64 elemSize) (done ++ [x']) rest := by
  unfold SliceIterMutAt
  have hcur' : cur + BitVec.ofNat 64 elemSize =
      base + BitVec.ofNat 64 (elemSize * (done ++ [x']).length) := by
    simp only [List.length_append, List.length_singleton, Nat.mul_succ]
    rw [hcur, bv64_add_ofNat_add]
  have hbnd' : base.toNat + elemSize * ((done ++ [x']).length + rest.length) < 2 ^ 63 := by
    have hlen : (done ++ [x']).length + rest.length = done.length + (rest.length + 1) := by
      simp only [List.length_append, List.length_singleton]; omega
    rw [hlen]; exact hbnd
  apply pure_sepConj_intro_left ⟨hcur', hbnd'⟩
  rw [RustElemsAt_snoc, ← hcur]; sep_perm

/-- Optional `ContainerFocus` ramified-frame view on the head element of `SliceIterMutAt`,
    advancing the zipper upon closing with any updated element `x'`. -/
theorem SliceIterMutAt.focus_head {T : Type} {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {base cur : BitVec 64} {done : List T} {x : T} {rest : List T} :
    SliceIterMutAt elemSize elemRep base cur done (x :: rest) ⊢
      ContainerFocus elemRep
        (fun done' => SliceIterMutAt elemSize elemRep base
          (cur + BitVec.ofNat 64 elemSize) done' rest)
        (fun x' => done ++ [x']) cur x := by
  refine ContainerFocus.intro (R :=
      ⌜cur = base + BitVec.ofNat 64 (elemSize * done.length) ∧
        base.toNat + elemSize * (done.length + (rest.length + 1)) < 2 ^ 63⌝ ∗
      RustElemsAt elemSize elemRep base done ∗
      RustElemsAt elemSize elemRep (cur + BitVec.ofNat 64 elemSize) rest)
    (Entails.trans SliceIterMutAt.split_head (by sep_perm)) (fun x' => ?_)
  rw [sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨hcur, hbnd⟩
  exact Entails.trans (by sep_perm) (SliceIterMutAt.advance_head x' hcur hbnd)

/-- Concrete 3-way zipper cursor for double-ended mutable slice iteration (`iter_mut().rev()` and
    mixed `next` / `next_back`), partitioning a slice at `base` into `leftDone`, active `rem`
    spanning `[cur, endPtr)`, and `rightDone` starting at `endPtr`. -/
@[expose] def SliceIterMutDEAt {T : Type} (elemSize : Nat)
    (elemRep : BitVec 64 → T → SepProp) (base cur endPtr : BitVec 64)
    (leftDone rem rightDone : List T) : SepProp :=
  ⌜cur = base + BitVec.ofNat 64 (elemSize * leftDone.length) ∧
    endPtr = cur + BitVec.ofNat 64 (elemSize * rem.length) ∧
    base.toNat + elemSize * (leftDone.length + rem.length + rightDone.length) < 2 ^ 63⌝ ∗
  RustElemsAt elemSize elemRep base leftDone ∗
  RustElemsAt elemSize elemRep cur rem ∗
  RustElemsAt elemSize elemRep endPtr rightDone

/-- Start a double-ended `SliceIterMutDEAt` zipper from a `RustElemsAt` array. -/
theorem SliceIterMutDEAt.of_elems {T : Type} {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {base endPtr : BitVec 64} {xs : List T}
    (hend : endPtr = base + BitVec.ofNat 64 (elemSize * xs.length))
    (hbnd : base.toNat + elemSize * xs.length < 2 ^ 63) :
    RustElemsAt elemSize elemRep base xs ⊢
      SliceIterMutDEAt elemSize elemRep base base endPtr [] xs [] := by
  unfold SliceIterMutDEAt
  apply pure_sepConj_intro_left ⟨by simp, hend, by simpa using hbnd⟩
  simp only [RustElemsAt_nil, emp_sepConj, sepConj_emp]; exact Entails.rfl

/-- Recombine all three regions of a `SliceIterMutDEAt` zipper into `RustElemsAt`. -/
theorem SliceIterMutDEAt.to_elems {T : Type} {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {base cur endPtr : BitVec 64} {leftDone rem rightDone : List T} :
    SliceIterMutDEAt elemSize elemRep base cur endPtr leftDone rem rightDone ⊢
      RustElemsAt elemSize elemRep base (leftDone ++ rem ++ rightDone) := by
  unfold SliceIterMutDEAt
  apply pure_sepConj_elim_left; rintro ⟨hcur, hend, _⟩
  rw [RustElemsAt_append, RustElemsAt_append]
  have hend' : base + BitVec.ofNat 64 (elemSize * (leftDone ++ rem).length) = endPtr := by
    rw [List.length_append, Nat.mul_add, ← bv64_add_ofNat_add, ← hcur, ← hend]
  rw [← hcur, hend']; sep_perm

/-- Finish an exhausted (`rem = []`) `SliceIterMutDEAt` zipper, recovering `RustElemsAt`. -/
theorem SliceIterMutDEAt.finish {T : Type} {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {base cur endPtr : BitVec 64} {leftDone rightDone : List T} :
    SliceIterMutDEAt elemSize elemRep base cur endPtr leftDone [] rightDone ⊢
      RustElemsAt elemSize elemRep base (leftDone ++ rightDone) := by
  simpa using (SliceIterMutDEAt.to_elems (elemSize := elemSize) (elemRep := elemRep)
    (base := base) (cur := cur) (endPtr := endPtr)
    (leftDone := leftDone) (rem := []) (rightDone := rightDone))

/-- For non-ZST elements (`0 < elemSize`), a `SliceIterMutDEAt` zipper is empty iff `cur = endPtr`. -/
theorem SliceIterMutDEAt.nil_iff_eq {T : Type} {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {base cur endPtr : BitVec 64} {leftDone rem rightDone : List T} (helem : 0 < elemSize) :
    SliceIterMutDEAt elemSize elemRep base cur endPtr leftDone rem rightDone ⊢
      ⌜rem = [] ↔ cur = endPtr⌝ := by
  apply pure_sepConj_elim_left; rintro ⟨_, hend, hbnd⟩
  have hrem_lt : elemSize * rem.length < 2 ^ 64 := by
    have : elemSize * rem.length ≤ elemSize * (leftDone.length + rem.length + rightDone.length) :=
      Nat.mul_le_mul_left elemSize (by omega)
    omega
  apply pure_intro
  rw [hend, bv64_eq_add_ofNat_iff_zero hrem_lt]
  constructor
  · intro h; subst h; simp
  · intro h
    rcases Nat.mul_eq_zero.mp h with h0 | h0
    · omega
    · exact List.eq_nil_of_length_eq_zero h0

/-- Expose the front element `elemRep cur x` of a `SliceIterMutDEAt` zipper. -/
theorem SliceIterMutDEAt.split_head {T : Type} {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {base cur endPtr : BitVec 64} {leftDone : List T} {x : T} {rest rightDone : List T} :
    SliceIterMutDEAt elemSize elemRep base cur endPtr leftDone (x :: rest) rightDone ⊢
      ⌜cur = base + BitVec.ofNat 64 (elemSize * leftDone.length) ∧
        endPtr = cur + BitVec.ofNat 64 (elemSize * (rest.length + 1)) ∧
        base.toNat + elemSize * (leftDone.length + (rest.length + 1) + rightDone.length) < 2 ^ 63⌝ ∗
      elemRep cur x ∗
      RustElemsAt elemSize elemRep base leftDone ∗
      RustElemsAt elemSize elemRep (cur + BitVec.ofNat 64 elemSize) rest ∗
      RustElemsAt elemSize elemRep endPtr rightDone := by
  unfold SliceIterMutDEAt
  apply pure_sepConj_elim_left; rintro ⟨hcur, hend, hbnd⟩
  simp only [List.length_cons] at hend hbnd
  apply pure_sepConj_intro_left ⟨hcur, hend, hbnd⟩
  rw [RustElemsAt_cons]; sep_perm

/-- Re-pack a mutated front element `elemRep cur x'` into the forward-stepped `SliceIterMutDEAt`
    zipper `(cur + elemSize, endPtr, leftDone ++ [x'], rest, rightDone)`. -/
theorem SliceIterMutDEAt.advance_head {T : Type} {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {base cur endPtr : BitVec 64} {leftDone : List T} (x' : T) {rest rightDone : List T}
    (hcur : cur = base + BitVec.ofNat 64 (elemSize * leftDone.length))
    (hend : endPtr = cur + BitVec.ofNat 64 (elemSize * (rest.length + 1)))
    (hbnd : base.toNat + elemSize * (leftDone.length + (rest.length + 1) + rightDone.length) < 2 ^ 63) :
    (elemRep cur x' ∗
      RustElemsAt elemSize elemRep base leftDone ∗
      RustElemsAt elemSize elemRep (cur + BitVec.ofNat 64 elemSize) rest ∗
      RustElemsAt elemSize elemRep endPtr rightDone) ⊢
      SliceIterMutDEAt elemSize elemRep base
        (cur + BitVec.ofNat 64 elemSize) endPtr (leftDone ++ [x']) rest rightDone := by
  unfold SliceIterMutDEAt
  have hcur' : cur + BitVec.ofNat 64 elemSize =
      base + BitVec.ofNat 64 (elemSize * (leftDone ++ [x']).length) := by
    simp only [List.length_append, List.length_singleton, Nat.mul_succ]
    rw [hcur, bv64_add_ofNat_add]
  have hend' : endPtr =
      (cur + BitVec.ofNat 64 elemSize) + BitVec.ofNat 64 (elemSize * rest.length) := by
    rw [bv64_add_ofNat_add, hend, Nat.mul_succ, Nat.add_comm elemSize (elemSize * rest.length)]
  have hbnd' :
      base.toNat + elemSize * ((leftDone ++ [x']).length + rest.length + rightDone.length) < 2 ^ 63 := by
    have hlen : (leftDone ++ [x']).length + rest.length + rightDone.length =
        leftDone.length + (rest.length + 1) + rightDone.length := by
      simp only [List.length_append, List.length_singleton]; omega
    rw [hlen]; exact hbnd
  apply pure_sepConj_intro_left ⟨hcur', hend', hbnd'⟩
  rw [RustElemsAt_snoc, ← hcur]; sep_perm

/-- Expose the back element `elemRep (endPtr - elemSize) x` of a `SliceIterMutDEAt` zipper. -/
theorem SliceIterMutDEAt.split_last {T : Type} {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {base cur endPtr : BitVec 64} {leftDone init : List T} {x : T} {rightDone : List T} :
    SliceIterMutDEAt elemSize elemRep base cur endPtr leftDone (init ++ [x]) rightDone ⊢
      ⌜cur = base + BitVec.ofNat 64 (elemSize * leftDone.length) ∧
        endPtr = cur + BitVec.ofNat 64 (elemSize * (init.length + 1)) ∧
        base.toNat + elemSize * (leftDone.length + (init.length + 1) + rightDone.length) < 2 ^ 63⌝ ∗
      elemRep (endPtr - BitVec.ofNat 64 elemSize) x ∗
      RustElemsAt elemSize elemRep base leftDone ∗
      RustElemsAt elemSize elemRep cur init ∗
      RustElemsAt elemSize elemRep endPtr rightDone := by
  unfold SliceIterMutDEAt
  apply pure_sepConj_elim_left; rintro ⟨hcur, hend, hbnd⟩
  simp only [List.length_append, List.length_singleton] at hend hbnd
  have hlast : endPtr - BitVec.ofNat 64 elemSize =
      cur + BitVec.ofNat 64 (elemSize * init.length) := by
    rw [hend, Nat.mul_succ, bv64_add_ofNat_sub_right]
  apply pure_sepConj_intro_left ⟨hcur, hend, hbnd⟩
  rw [RustElemsAt_snoc, ← hlast]; sep_perm

/-- Re-pack a mutated back element `elemRep (endPtr - elemSize) x'` into the backward-stepped
    `SliceIterMutDEAt` zipper `(cur, endPtr - elemSize, leftDone, init, x' :: rightDone)`. -/
theorem SliceIterMutDEAt.advance_last {T : Type} {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {base cur endPtr : BitVec 64} {leftDone init : List T} (x' : T) {rightDone : List T}
    (hcur : cur = base + BitVec.ofNat 64 (elemSize * leftDone.length))
    (hend : endPtr = cur + BitVec.ofNat 64 (elemSize * (init.length + 1)))
    (hbnd : base.toNat + elemSize * (leftDone.length + (init.length + 1) + rightDone.length) < 2 ^ 63) :
    (elemRep (endPtr - BitVec.ofNat 64 elemSize) x' ∗
      RustElemsAt elemSize elemRep base leftDone ∗
      RustElemsAt elemSize elemRep cur init ∗
      RustElemsAt elemSize elemRep endPtr rightDone) ⊢
      SliceIterMutDEAt elemSize elemRep base
        cur (endPtr - BitVec.ofNat 64 elemSize) leftDone init (x' :: rightDone) := by
  unfold SliceIterMutDEAt
  have hend' : endPtr - BitVec.ofNat 64 elemSize =
      cur + BitVec.ofNat 64 (elemSize * init.length) := by
    rw [hend, Nat.mul_succ, bv64_add_ofNat_sub_right]
  have hbnd' :
      base.toNat + elemSize * (leftDone.length + init.length + (x' :: rightDone).length) < 2 ^ 63 := by
    have hlen : leftDone.length + init.length + (x' :: rightDone).length =
        leftDone.length + (init.length + 1) + rightDone.length := by
      simp only [List.length_cons]; omega
    rw [hlen]; exact hbnd
  apply pure_sepConj_intro_left ⟨hcur, hend', hbnd'⟩
  rw [RustElemsAt_cons, bv64_sub_ofNat_add_cancel]; sep_perm

/-! ## 4. Chunked Slice Cursor (`ChunksIterAt`) -/

/-- Chunked slice iterator cursor (`slice::Chunks`) stepping by `chunkLen > 0` elements per chunk
    (with a possibly shorter final chunk of length `min chunkLen rem.length`). -/
@[expose] def ChunksIterAt {T : Type} (elemSize chunkLen : Nat)
    (elemRep : BitVec 64 → T → SepProp) (cur endPtr : BitVec 64) (rem : List T) : SepProp :=
  ⌜0 < chunkLen ∧ endPtr = cur + BitVec.ofNat 64 (elemSize * rem.length) ∧
    cur.toNat + elemSize * rem.length < 2 ^ 63⌝ ∗
  RustElemsAt elemSize elemRep cur rem

/-- Introduce a `ChunksIterAt` cursor from a `RustElemsAt` array. -/
theorem ChunksIterAt.of_elems {T : Type} {elemSize chunkLen : Nat}
    {elemRep : BitVec 64 → T → SepProp} {cur endPtr : BitVec 64} {rem : List T}
    (hchunk : 0 < chunkLen)
    (hend : endPtr = cur + BitVec.ofNat 64 (elemSize * rem.length))
    (hbnd : cur.toNat + elemSize * rem.length < 2 ^ 63) :
    RustElemsAt elemSize elemRep cur rem ⊢ ChunksIterAt elemSize chunkLen elemRep cur endPtr rem :=
  pure_sepConj_intro_left ⟨hchunk, hend, hbnd⟩ Entails.rfl

/-- Forget the chunking metadata and recover the underlying `RustElemsAt` array. -/
theorem ChunksIterAt.to_elems {T : Type} {elemSize chunkLen : Nat}
    {elemRep : BitVec 64 → T → SepProp} {cur endPtr : BitVec 64} {rem : List T} :
    ChunksIterAt elemSize chunkLen elemRep cur endPtr rem ⊢ RustElemsAt elemSize elemRep cur rem :=
  sepConj_elim_right _ _

/-- Carve out the next chunk `rem.take chunkLen` (of length `min chunkLen rem.length`) at `cur`,
    advancing the `ChunksIterAt` cursor to `rem.drop chunkLen`. -/
theorem ChunksIterAt.split_chunk {T : Type} {elemSize chunkLen : Nat}
    {elemRep : BitVec 64 → T → SepProp} {cur endPtr : BitVec 64} {rem : List T} :
    ChunksIterAt elemSize chunkLen elemRep cur endPtr rem ⊢
      RustElemsAt elemSize elemRep cur (rem.take chunkLen) ∗
      ChunksIterAt elemSize chunkLen elemRep
        (cur + BitVec.ofNat 64 (elemSize * min chunkLen rem.length))
        endPtr (rem.drop chunkLen) := by
  unfold ChunksIterAt
  apply pure_sepConj_elim_left; rintro ⟨hchunk, hend, hbnd⟩
  let k := min chunkLen rem.length
  have hk_le : k ≤ rem.length := Nat.min_le_right chunkLen rem.length
  have htake : rem.take k = rem.take chunkLen := by
    by_cases h : chunkLen ≤ rem.length
    · simp [k, Nat.min_eq_left h]
    · have hlt : rem.length ≤ chunkLen := by omega
      simp [k, Nat.min_eq_right hlt, List.take_of_length_le hlt]
  have hdrop : rem.drop k = rem.drop chunkLen := by
    by_cases h : chunkLen ≤ rem.length
    · simp [k, Nat.min_eq_left h]
    · have hlt : rem.length ≤ chunkLen := by omega
      simp [k, Nat.min_eq_right hlt, List.drop_of_length_le hlt]
  have hlen_sum : k + (rem.drop chunkLen).length = rem.length := by
    rw [List.length_drop]; dsimp only [k]; omega
  have hmul_sum : elemSize * k + elemSize * (rem.drop chunkLen).length = elemSize * rem.length := by
    rw [← Nat.mul_add, hlen_sum]
  have hend' : endPtr =
      (cur + BitVec.ofNat 64 (elemSize * k)) +
        BitVec.ofNat 64 (elemSize * (rem.drop chunkLen).length) := by
    rw [bv64_add_ofNat_add, hmul_sum, hend]
  have hbnd' :
      (cur + BitVec.ofNat 64 (elemSize * k)).toNat +
        elemSize * (rem.drop chunkLen).length < 2 ^ 63 := by
    rw [bv64_toNat_add_ofNat (by omega)]; omega
  rw [RustElemsAt_split_at elemSize elemRep cur rem k hk_le, htake, hdrop]
  exact sepConj_mono_right _ (pure_sepConj_intro_left ⟨hchunk, hend', hbnd'⟩ Entails.rfl)

end VerifiedLibraries.RustStd

end
