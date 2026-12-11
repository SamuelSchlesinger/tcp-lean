/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Proofs.Focus
public import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecOwn

/-!
# Unified Higher-Order Element Representations, Containers, & Callbacks (`VerifiedLibraries.RustStd.Proofs.Containers.ElemRep`)

Higher-order separation-logic predicates and AAPCS64 callback contracts parameterized by an
arbitrary per-element spatial representation `elemRep : BitVec 64 → T → SepProp`:

1. `RustElemsAt`: strided spatial array with append/snoc/split/map/bupd/reclaim combinators,
   bridges to `ProofLib`'s `PtsToArray` and flat `ptsTo`, and `ContainerFocus` / `ContainerFocus2`
   accessors (`rustElemsAt_lookup_acc*`).
2. `RustHOVecBufOwn`, `RustHORawVecAt`, `RustHOVecAtPtr`, `RustHOVecAt`, `RustHOVecAtLayout`, and
   `RustZstVecAt`: higher-order `Vec<T>` ownership (heap-backed and ZST), bridging to `RustVecBufOwn`.
3. `RustBoxAt`, `RustBoxZstAt`, `RustArcInnerAt`, and `RustArcUniqueAt`: higher-order `Box<T>` and
   `Arc<T>` ownership with `ContainerFocus` accessors and uninit reclamation.
4. `DropAtomContract`, `HashAtomContract`, `EqAtomContract`, and `OrdAtomContract`: higher-order
   AAPCS64 callback contracts for `Drop`, `Hash`, `PartialEq`, and `Ord`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. Higher-Order Element Array (`RustElemsAt`) -/

/-- Strided higher-order spatial array of elements `xs : List T` starting at `ptr` with stride
    `elemSize` bytes and element representation `elemRep : BitVec 64 → T → SepProp`. -/
@[expose] def RustElemsAt {T : Type} (elemSize : Nat)
    (elemRep : BitVec 64 → T → SepProp) (ptr : BitVec 64) : List T → SepProp
  | [] => emp
  | x :: rest =>
    elemRep ptr x ∗ RustElemsAt elemSize elemRep (ptr + BitVec.ofNat 64 elemSize) rest

@[simp] theorem RustElemsAt_nil {T : Type} (elemSize : Nat)
    (elemRep : BitVec 64 → T → SepProp) (ptr : BitVec 64) :
    RustElemsAt elemSize elemRep ptr ([] : List T) = emp := rfl

@[simp] theorem RustElemsAt_cons {T : Type} (elemSize : Nat)
    (elemRep : BitVec 64 → T → SepProp) (ptr : BitVec 64) (x : T) (rest : List T) :
    RustElemsAt elemSize elemRep ptr (x :: rest) =
      (elemRep ptr x ∗ RustElemsAt elemSize elemRep (ptr + BitVec.ofNat 64 elemSize) rest) := rfl

@[simp] theorem RustElemsAt_singleton {T : Type} (elemSize : Nat)
    (elemRep : BitVec 64 → T → SepProp) (ptr : BitVec 64) (x : T) :
    RustElemsAt elemSize elemRep ptr [x] = elemRep ptr x := by
  simp [RustElemsAt, sepConj_emp]

private theorem ptr_add_stride_step (ptr : BitVec 64) (elemSize n : Nat) :
    ptr + BitVec.ofNat 64 elemSize + BitVec.ofNat 64 (elemSize * n) =
      ptr + BitVec.ofNat 64 (elemSize * (n + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ, Nat.add_comm]

theorem RustElemsAt_append {T : Type} (elemSize : Nat)
    (elemRep : BitVec 64 → T → SepProp) (ptr : BitVec 64) (xs ys : List T) :
    RustElemsAt elemSize elemRep ptr (xs ++ ys) =
      (RustElemsAt elemSize elemRep ptr xs ∗
        RustElemsAt elemSize elemRep (ptr + BitVec.ofNat 64 (elemSize * xs.length)) ys) := by
  induction xs generalizing ptr with
  | nil => simp [RustElemsAt, emp_sepConj]
  | cons x rest ih =>
    simp only [List.cons_append, List.length_cons, RustElemsAt_cons]
    rw [ih (ptr + BitVec.ofNat 64 elemSize), ptr_add_stride_step]
    sep_perm

theorem RustElemsAt_snoc {T : Type} (elemSize : Nat)
    (elemRep : BitVec 64 → T → SepProp) (ptr : BitVec 64) (xs : List T) (x : T) :
    RustElemsAt elemSize elemRep ptr (xs ++ [x]) =
      (RustElemsAt elemSize elemRep ptr xs ∗
        elemRep (ptr + BitVec.ofNat 64 (elemSize * xs.length)) x) := by
  rw [RustElemsAt_append, RustElemsAt_singleton]

theorem RustElemsAt_split_at {T : Type} (elemSize : Nat)
    (elemRep : BitVec 64 → T → SepProp) (ptr : BitVec 64) (xs : List T)
    (i : Nat) (hi : i ≤ xs.length) :
    RustElemsAt elemSize elemRep ptr xs =
      (RustElemsAt elemSize elemRep ptr (xs.take i) ∗
        RustElemsAt elemSize elemRep (ptr + BitVec.ofNat 64 (elemSize * i)) (xs.drop i)) := by
  conv => lhs; rw [← List.take_append_drop i xs]
  rw [RustElemsAt_append, List.length_take_of_le hi]

theorem RustElemsAt_mono {T : Type} {elemSize : Nat}
    {rep₁ rep₂ : BitVec 64 → T → SepProp}
    (hmono : ∀ p x, rep₁ p x ⊢ rep₂ p x) (ptr : BitVec 64) (xs : List T) :
    RustElemsAt elemSize rep₁ ptr xs ⊢ RustElemsAt elemSize rep₂ ptr xs := by
  induction xs generalizing ptr with
  | nil => exact Entails.rfl
  | cons x rest ih => exact sepConj_mono (hmono ptr x) (ih _)

theorem RustElemsAt_map {T U : Type} (elemSize : Nat)
    (rep : BitVec 64 → U → SepProp) (f : T → U) (ptr : BitVec 64) (xs : List T) :
    RustElemsAt elemSize rep ptr (xs.map f) =
      RustElemsAt elemSize (fun p x => rep p (f x)) ptr xs := by
  induction xs generalizing ptr with
  | nil => rfl
  | cons x rest ih => simp only [List.map_cons, RustElemsAt_cons]; rw [ih]

theorem RustElemsAt_bupd_map {T U : Type} {elemSize : Nat}
    {rep₁ : BitVec 64 → T → SepProp} {rep₂ : BitVec 64 → U → SepProp} {f : T → U}
    (hupd : ∀ p x, rep₁ p x ⊢ |==> rep₂ p (f x)) (ptr : BitVec 64) (xs : List T) :
    RustElemsAt elemSize rep₁ ptr xs ⊢ |==> RustElemsAt elemSize rep₂ ptr (xs.map f) := by
  induction xs generalizing ptr with
  | nil => exact bupd_intro emp
  | cons x rest ih =>
    simp only [List.map_cons, RustElemsAt_cons]
    exact (sepConj_mono (hupd ptr x) (ih _)).trans (bupd_sepConj _ _)

theorem RustElemsAt_to_ptsToUninit {T : Type} {elemSize : Nat}
    {elemRep : BitVec 64 → T → SepProp}
    (hreclaim : ∀ p x, elemRep p x ⊢ |==> ptsToUninit p elemSize)
    (ptr : BitVec 64) (xs : List T) (h264 : elemSize * xs.length ≤ 2 ^ 64) :
    RustElemsAt elemSize elemRep ptr xs ⊢ |==> ptsToUninit ptr (elemSize * xs.length) := by
  induction xs generalizing ptr with
  | nil => simp only [List.length_nil, Nat.mul_zero, ptsToUninit_zero, RustElemsAt_nil]; exact bupd_intro emp
  | cons x rest ih =>
    simp only [List.length_cons, RustElemsAt_cons] at h264 ⊢
    have hmul : elemSize * (rest.length + 1) = elemSize + elemSize * rest.length := by
      rw [Nat.mul_succ, Nat.add_comm]
    rw [hmul] at h264 ⊢
    refine (sepConj_mono (hreclaim ptr x) (ih _ (by omega))).trans ?_
    exact (bupd_sepConj _ _).trans (bupd_mono (Entails.of_eq (ptsToUninit_add h264).symm))

private theorem RustElemsAt_flatBytes_eq_ptsToArrayAt {T : Type}
    (base : BitVec 64) (dq : Dfrac) (stride : Nat)
    (encode : T → List (BitVec 8)) (k : Nat) (xs : List T) :
    RustElemsAt stride (fun p x => ptsTo p dq (encode x)) (base + BitVec.ofNat 64 (stride * k)) xs =
      PtsToArrayAt (fun i => base + BitVec.ofNat 64 (stride * i)) dq encode k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons x rest ih =>
    simp only [RustElemsAt_cons, PtsToArrayAt]
    have haddr : base + BitVec.ofNat 64 (stride * k) + BitVec.ofNat 64 stride =
        base + BitVec.ofNat 64 (stride * (k + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
    rw [haddr, ih (k + 1)]

theorem RustElemsAt_flatBytes_eq_ptsToArray {T : Type}
    (base : BitVec 64) (dq : Dfrac) (stride : Nat)
    (encode : T → List (BitVec 8)) (xs : List T) :
    RustElemsAt stride (fun p x => ptsTo p dq (encode x)) base xs =
      PtsToArray base dq stride encode xs := by
  simpa [PtsToArray] using RustElemsAt_flatBytes_eq_ptsToArrayAt base dq stride encode 0 xs

theorem RustElemsAt_flatBytes_eq_ptsTo {T : Type}
    {elemSize : Nat} {dq : Dfrac} {encode : T → List (BitVec 8)}
    (henc : ∀ x, (encode x).length = elemSize)
    (ptr : BitVec 64) (xs : List T) (h264 : elemSize * xs.length ≤ 2 ^ 64) :
    RustElemsAt elemSize (fun p x => ptsTo p dq (encode x)) ptr xs =
      ptsTo ptr dq (xs.flatMap encode) := by
  rw [RustElemsAt_flatBytes_eq_ptsToArray,
    ptsTo_flatMap_eq_PtsToArray (fun x _ => henc x) h264]

theorem RustElemsAt_zst_cons {T : Type} (elemRep : BitVec 64 → T → SepProp)
    (ptr : BitVec 64) (x : T) (rest : List T) :
    RustElemsAt 0 elemRep ptr (x :: rest) = (elemRep ptr x ∗ RustElemsAt 0 elemRep ptr rest) := by
  simp [RustElemsAt_cons]

/-- Equivalence with `RawVecOwn`'s `RustElemArrayOwn`. -/
theorem RustElemsAt_eq_rustElemArrayOwn {T : Type} (elemSize : Nat)
    (elemRep : BitVec 64 → T → SepProp) (ptr : BitVec 64) (xs : List T) :
    RustElemsAt elemSize elemRep ptr xs = RustElemArrayOwn elemSize elemRep ptr xs := by
  induction xs generalizing ptr with
  | nil => rfl
  | cons x rest ih => simp only [RustElemsAt_cons, RustElemArrayOwn]; rw [ih]

/-! ### Ramified-Frame Focus Accessors for `RustElemsAt` -/

private theorem list_decomp_at {T : Type} (xs : List T) {i : Nat} (hi : i < xs.length) :
    xs = xs.take i ++ [xs[i]'hi] ++ xs.drop (i + 1) := by
  have hdrop : xs.drop i = xs[i]'hi :: xs.drop (i + 1) := List.drop_eq_getElem_cons hi
  calc xs = xs.take i ++ xs.drop i := (List.take_append_drop i xs).symm
    _ = xs.take i ++ (xs[i]'hi :: xs.drop (i + 1)) := by rw [hdrop]
    _ = xs.take i ++ [xs[i]'hi] ++ xs.drop (i + 1) := by simp

private theorem list_set_decomp_at {T : Type} (xs : List T) {i : Nat}
    (hi : i < xs.length) (x' : T) :
    xs.set i x' = xs.take i ++ [x'] ++ xs.drop (i + 1) := by
  have h1 : (xs.set i x').take i = xs.take i := by
    apply List.ext_getElem
    · simp
    · intro k _ hk2
      simp only [List.length_take] at hk2
      simp only [List.getElem_take]
      rw [List.getElem_set_ne (by omega)]
  have h2 : (xs.set i x').drop (i + 1) = xs.drop (i + 1) := by
    apply List.ext_getElem
    · simp
    · intro k _ _
      simp only [List.getElem_drop]
      rw [List.getElem_set_ne (by omega)]
  have hdecomp := list_decomp_at (xs.set i x') (by simpa using hi)
  rw [h1, h2] at hdecomp
  simpa using hdecomp

/-- Focus element `i < xs.length` of `RustElemsAt` as a `ContainerFocus`. -/
theorem rustElemsAt_lookup_acc_lt {T : Type} (elemSize : Nat)
    (elemRep : BitVec 64 → T → SepProp) (base : BitVec 64)
    (xs : List T) (i : Nat) (hi : i < xs.length) :
    RustElemsAt elemSize elemRep base xs ⊢
      ContainerFocus elemRep (RustElemsAt elemSize elemRep base) (xs.set i)
        (base + BitVec.ofNat 64 (elemSize * i)) (xs[i]'hi) := by
  have htlen : (xs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  refine ContainerFocus.intro
    (R := RustElemsAt elemSize elemRep base (xs.take i) ∗
          RustElemsAt elemSize elemRep (base + BitVec.ofNat 64 (elemSize * (i + 1)))
            (xs.drop (i + 1))) ?_ ?_
  · conv => lhs; rw [list_decomp_at xs hi]
    rw [RustElemsAt_append, RustElemsAt_snoc]
    simp only [List.length_append, List.length_singleton, htlen]
    sep_perm
  · intro x'
    conv => rhs; rw [list_set_decomp_at xs hi x']
    rw [RustElemsAt_append, RustElemsAt_snoc]
    simp only [List.length_append, List.length_singleton, htlen]
    sep_perm

/-- Focus element `x` at index `i` (`xs[i]? = some x`) of `RustElemsAt` as a `ContainerFocus`. -/
theorem rustElemsAt_lookup_acc {T : Type} (elemSize : Nat)
    (elemRep : BitVec 64 → T → SepProp) (base : BitVec 64)
    (xs : List T) (i : Nat) (x : T) (hget : xs[i]? = some x) :
    RustElemsAt elemSize elemRep base xs ⊢
      ContainerFocus elemRep (RustElemsAt elemSize elemRep base) (xs.set i)
        (base + BitVec.ofNat 64 (elemSize * i)) x := by
  rcases List.getElem?_eq_some_iff.mp hget with ⟨hi, rfl⟩
  exact rustElemsAt_lookup_acc_lt elemSize elemRep base xs i hi

private theorem list_decomp_two {T : Type} (xs : List T) {i j : Nat}
    (hij : i < j) (hj : j < xs.length) :
    xs = xs.take i ++ [xs[i]'(Nat.lt_trans hij hj)] ++
         (xs.drop (i + 1)).take (j - (i + 1)) ++ [xs[j]'hj] ++ xs.drop (j + 1) := by
  have hi : i < xs.length := Nat.lt_trans hij hj
  have hmid_lt : j - (i + 1) < (xs.drop (i + 1)).length := by simp; omega
  have hdrop_eq := list_decomp_at (xs.drop (i + 1)) hmid_lt
  have hget_mid : (xs.drop (i + 1))[j - (i + 1)]'hmid_lt = xs[j]'hj := by
    simp only [List.getElem_drop]; congr 1; omega
  have hdrop_drop : (xs.drop (i + 1)).drop (j - (i + 1) + 1) = xs.drop (j + 1) := by
    rw [List.drop_drop]; congr 1; omega
  rw [hget_mid, hdrop_drop] at hdrop_eq
  calc xs = xs.take i ++ [xs[i]'hi] ++ xs.drop (i + 1) := list_decomp_at xs hi
    _ = xs.take i ++ [xs[i]'hi] ++
        ((xs.drop (i + 1)).take (j - (i + 1)) ++ [xs[j]'hj] ++ xs.drop (j + 1)) := by rw [← hdrop_eq]
    _ = xs.take i ++ [xs[i]'hi] ++ (xs.drop (i + 1)).take (j - (i + 1)) ++
        [xs[j]'hj] ++ xs.drop (j + 1) := by simp

private theorem list_set2_decomp_two {T : Type} (xs : List T) {i j : Nat}
    (hij : i < j) (hj : j < xs.length) (x' y' : T) :
    (xs.set i x').set j y' =
      xs.take i ++ [x'] ++ (xs.drop (i + 1)).take (j - (i + 1)) ++ [y'] ++ xs.drop (j + 1) := by
  have hi : i < xs.length := Nat.lt_trans hij hj
  have hdecomp := list_decomp_two ((xs.set i x').set j y') hij (by simpa using hj)
  have htake : ((xs.set i x').set j y').take i = xs.take i := by
    apply List.ext_getElem
    · simp
    · intro k _ hk2
      simp only [List.length_take] at hk2
      simp only [List.getElem_take]
      rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
  have hmid : (((xs.set i x').set j y').drop (i + 1)).take (j - (i + 1)) =
      (xs.drop (i + 1)).take (j - (i + 1)) := by
    apply List.ext_getElem
    · simp
    · intro k _ hk2
      simp only [List.length_take, List.length_drop] at hk2
      simp only [List.getElem_take, List.getElem_drop]
      rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
  have hdrop : ((xs.set i x').set j y').drop (j + 1) = xs.drop (j + 1) := by
    apply List.ext_getElem
    · simp
    · intro k _ _
      simp only [List.getElem_drop]
      rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
  have hgi : ((xs.set i x').set j y')[i]'(by simpa using hi) = x' := by
    rw [List.getElem_set_ne (by omega), List.getElem_set_self]
  have hgj : ((xs.set i x').set j y')[j]'(by simpa using hj) = y' := by
    rw [List.getElem_set_self]
  rw [htake, hmid, hdrop, hgi, hgj] at hdecomp
  exact hdecomp

/-- Focus two distinct ordered indices `i < j < xs.length` of `RustElemsAt` as a
    `ContainerFocus2`. -/
theorem rustElemsAt_lookup2_acc {T : Type} (elemSize : Nat)
    (elemRep : BitVec 64 → T → SepProp) (base : BitVec 64)
    (xs : List T) {i j : Nat} (hij : i < j) (hj : j < xs.length) :
    RustElemsAt elemSize elemRep base xs ⊢
      ContainerFocus2 elemRep elemRep (RustElemsAt elemSize elemRep base)
        (fun x' y' => (xs.set i x').set j y')
        (base + BitVec.ofNat 64 (elemSize * i)) (xs[i]'(by omega))
        (base + BitVec.ofNat 64 (elemSize * j)) (xs[j]'hj) := by
  have hlen1 : (xs.take i).length = i := List.length_take_of_le (by omega)
  have hlen_mid : ((xs.drop (i + 1)).take (j - (i + 1))).length = j - (i + 1) :=
    List.length_take_of_le (by simp; omega)
  have hij_sum : i + 1 + (j - (i + 1)) = j := by omega
  refine ContainerFocus2.intro
    (R := RustElemsAt elemSize elemRep base (xs.take i) ∗
          RustElemsAt elemSize elemRep (base + BitVec.ofNat 64 (elemSize * (i + 1)))
            ((xs.drop (i + 1)).take (j - (i + 1))) ∗
          RustElemsAt elemSize elemRep (base + BitVec.ofNat 64 (elemSize * (j + 1)))
            (xs.drop (j + 1))) ?_ ?_
  · conv => lhs; rw [list_decomp_two xs hij hj]
    rw [RustElemsAt_append, RustElemsAt_snoc, RustElemsAt_append, RustElemsAt_snoc]
    simp only [List.length_append, List.length_singleton, hlen1, hlen_mid, hij_sum]
    sep_perm
  · intro x' y'
    conv => rhs; rw [list_set2_decomp_two xs hij hj x' y']
    rw [RustElemsAt_append, RustElemsAt_snoc, RustElemsAt_append, RustElemsAt_snoc]
    simp only [List.length_append, List.length_singleton, hlen1, hlen_mid, hij_sum]
    sep_perm

/-! ## 2. Higher-Order `Vec<T>` (`RustHOVec*` & `RustZstVecAt`) -/

/-- Higher-order heap-buffer ownership for a `RawVec<T>` / `Vec<T>` storing logical elements
    `xs : List T` with element size `elemSize`, element representation `elemRep`, capacity `cap`,
    buffer pointer `ptr`, and allocator block token `block`. -/
@[expose] def RustHOVecBufOwn {T : Type} (block : BitVec 64 → Nat → SepProp)
    (elemSize : Nat) (elemRep : BitVec 64 → T → SepProp)
    (cap : Nat) (ptr : BitVec 64) (xs : List T)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : SepProp :=
  if cap = 0 then
    ⌜xs = [] ∧ ptr ≠ 0#64 ∧ ptr.toNat < 2 ^ 63⌝
  else
    ⌜xs.length ≤ cap ∧ elemSize * cap ≤ maxReq ∧ ptr ≠ 0#64 ∧
      ptr.toNat % 16 = 0 ∧ ptr.toNat + elemSize * cap < 2 ^ 63⌝ ∗
    RustElemsAt elemSize elemRep ptr xs ∗
    ptsToUninit (ptr + BitVec.ofNat 64 (elemSize * xs.length)) (elemSize * (cap - xs.length)) ∗
    block ptr (elemSize * cap)

@[simp] theorem RustHOVecBufOwn.zero_eq {T : Type} (block : BitVec 64 → Nat → SepProp)
    (elemSize : Nat) (elemRep : BitVec 64 → T → SepProp)
    (ptr : BitVec 64) (xs : List T) (maxReq : Nat) :
    RustHOVecBufOwn block elemSize elemRep 0 ptr xs maxReq =
      ⌜xs = [] ∧ ptr ≠ 0#64 ∧ ptr.toNat < 2 ^ 63⌝ := by
  simp [RustHOVecBufOwn]

theorem RustHOVecBufOwn.pos_eq {T : Type} {block : BitVec 64 → Nat → SepProp}
    {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {cap : Nat} (hpos : 0 < cap) (ptr : BitVec 64) (xs : List T) {maxReq : Nat} :
    RustHOVecBufOwn block elemSize elemRep cap ptr xs maxReq =
      (⌜xs.length ≤ cap ∧ elemSize * cap ≤ maxReq ∧ ptr ≠ 0#64 ∧
        ptr.toNat % 16 = 0 ∧ ptr.toNat + elemSize * cap < 2 ^ 63⌝ ∗
       RustElemsAt elemSize elemRep ptr xs ∗
       ptsToUninit (ptr + BitVec.ofNat 64 (elemSize * xs.length)) (elemSize * (cap - xs.length)) ∗
       block ptr (elemSize * cap)) := by
  simp [RustHOVecBufOwn, Nat.ne_of_gt hpos]

/-- Empty dangling `Vec::new()` buffer (`cap = 0`, `xs = []`, non-null `ptr < 2^63`). -/
theorem RustHOVecBufOwn.new_dangling {T : Type} (block : BitVec 64 → Nat → SepProp)
    (elemSize : Nat) (elemRep : BitVec 64 → T → SepProp)
    (ptr : BitVec 64 := 1#64) (hptr_nz : ptr ≠ 0#64 := by decide)
    (hptr_lt : ptr.toNat < 2 ^ 63 := by decide)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) :
    emp ⊢ RustHOVecBufOwn block elemSize elemRep 0 ptr [] maxReq := by
  rw [RustHOVecBufOwn.zero_eq]
  exact pure_intro ⟨rfl, hptr_nz, hptr_lt⟩

theorem RustHOVecBufOwn.mono_block {T : Type} {b1 b2 : BitVec 64 → Nat → SepProp}
    {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {cap : Nat} {ptr : BitVec 64} {xs : List T} {maxReq : Nat}
    (hb : ∀ p n, b1 p n ⊢ b2 p n) :
    RustHOVecBufOwn b1 elemSize elemRep cap ptr xs maxReq ⊢
      RustHOVecBufOwn b2 elemSize elemRep cap ptr xs maxReq := by
  by_cases hcap : cap = 0
  · subst hcap; exact Entails.rfl
  · rw [RustHOVecBufOwn.pos_eq (Nat.pos_of_ne_zero hcap),
        RustHOVecBufOwn.pos_eq (Nat.pos_of_ne_zero hcap)]
    exact sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (hb ptr (elemSize * cap))))

theorem RustHOVecBufOwn.mono_maxReq {T : Type} {block : BitVec 64 → Nat → SepProp}
    {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {cap : Nat} {ptr : BitVec 64} {xs : List T} {m1 m2 : Nat} (hm : m1 ≤ m2) :
    RustHOVecBufOwn block elemSize elemRep cap ptr xs m1 ⊢
      RustHOVecBufOwn block elemSize elemRep cap ptr xs m2 := by
  by_cases hcap : cap = 0
  · subst hcap; exact Entails.rfl
  · rw [RustHOVecBufOwn.pos_eq (Nat.pos_of_ne_zero hcap),
        RustHOVecBufOwn.pos_eq (Nat.pos_of_ne_zero hcap)]
    refine pure_sepConj_elim_left ?_
    rintro ⟨hlen, hreq, hne, hal, hbnd⟩
    exact pure_sepConj_intro_left ⟨hlen, Nat.le_trans hreq hm, hne, hal, hbnd⟩ Entails.rfl

theorem RustHOVecBufOwn.pure_facts {T : Type} {block : BitVec 64 → Nat → SepProp}
    {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {cap : Nat} {ptr : BitVec 64} {xs : List T} {maxReq : Nat} :
    RustHOVecBufOwn block elemSize elemRep cap ptr xs maxReq ⊢
      ⌜xs.length ≤ cap ∧ elemSize * cap ≤ maxReq ∧ ptr ≠ 0#64 ∧
        0 < ptr.toNat ∧ ptr.toNat < 2 ^ 63 ∧
        (0 < cap → ptr.toNat % 16 = 0 ∧ ptr.toNat + elemSize * cap < 2 ^ 63)⌝ := by
  by_cases hcap : cap = 0
  · subst hcap
    rw [RustHOVecBufOwn.zero_eq]
    refine pure_elim ?_
    rintro ⟨rfl, hne, hlt⟩
    have hpos : 0 < ptr.toNat := Nat.pos_of_ne_zero (fun h0 => hne (BitVec.eq_of_toNat_eq h0))
    exact pure_intro ⟨by simp, by simp, hne, hpos, hlt, fun h => absurd h (by omega)⟩
  · rw [RustHOVecBufOwn.pos_eq (Nat.pos_of_ne_zero hcap)]
    refine pure_sepConj_elim_left ?_
    rintro ⟨hlen, hreq, hne, hal, hbnd⟩
    have hpos : 0 < ptr.toNat := Nat.pos_of_ne_zero (fun h0 => hne (BitVec.eq_of_toNat_eq h0))
    exact pure_intro ⟨hlen, hreq, hne, hpos, by omega, fun _ => ⟨hal, hbnd⟩⟩

private theorem list_flatMap_length_const {T : Type} {elemSize : Nat}
    {encode : T → List (BitVec 8)} (henc : ∀ x, (encode x).length = elemSize) (xs : List T) :
    (xs.flatMap encode).length = elemSize * xs.length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, henc x, ih]
    rw [Nat.mul_succ, Nat.add_comm]

/-- Lift byte-level `RustVecBufOwn` (for flat fixed-size encoded elements) into `RustHOVecBufOwn`. -/
theorem RustHOVecBufOwn.of_flatBytes {T : Type} {block : BitVec 64 → Nat → SepProp}
    {elemSize : Nat} {encode : T → List (BitVec 8)}
    {cap : Nat} {ptr : BitVec 64} {xs : List T} {maxReq : Nat}
    (helem : 0 < elemSize) (henc : ∀ x, (encode x).length = elemSize) :
    RustVecBufOwn block elemSize cap ptr (xs.flatMap encode) maxReq ⊢
      RustHOVecBufOwn block elemSize (fun p x => ptsTo p .full (encode x)) cap ptr xs maxReq := by
  have hflen : (xs.flatMap encode).length = elemSize * xs.length :=
    list_flatMap_length_const henc xs
  by_cases hcap : cap = 0
  · subst hcap
    rw [RustVecBufOwn.zero_eq, RustHOVecBufOwn.zero_eq]
    refine pure_sepConj_elim_left ?_
    rintro ⟨_, _, hne, hlt, _⟩
    refine pure_elim ?_
    intro hflat
    have hlen0 : elemSize * xs.length = 0 := by rw [← hflen, hflat]; rfl
    have hxs0 : xs.length = 0 := by
      rcases Nat.mul_eq_zero.mp hlen0 with h | h
      · omega
      · exact h
    exact pure_intro ⟨List.eq_nil_of_length_eq_zero hxs0, hne, hlt⟩
  · have hpos : 0 < cap := Nat.pos_of_ne_zero hcap
    rw [RustVecBufOwn.pos_eq hpos, RustHOVecBufOwn.pos_eq hpos]
    refine pure_sepConj_elim_left ?_
    rintro ⟨hblen, hreq, hne, _, hcapFacts⟩
    rcases hcapFacts hpos with ⟨hal, hva, _⟩
    have hlen_le : xs.length ≤ cap := by
      rw [hflen] at hblen; exact Nat.le_of_mul_le_mul_left hblen helem
    have hbnd63 : ptr.toNat + elemSize * cap < 2 ^ 63 := by
      have hva_lt : USER_VA_LIMIT < 2 ^ 63 := by decide
      omega
    have h264 : elemSize * xs.length ≤ 2 ^ 64 := by
      have := Nat.mul_le_mul_left elemSize hlen_le; omega
    have hsub : elemSize * cap - (xs.flatMap encode).length = elemSize * (cap - xs.length) := by
      rw [hflen, ← Nat.mul_sub]
    rw [hsub, hflen, ← RustElemsAt_flatBytes_eq_ptsTo henc ptr xs h264]
    exact pure_sepConj_intro_left ⟨hlen_le, hreq, hne, hal, hbnd63⟩ Entails.rfl

/-- Lower flat-byte `RustHOVecBufOwn` back to byte-level `RustVecBufOwn`. -/
theorem RustHOVecBufOwn.to_flatBytes {T : Type} {block : BitVec 64 → Nat → SepProp}
    {elemSize : Nat} {encode : T → List (BitVec 8)}
    {cap : Nat} {ptr : BitVec 64} {xs : List T} {maxReq : Nat}
    (helem : 0 < elemSize) (henc : ∀ x, (encode x).length = elemSize) :
    RustHOVecBufOwn block elemSize (fun p x => ptsTo p .full (encode x)) cap ptr xs maxReq ⊢
      RustVecBufOwn block elemSize cap ptr (xs.flatMap encode) maxReq := by
  have hflen : (xs.flatMap encode).length = elemSize * xs.length :=
    list_flatMap_length_const henc xs
  by_cases hcap : cap = 0
  · subst hcap
    rw [RustHOVecBufOwn.zero_eq, RustVecBufOwn.zero_eq, pure_sepConj_pure]
    refine pure_elim ?_
    rintro ⟨rfl, hne, hlt⟩
    exact pure_intro ⟨⟨by simp, Nat.zero_le _, hne, hlt, fun h => absurd h (by omega)⟩, rfl⟩
  · have hpos : 0 < cap := Nat.pos_of_ne_zero hcap
    rw [RustHOVecBufOwn.pos_eq hpos, RustVecBufOwn.pos_eq hpos]
    refine pure_sepConj_elim_left ?_
    rintro ⟨hlen_le, hreq, hne, hal, hbnd63⟩
    have hmul_le : elemSize * xs.length ≤ elemSize * cap := Nat.mul_le_mul_left elemSize hlen_le
    have h264 : elemSize * xs.length ≤ 2 ^ 64 := by omega
    have hsub : elemSize * cap - (xs.flatMap encode).length = elemSize * (cap - xs.length) := by
      rw [hflen, ← Nat.mul_sub]
    rw [RustElemsAt_flatBytes_eq_ptsTo henc ptr xs h264, hsub, hflen]
    by_cases hlt : xs.length < cap
    · have hsp_pos : 0 < elemSize * (cap - xs.length) := Nat.mul_pos helem (Nat.sub_pos_of_lt hlt)
      refine (sepConj_mono Entails.rfl
        (sepConj_mono (assert_pure_left (ptsToUninit_va_bound hsp_pos)) Entails.rfl)).trans ?_
      rw [sepConj_assoc, sepConj_left_comm (ptsTo ptr .full (xs.flatMap encode))]
      refine pure_sepConj_elim_left ?_
      intro hva_off
      have hoff : (ptr + BitVec.ofNat 64 (elemSize * xs.length)).toNat =
          ptr.toNat + elemSize * xs.length := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]
      have hva : ptr.toNat + elemSize * cap ≤ USER_VA_LIMIT := by
        rw [hoff] at hva_off
        have : elemSize * xs.length + elemSize * (cap - xs.length) = elemSize * cap := by
          rw [← Nat.mul_add, Nat.add_sub_cancel' hlen_le]
        omega
      exact pure_sepConj_intro_left ⟨hmul_le, hreq, hne, by omega,
        fun _ => ⟨hal, hva, by omega⟩⟩ (Entails.of_eq (by sep_perm))
    · have heq : xs.length = cap := by omega
      have hpos_len : 0 < (xs.flatMap encode).length := by rw [hflen, heq]; exact Nat.mul_pos helem hpos
      have hne_flat : xs.flatMap encode ≠ [] := List.ne_nil_of_length_pos hpos_len
      refine (sepConj_mono (assert_pure_left (ptsTo_va_bound hne_flat)) Entails.rfl).trans ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left ?_
      intro hva_f
      have hva : ptr.toNat + elemSize * cap ≤ USER_VA_LIMIT := by rw [hflen, heq] at hva_f; exact hva_f
      exact pure_sepConj_intro_left ⟨hmul_le, hreq, hne, by omega,
        fun _ => ⟨hal, hva, by omega⟩⟩ (Entails.of_eq (by sep_perm))

/-- Carve one spare element slot `ptsToUninit (ptr + elemSize * xs.length) elemSize` from
    `RustHOVecBufOwn` when `xs.length < cap`. -/
theorem RustHOVecBufOwn.split_spare_one {T : Type} {block : BitVec 64 → Nat → SepProp}
    {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {cap : Nat} {ptr : BitVec 64} {xs : List T} {maxReq : Nat} (hlt_len : xs.length < cap) :
    RustHOVecBufOwn block elemSize elemRep cap ptr xs maxReq ⊢
      (⌜xs.length + 1 ≤ cap ∧ elemSize * cap ≤ maxReq ∧ ptr ≠ 0#64 ∧
        ptr.toNat % 16 = 0 ∧ ptr.toNat + elemSize * cap < 2 ^ 63⌝ ∗
       RustElemsAt elemSize elemRep ptr xs ∗
       ptsToUninit (ptr + BitVec.ofNat 64 (elemSize * xs.length)) elemSize ∗
       ptsToUninit (ptr + BitVec.ofNat 64 (elemSize * (xs.length + 1)))
         (elemSize * (cap - (xs.length + 1))) ∗
       block ptr (elemSize * cap)) := by
  rw [RustHOVecBufOwn.pos_eq (by omega)]
  refine pure_sepConj_elim_left ?_
  rintro ⟨_, hreq, hne, hal, hbnd⟩
  have hsplit : elemSize * (cap - xs.length) = elemSize + elemSize * (cap - (xs.length + 1)) := by
    have : cap - xs.length = 1 + (cap - (xs.length + 1)) := by omega
    rw [this, Nat.mul_add, Nat.mul_one]
  have hsum264 : elemSize + elemSize * (cap - (xs.length + 1)) ≤ 2 ^ 64 := by
    have := Nat.mul_le_mul_left elemSize (Nat.sub_le cap xs.length); omega
  have haddr : ptr + BitVec.ofNat 64 (elemSize * xs.length) + BitVec.ofNat 64 elemSize =
      ptr + BitVec.ofNat 64 (elemSize * (xs.length + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
  rw [hsplit, ptsToUninit_add hsum264, haddr]
  exact pure_sepConj_intro_left ⟨by omega, hreq, hne, hal, hbnd⟩ (Entails.of_eq (by sep_perm))

/-- Complete a higher-order `Vec<T>::push` by appending
    `elemRep (ptr + elemSize * xs.length) x` into `RustHOVecBufOwn ... (xs ++ [x])`. -/
theorem RustHOVecBufOwn.push_elem {T : Type} {block : BitVec 64 → Nat → SepProp}
    {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {cap : Nat} {ptr : BitVec 64} {xs : List T} {maxReq : Nat} (x : T)
    (hlt_len : xs.length < cap) (hreq : elemSize * cap ≤ maxReq)
    (hne : ptr ≠ 0#64) (hal : ptr.toNat % 16 = 0)
    (hbnd : ptr.toNat + elemSize * cap < 2 ^ 63) :
    (RustElemsAt elemSize elemRep ptr xs ∗
      elemRep (ptr + BitVec.ofNat 64 (elemSize * xs.length)) x ∗
      ptsToUninit (ptr + BitVec.ofNat 64 (elemSize * (xs.length + 1)))
        (elemSize * (cap - (xs.length + 1))) ∗
      block ptr (elemSize * cap)) ⊢
      RustHOVecBufOwn block elemSize elemRep cap ptr (xs ++ [x]) maxReq := by
  rw [RustHOVecBufOwn.pos_eq (by omega), RustElemsAt_snoc]
  simp only [List.length_append, List.length_singleton]
  exact pure_sepConj_intro_left ⟨by omega, hreq, hne, hal, hbnd⟩ (Entails.of_eq (by sep_perm))

/-- Pop the last element `x` from `RustHOVecBufOwn ... (xs ++ [x])`, yielding `elemRep` of the
    popped slot plus a closing wand restoring `RustHOVecBufOwn ... xs` once the slot becomes
    `ptsToUninit`. -/
theorem RustHOVecBufOwn.pop_elem {T : Type} {block : BitVec 64 → Nat → SepProp}
    {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {cap : Nat} {ptr : BitVec 64} {xs : List T} {x : T} {maxReq : Nat} :
    RustHOVecBufOwn block elemSize elemRep cap ptr (xs ++ [x]) maxReq ⊢
      (⌜xs.length < cap ∧ elemSize * cap ≤ maxReq ∧ ptr ≠ 0#64 ∧
        ptr.toNat % 16 = 0 ∧ ptr.toNat + elemSize * cap < 2 ^ 63⌝ ∗
       elemRep (ptr + BitVec.ofNat 64 (elemSize * xs.length)) x ∗
       (ptsToUninit (ptr + BitVec.ofNat 64 (elemSize * xs.length)) elemSize -∗
         RustHOVecBufOwn block elemSize elemRep cap ptr xs maxReq)) := by
  by_cases hcap : cap = 0
  · subst hcap; rw [RustHOVecBufOwn.zero_eq]
    refine pure_elim ?_
    rintro ⟨habs, _, _⟩
    exact absurd habs (List.append_ne_nil_of_right_ne_nil xs (List.cons_ne_nil x []))
  · have hpos : 0 < cap := Nat.pos_of_ne_zero hcap
    rw [RustHOVecBufOwn.pos_eq hpos, RustElemsAt_snoc]
    simp only [List.length_append, List.length_singleton]
    refine pure_sepConj_elim_left ?_
    rintro ⟨hlen, hreq, hne, hal, hbnd⟩
    have hsplit : elemSize * (cap - xs.length) = elemSize + elemSize * (cap - (xs.length + 1)) := by
      have : cap - xs.length = 1 + (cap - (xs.length + 1)) := by omega
      rw [this, Nat.mul_add, Nat.mul_one]
    have hsum264 : elemSize + elemSize * (cap - (xs.length + 1)) ≤ 2 ^ 64 := by
      have := Nat.mul_le_mul_left elemSize (Nat.sub_le cap xs.length); omega
    have haddr : ptr + BitVec.ofNat 64 (elemSize * xs.length) + BitVec.ofNat 64 elemSize =
        ptr + BitVec.ofNat 64 (elemSize * (xs.length + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
    refine pure_sepConj_intro_left ⟨by omega, hreq, hne, hal, hbnd⟩ ?_
    refine (Entails.of_eq (by sep_perm :
      ((RustElemsAt elemSize elemRep ptr xs ∗
          elemRep (ptr + BitVec.ofNat 64 (elemSize * xs.length)) x) ∗
        ptsToUninit (ptr + BitVec.ofNat 64 (elemSize * (xs.length + 1)))
          (elemSize * (cap - (xs.length + 1))) ∗
        block ptr (elemSize * cap)) =
      (elemRep (ptr + BitVec.ofNat 64 (elemSize * xs.length)) x ∗
        (RustElemsAt elemSize elemRep ptr xs ∗
          ptsToUninit (ptr + BitVec.ofNat 64 (elemSize * (xs.length + 1)))
            (elemSize * (cap - (xs.length + 1))) ∗
          block ptr (elemSize * cap))))).trans ?_
    refine sepConj_mono Entails.rfl (sepImp_intro ?_)
    rw [RustHOVecBufOwn.pos_eq hpos, hsplit, ptsToUninit_add hsum264, haddr]
    exact pure_sepConj_intro_left ⟨by omega, hreq, hne, hal, hbnd⟩ (Entails.of_eq (by sep_perm))

/-- Focus element `i < xs.length` of `RustHOVecBufOwn` as a `ContainerFocus`. -/
theorem RustHOVecBufOwn.lookup_acc {T : Type} {block : BitVec 64 → Nat → SepProp}
    {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {cap : Nat} {ptr : BitVec 64} {xs : List T} {maxReq : Nat}
    (i : Nat) (hi : i < xs.length) :
    RustHOVecBufOwn block elemSize elemRep cap ptr xs maxReq ⊢
      ContainerFocus elemRep
        (fun ys => RustHOVecBufOwn block elemSize elemRep cap ptr ys maxReq)
        (xs.set i)
        (ptr + BitVec.ofNat 64 (elemSize * i)) (xs[i]'hi) := by
  by_cases hcap : cap = 0
  · subst hcap; rw [RustHOVecBufOwn.zero_eq]
    refine pure_elim ?_
    rintro ⟨rfl, _, _⟩
    exact absurd hi (by simp)
  · have hpos : 0 < cap := Nat.pos_of_ne_zero hcap
    have htlen : (xs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
    rw [RustHOVecBufOwn.pos_eq hpos]
    refine pure_sepConj_elim_left ?_
    rintro ⟨hlen, hreq, hne, hal, hbnd⟩
    refine ContainerFocus.intro
      (R := RustElemsAt elemSize elemRep ptr (xs.take i) ∗
            RustElemsAt elemSize elemRep (ptr + BitVec.ofNat 64 (elemSize * (i + 1)))
              (xs.drop (i + 1)) ∗
            ptsToUninit (ptr + BitVec.ofNat 64 (elemSize * xs.length))
              (elemSize * (cap - xs.length)) ∗
            block ptr (elemSize * cap)) ?_ ?_
    · have hxs_eq : RustElemsAt elemSize elemRep ptr xs =
          (RustElemsAt elemSize elemRep ptr (xs.take i) ∗
            elemRep (ptr + BitVec.ofNat 64 (elemSize * i)) (xs[i]'hi) ∗
            RustElemsAt elemSize elemRep (ptr + BitVec.ofNat 64 (elemSize * (i + 1)))
              (xs.drop (i + 1))) := by
        conv => lhs; rw [list_decomp_at xs hi]
        rw [RustElemsAt_append, RustElemsAt_snoc]
        simp only [List.length_append, List.length_singleton, htlen]
        sep_perm
      rw [hxs_eq]
      sep_perm
    · intro x'
      rw [RustHOVecBufOwn.pos_eq hpos, List.length_set]
      have hset_eq : RustElemsAt elemSize elemRep ptr (xs.set i x') =
          (RustElemsAt elemSize elemRep ptr (xs.take i) ∗
            elemRep (ptr + BitVec.ofNat 64 (elemSize * i)) x' ∗
            RustElemsAt elemSize elemRep (ptr + BitVec.ofNat 64 (elemSize * (i + 1)))
              (xs.drop (i + 1))) := by
        conv => lhs; rw [list_set_decomp_at xs hi x']
        rw [RustElemsAt_append, RustElemsAt_snoc]
        simp only [List.length_append, List.length_singleton, htlen]
        sep_perm
      rw [hset_eq]
      exact pure_sepConj_intro_left ⟨hlen, hreq, hne, hal, hbnd⟩ (Entails.of_eq (by sep_perm))

/-- Reclaim a live `RustHOVecBufOwn` (`0 < cap`) into uninitialized storage plus `block` via
    `|==>`, given a per-element reclamation view-shift `hreclaim`. -/
theorem RustHOVecBufOwn.reclaim_uninit_bupd {T : Type} {block : BitVec 64 → Nat → SepProp}
    {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {cap : Nat} {ptr : BitVec 64} {xs : List T} {maxReq : Nat} (hcap : 0 < cap)
    (hreclaim : ∀ p x, elemRep p x ⊢ |==> ptsToUninit p elemSize) :
    RustHOVecBufOwn block elemSize elemRep cap ptr xs maxReq ⊢
      |==> (⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ elemSize * cap ≤ maxReq ∧
          ptr.toNat + elemSize * cap < 2 ^ 63⌝ ∗
        ptsToUninit ptr (elemSize * cap) ∗
        block ptr (elemSize * cap)) := by
  rw [RustHOVecBufOwn.pos_eq hcap]
  refine pure_sepConj_elim_left ?_
  rintro ⟨hlen, hreq, hne, hal, hbnd⟩
  have h264_len : elemSize * xs.length ≤ 2 ^ 64 := by
    have := Nat.mul_le_mul_left elemSize hlen; omega
  have hsum : elemSize * cap = elemSize * xs.length + elemSize * (cap - xs.length) := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' hlen]
  have h264_cap : elemSize * xs.length + elemSize * (cap - xs.length) ≤ 2 ^ 64 := by
    rw [← hsum]; omega
  have hjoin :
      ptsToUninit ptr (elemSize * cap) =
        (ptsToUninit ptr (elemSize * xs.length) ∗
          ptsToUninit (ptr + BitVec.ofNat 64 (elemSize * xs.length))
            (elemSize * (cap - xs.length))) := by
    rw [hsum, ptsToUninit_add h264_cap]
  refine (sepConj_mono (RustElemsAt_to_ptsToUninit hreclaim ptr xs h264_len) Entails.rfl).trans ?_
  refine (bupd_frame_r _ _).trans (bupd_mono ?_)
  rw [hjoin]
  exact pure_sepConj_intro_left ⟨hne, hal, hreq, hbnd⟩ (Entails.of_eq (by sep_perm))

/-- Higher-order 16-byte `RawVec<T>` struct `[cap : u64, ptr : u64]` at `selfPtr`. -/
@[expose] def RustHORawVecAt {T : Type} (block : BitVec 64 → Nat → SepProp)
    (elemSize : Nat) (elemRep : BitVec 64 → T → SepProp)
    (selfPtr : BitVec 64) (cap : Nat) (ptr : BitVec 64) (xs : List T)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : SepProp :=
  ⌜selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
  ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗
  ptsToU64 (selfPtr + 8#64) .full ptr ∗
  RustHOVecBufOwn block elemSize elemRep cap ptr xs maxReq

/-- Higher-order 24-byte `Vec<T>` struct `[cap : u64, ptr : u64, len : u64]` at `vecPtr` with
    exposed `(cap, ptr)`. -/
@[expose] def RustHOVecAtPtr {T : Type} (block : BitVec 64 → Nat → SepProp)
    (elemSize : Nat) (elemRep : BitVec 64 → T → SepProp)
    (vecPtr : BitVec 64) (cap : Nat) (ptr : BitVec 64) (xs : List T)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : SepProp :=
  ⌜vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
  ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
  ptsToU64 (vecPtr + 8#64) .full ptr ∗
  ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 xs.length) ∗
  RustHOVecBufOwn block elemSize elemRep cap ptr xs maxReq

/-- Higher-order existential-`(cap, ptr)` 24-byte `Vec<T>` at `vecPtr`. -/
@[expose] def RustHOVecAt {T : Type} (block : BitVec 64 → Nat → SepProp)
    (elemSize : Nat) (elemRep : BitVec 64 → T → SepProp)
    (vecPtr : BitVec 64) (xs : List T)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : SepProp :=
  ∃ₛ (cap : Nat) (ptr : BitVec 64),
    RustHOVecAtPtr block elemSize elemRep vecPtr cap ptr xs maxReq

/-- Higher-order parameterized-layout 24-byte `Vec<T>` at `vecPtr` for non-standard field
    permutations `ofs : RustVecFieldOffsets`. -/
@[expose] def RustHOVecAtLayout {T : Type} (ofs : RustVecFieldOffsets)
    (block : BitVec 64 → Nat → SepProp)
    (elemSize : Nat) (elemRep : BitVec 64 → T → SepProp)
    (vecPtr : BitVec 64) (cap : Nat) (ptr : BitVec 64) (xs : List T)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : SepProp :=
  ⌜vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
  ptsToU64 (vecPtr + BitVec.ofNat 64 ofs.capOff) .full (BitVec.ofNat 64 cap) ∗
  ptsToU64 (vecPtr + BitVec.ofNat 64 ofs.ptrOff) .full ptr ∗
  ptsToU64 (vecPtr + BitVec.ofNat 64 ofs.lenOff) .full (BitVec.ofNat 64 xs.length) ∗
  RustHOVecBufOwn block elemSize elemRep cap ptr xs maxReq

theorem RustHOVecAtLayout_standard_eq {T : Type} (block : BitVec 64 → Nat → SepProp)
    (elemSize : Nat) (elemRep : BitVec 64 → T → SepProp)
    (vecPtr : BitVec 64) (cap : Nat) (ptr : BitVec 64) (xs : List T)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) :
    RustHOVecAtLayout .standard block elemSize elemRep vecPtr cap ptr xs maxReq =
      RustHOVecAtPtr block elemSize elemRep vecPtr cap ptr xs maxReq := by
  simp [RustHOVecAtLayout, RustHOVecAtPtr, RustVecFieldOffsets.standard]

/-- Split `RustHOVecAtPtr` into its 16-byte `RustHORawVecAt` prefix and trailing `len` word. -/
theorem RustHOVecAtPtr.split_rawVec {T : Type} {block : BitVec 64 → Nat → SepProp}
    {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {vecPtr : BitVec 64} {cap : Nat} {ptr : BitVec 64} {xs : List T} {maxReq : Nat} :
    RustHOVecAtPtr block elemSize elemRep vecPtr cap ptr xs maxReq ⊢
      (⌜vecPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
       RustHORawVecAt block elemSize elemRep vecPtr cap ptr xs maxReq ∗
       ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 xs.length)) := by
  unfold RustHOVecAtPtr RustHORawVecAt
  refine pure_sepConj_elim_left ?_
  rintro ⟨hne, hal, hbnd⟩
  refine pure_sepConj_intro_left hbnd ?_
  refine Entails.trans ?_
    (sepConj_mono (pure_sepConj_intro_left ⟨hne, hal, by omega⟩ Entails.rfl) Entails.rfl)
  sep_perm

/-- Reassemble `RustHOVecAtPtr` from `RustHORawVecAt` and the trailing `len` word. -/
theorem RustHOVecAtPtr.of_rawVec {T : Type} {block : BitVec 64 → Nat → SepProp}
    {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {vecPtr : BitVec 64} {cap : Nat} {ptr : BitVec 64} {xs : List T} {maxReq : Nat}
    (hbnd : vecPtr.toNat + 24 ≤ 2 ^ 64) :
    (RustHORawVecAt block elemSize elemRep vecPtr cap ptr xs maxReq ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 xs.length)) ⊢
      RustHOVecAtPtr block elemSize elemRep vecPtr cap ptr xs maxReq := by
  unfold RustHOVecAtPtr RustHORawVecAt
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left ?_
  rintro ⟨hne, hal, _⟩
  exact pure_sepConj_intro_left ⟨hne, hal, hbnd⟩ (Entails.of_eq (by sep_perm))

/-- Zero-sized `Vec<T>` (`elemSize = 0`) at `vecPtr`: `cap = usize::MAX`, non-null dangling `ptr`,
    `len = xs.length`, `RustElemsAt 0 elemRep ptr xs`, and zero heap allocation. -/
@[expose] def RustZstVecAt {T : Type} (elemRep : BitVec 64 → T → SepProp)
    (vecPtr : BitVec 64) (xs : List T) : SepProp :=
  ∃ₛ (ptr : BitVec 64),
    ⌜vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
      ptr ≠ 0#64 ∧ ptr.toNat < 2 ^ 63 ∧ xs.length < 2 ^ 64⌝ ∗
    ptsToU64 vecPtr .full 0xffff_ffff_ffff_ffff#64 ∗
    ptsToU64 (vecPtr + 8#64) .full ptr ∗
    ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 xs.length) ∗
    RustElemsAt 0 elemRep ptr xs

/-! ## 3. Higher-Order `Box<T>` & `Arc<T>` -/

/-- Higher-order heap-allocated `Box<T>` ownership for non-ZST element size `0 < elemSize`. -/
@[expose] def RustBoxAt {T : Type} (block : BitVec 64 → Nat → SepProp)
    (elemSize : Nat) (elemRep : BitVec 64 → T → SepProp)
    (ptr : BitVec 64) (x : T) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : SepProp :=
  ⌜0 < elemSize ∧ elemSize ≤ maxReq ∧ ptr ≠ 0#64 ∧
    ptr.toNat % 16 = 0 ∧ ptr.toNat + elemSize < 2 ^ 63⌝ ∗
  elemRep ptr x ∗
  block ptr elemSize

/-- Mutable-borrow (`DerefMut`) `ContainerFocus` accessor for `RustBoxAt`. -/
theorem RustBoxAt.lookup_acc {T : Type} {block : BitVec 64 → Nat → SepProp}
    {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {ptr : BitVec 64} {x : T} {maxReq : Nat} :
    RustBoxAt block elemSize elemRep ptr x maxReq ⊢
      ContainerFocus elemRep
        (fun y => RustBoxAt block elemSize elemRep ptr y maxReq) id ptr x := by
  refine ContainerFocus.intro
    (R := ⌜0 < elemSize ∧ elemSize ≤ maxReq ∧ ptr ≠ 0#64 ∧
            ptr.toNat % 16 = 0 ∧ ptr.toNat + elemSize < 2 ^ 63⌝ ∗ block ptr elemSize) ?_ ?_
  · unfold RustBoxAt; sep_perm
  · intro x'; unfold RustBoxAt; sep_perm

/-- Reclaim a `RustBoxAt` into `ptsToUninit ptr elemSize ∗ block ptr elemSize` via `|==>`. -/
theorem RustBoxAt.reclaim_uninit_bupd {T : Type} {block : BitVec 64 → Nat → SepProp}
    {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {ptr : BitVec 64} {x : T} {maxReq : Nat}
    (hreclaim : elemRep ptr x ⊢ |==> ptsToUninit ptr elemSize) :
    RustBoxAt block elemSize elemRep ptr x maxReq ⊢
      |==> (⌜0 < elemSize ∧ elemSize ≤ maxReq ∧ ptr ≠ 0#64 ∧
          ptr.toNat % 16 = 0 ∧ ptr.toNat + elemSize < 2 ^ 63⌝ ∗
        ptsToUninit ptr elemSize ∗ block ptr elemSize) := by
  unfold RustBoxAt
  exact bupd_frame_mid hreclaim

/-- Higher-order zero-sized `Box<T>` ownership (non-null dangling pointer, zero heap allocation). -/
@[expose] def RustBoxZstAt {T : Type} (elemRep : BitVec 64 → T → SepProp)
    (ptr : BitVec 64) (x : T) : SepProp :=
  ⌜ptr ≠ 0#64⌝ ∗ elemRep ptr x

/-- Mutable-borrow `ContainerFocus` accessor for `RustBoxZstAt`. -/
theorem RustBoxZstAt.lookup_acc {T : Type} {elemRep : BitVec 64 → T → SepProp}
    {ptr : BitVec 64} {x : T} :
    RustBoxZstAt elemRep ptr x ⊢
      ContainerFocus elemRep (fun y => RustBoxZstAt elemRep ptr y) id ptr x := by
  refine ContainerFocus.intro (R := ⌜ptr ≠ 0#64⌝) ?_ ?_
  · unfold RustBoxZstAt; sep_perm
  · intro x'; unfold RustBoxZstAt; sep_perm

/-- Higher-order `ArcInner<T>` heap allocation ownership (`[strong : AtomicUsize, weak : AtomicUsize,
    padding (valOff - 16), data : T]`). -/
@[expose] def RustArcInnerAt {T : Type} (block : BitVec 64 → Nat → SepProp)
    (valOff allocSize : Nat) (elemRep : BitVec 64 → T → SepProp)
    (innerPtr : BitVec 64) (strong weak : BitVec 64) (x : T)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : SepProp :=
  ⌜16 ≤ valOff ∧ valOff ≤ allocSize ∧ allocSize ≤ maxReq ∧
    innerPtr ≠ 0#64 ∧ innerPtr.toNat % 16 = 0 ∧ innerPtr.toNat + allocSize < 2 ^ 63⌝ ∗
  ptsToU64 innerPtr .full strong ∗
  ptsToU64 (innerPtr + 8#64) .full weak ∗
  ptsToUninit (innerPtr + 16#64) (valOff - 16) ∗
  elemRep (innerPtr + BitVec.ofNat 64 valOff) x ∗
  block innerPtr allocSize

/-- Uniquely owned `Arc<T>` (`strong = 1`, `weak = 1`), permitting mutable access (`Arc::get_mut`). -/
@[expose] def RustArcUniqueAt {T : Type} (block : BitVec 64 → Nat → SepProp)
    (valOff allocSize : Nat) (elemRep : BitVec 64 → T → SepProp)
    (innerPtr : BitVec 64) (x : T) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : SepProp :=
  RustArcInnerAt block valOff allocSize elemRep innerPtr 1#64 1#64 x maxReq

/-- Mutable-borrow (`Arc::get_mut`) `ContainerFocus` accessor for `RustArcUniqueAt`. -/
theorem RustArcUniqueAt.lookup_acc {T : Type} {block : BitVec 64 → Nat → SepProp}
    {valOff allocSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {innerPtr : BitVec 64} {x : T} {maxReq : Nat} :
    RustArcUniqueAt block valOff allocSize elemRep innerPtr x maxReq ⊢
      ContainerFocus elemRep
        (fun y => RustArcUniqueAt block valOff allocSize elemRep innerPtr y maxReq)
        id (innerPtr + BitVec.ofNat 64 valOff) x := by
  refine ContainerFocus.intro
    (R := ⌜16 ≤ valOff ∧ valOff ≤ allocSize ∧ allocSize ≤ maxReq ∧
            innerPtr ≠ 0#64 ∧ innerPtr.toNat % 16 = 0 ∧ innerPtr.toNat + allocSize < 2 ^ 63⌝ ∗
          ptsToU64 innerPtr .full 1#64 ∗ ptsToU64 (innerPtr + 8#64) .full 1#64 ∗
          ptsToUninit (innerPtr + 16#64) (valOff - 16) ∗ block innerPtr allocSize) ?_ ?_
  · unfold RustArcUniqueAt RustArcInnerAt; sep_perm
  · intro x'; unfold RustArcUniqueAt RustArcInnerAt; sep_perm

/-! ## 4. Higher-Order Callback Contracts (`Drop` / `Hash` / `Eq` / `Ord`) -/

/-- Rust `core::cmp::Ordering` byte discriminant (`Less = -1 (0xff)`, `Equal = 0`, `Greater = 1`). -/
@[expose] def orderingToByte : Ordering → BitVec 8
  | .lt => 0xff#8
  | .eq => 0#8
  | .gt => 1#8

/-- Higher-order AAPCS64 contract for a `core::ptr::drop_in_place<T>` callback at `dropPc`
    (`x0 = elemPtr`), consuming `elemRep p x ∗ pool` and returning `ptsToUninit p elemSize ∗ pool`. -/
structure DropAtomContract {T : Type} (elemSize : Nat)
    (elemRep : BitVec 64 → T → SepProp)
    (onExit : ProcessOutcome → Prop) (ctx : SepProp)
    (dropPc : BitVec 64) (pool : SepProp) (stackNeed : Nat := 0) : Prop where
  call_ok : ∀ (p : BitVec 64) (x : T),
    AbiCallOk onExit dropPc ctx
      { stackNeed := stackNeed
        pre := fun rb => ⌜rb.x0 = p⌝ ∗ elemRep p x ∗ pool
        post := fun _ _ => ptsToUninit p elemSize ∗ pool }

/-- Frame an additional spatial resource `extra` onto a `DropAtomContract`'s `pool`. -/
theorem DropAtomContract.frame_pool {T : Type} {elemSize : Nat}
    {elemRep : BitVec 64 → T → SepProp}
    {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    {dropPc : BitVec 64} {pool : SepProp} {stackNeed : Nat}
    (h : DropAtomContract elemSize elemRep onExit ctx dropPc pool stackNeed) (extra : SepProp) :
    DropAtomContract elemSize elemRep onExit ctx dropPc (pool ∗ extra) stackNeed where
  call_ok p x := by
    have hf := (h.call_ok p x).frame extra
    refine AbiCallOk.conseq (by simp [AbiSpec.frame]) (fun rb => ?_) (fun _ _ => ?_) hf
    · dsimp only [AbiSpec.frame]; sep_perm
    · dsimp only [AbiSpec.frame]; sep_perm

/-- Construct a `DropAtomContract` for a 1-instruction `RET` no-op drop stub whenever
    `elemRep p x ⊢ |==> ptsToUninit p elemSize`. -/
theorem DropAtomContract.of_noop_ret {T : Type} {elemSize : Nat}
    {elemRep : BitVec 64 → T → SepProp}
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {pool : SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hbnd : 4 ≤ atom.bytes.length := by decide)
    (hnorel : relocSiteAt atom.relocs 0 = none := by decide)
    (halign : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes 0) = some (.ret Reg.lr) := by decide)
    (hreclaim : ∀ p x, elemRep p x ⊢ |==> ptsToUninit p elemSize) :
    DropAtomContract elemSize elemRep onExit ctx (pl.atomAddr atom.id) pool 0 where
  call_ok p x := by
    intro rb cap hsp hcap
    dsimp only []
    refine Reaches.mono_pre (Entails.of_eq (by sep_perm :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (⌜rb.x0 = p⌝ ∗ elemRep p x ∗ pool)) =
      (⌜rb.x0 = p⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ elemRep p x ∗ pool)))) ?_
    apply Reaches.pure_left
    intro hx0
    subst hx0
    have hnoop :=
      (AtomSep.ABI.Rust.drop_noop_ret_ok (onExit := onExit) (ctx := ctx)
        (atom := atom) (pl := pl) (size := elemSize)
        (liveRep := fun addr => elemRep addr x)
        hctx hbnd hnorel halign hdec (fun addr => hreclaim addr x)).frame pool
    have hrun := hnoop rb cap hsp hcap
    dsimp only [AbiSpec.frame, AtomSep.ABI.Rust.drop_noop_spec,
      AtomSep.ABI.Rust.dropInPlaceSpec] at hrun
    refine Reaches.conseq (Entails.of_eq (by sep_perm)) (fun pc' => ?_) hrun
    refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
    exact Entails.of_eq (by sep_perm)

/-- Higher-order AAPCS64 contract for a read-only hash callback at `hashPc`
    (`x0 = elemPtr → x0 = hashFn x`), preserving `elemRep p x`. -/
structure HashAtomContract {T : Type}
    (elemRep : BitVec 64 → T → SepProp) (hashFn : T → BitVec 64)
    (onExit : ProcessOutcome → Prop) (ctx : SepProp)
    (hashPc : BitVec 64) (stackNeed : Nat := 0) : Prop where
  call_ok : ∀ (p : BitVec 64) (x : T),
    AbiCallOk onExit hashPc ctx
      { stackNeed := stackNeed
        pre := fun rb => ⌜rb.x0 = p⌝ ∗ elemRep p x
        post := fun _ rb' => ⌜rb'.x0 = hashFn x⌝ ∗ elemRep p x }

/-- Higher-order AAPCS64 contract for an equality callback `PartialEq::eq(&T, &T) -> bool` at
    `eqPc` (`x0 = p₁`, `x1 = p₂`, returning `1#8` / `0#8` in `rb'.x0.truncate 8`), preserving
    both `elemRep p₁ x₁` and `elemRep p₂ x₂`. -/
structure EqAtomContract {T : Type}
    (elemRep : BitVec 64 → T → SepProp) (eqFn : T → T → Bool)
    (onExit : ProcessOutcome → Prop) (ctx : SepProp)
    (eqPc : BitVec 64) (stackNeed : Nat := 0) : Prop where
  call_ok : ∀ (p₁ p₂ : BitVec 64) (x₁ x₂ : T),
    AbiCallOk onExit eqPc ctx
      { stackNeed := stackNeed
        pre := fun rb => ⌜rb.x0 = p₁ ∧ rb.x1 = p₂⌝ ∗ elemRep p₁ x₁ ∗ elemRep p₂ x₂
        post := fun _ rb' =>
          ⌜rb'.x0.truncate 8 = (if eqFn x₁ x₂ then 1#8 else 0#8)⌝ ∗
          elemRep p₁ x₁ ∗ elemRep p₂ x₂ }

/-- Higher-order AAPCS64 contract for an ordering callback `Ord::cmp(&T, &T) -> Ordering` at
    `cmpPc` (`x0 = p₁`, `x1 = p₂`, returning `0xff#8` / `0#8` / `1#8` in `rb'.x0.truncate 8`),
    preserving both `elemRep p₁ x₁` and `elemRep p₂ x₂`. -/
structure OrdAtomContract {T : Type}
    (elemRep : BitVec 64 → T → SepProp) (cmpFn : T → T → Ordering)
    (onExit : ProcessOutcome → Prop) (ctx : SepProp)
    (cmpPc : BitVec 64) (stackNeed : Nat := 0) : Prop where
  call_ok : ∀ (p₁ p₂ : BitVec 64) (x₁ x₂ : T),
    AbiCallOk onExit cmpPc ctx
      { stackNeed := stackNeed
        pre := fun rb => ⌜rb.x0 = p₁ ∧ rb.x1 = p₂⌝ ∗ elemRep p₁ x₁ ∗ elemRep p₂ x₂
        post := fun _ rb' =>
          ⌜rb'.x0.truncate 8 = orderingToByte (cmpFn x₁ x₂)⌝ ∗
          elemRep p₁ x₁ ∗ elemRep p₂ x₂ }

end VerifiedLibraries.RustStd

end
