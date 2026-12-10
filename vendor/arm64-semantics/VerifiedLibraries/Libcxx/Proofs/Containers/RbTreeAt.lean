/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic
public import VerifiedLibraries.Libcxx.Proofs.Pure.RbTree
public import VerifiedLibraries.Libcxx.Proofs.Containers.ElemRep
import ProofLib.Sep.Tactics

/-!
# Parametric LLVM `libc++` `std::__tree` Separation-Logic Representations (`VerifiedLibraries.Libcxx.Proofs.Containers.RbTreeAt`)

Higher-order separation-logic representations for LLVM `22.1.8` `libc++` `std::__tree` (backing
`std::map<K, V>` and `std::set<K>`):
- `CxxRbNodeHdrAt`: 32-byte `__tree_node_base<void*>` link header (`+0` left, `+8` right,
  `+16` parent, `+24` `is_black` byte + 7 tail padding bytes).
- `CxxRbSubtreeAt`: recursive linked red-black subtree parametric over `valOff`, `nodeBlock`,
  and `kvRep : BitVec 64 → K → V → SepProp`.
- `CxxRbTreeAtPtr`, `CxxRbTreeAt`, `CxxRbTreeRbAt`, and `CxxRbTreeInvAt`: 24-byte `std::__tree`
  header (`__begin_node_`, `__pair1_` end-node, `__size_`) + subtree, in pure-invariant-separate
  and combined (`RbInv` / `BstInv lt`) forms.
- Structural, covariance, and `CxxFocus` ramified-frame lookup/update lemmas (`rbUpdateAt`,
  `cxxRbSubtreeAt_focus_root_kv`, `cxxRbSubtreeAt_lookup_acc`, `cxxRbTreeAt_lookup_acc`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx

open AtomSep

/-! ## 1. Pure In-Place Value Update Along In-Order Lookup (`rbUpdateAt`) -/

/-- Replace the value at the first in-order node matching `key` under `cmp`, preserving tree
    shape, stored keys, and node colors (modeling in-place `map[k] = v'`). -/
@[expose] def rbUpdateAt {K V : Type} (cmp : K → K → Ordering) (key : K) (v' : V) :
    Pure.RbTree K V → Pure.RbTree K V
  | .nil => .nil
  | .node c l k v r =>
    if (l.toList.find? (fun p => cmp key p.1 == .eq)).isSome then
      .node c (rbUpdateAt cmp key v' l) k v r
    else if cmp key k == .eq then
      .node c l k v' r
    else
      .node c l k v (rbUpdateAt cmp key v' r)

@[simp] theorem rbUpdateAt_nil {K V : Type} (cmp : K → K → Ordering) (key : K) (v' : V) :
    rbUpdateAt cmp key v' (.nil : Pure.RbTree K V) = .nil := rfl

theorem rbUpdateAt_size {K V : Type} (cmp : K → K → Ordering) (key : K) (v' : V)
    (t : Pure.RbTree K V) : (rbUpdateAt cmp key v' t).size = t.size := by
  induction t with
  | nil => rfl
  | node c l k v r ihl ihr =>
    simp only [rbUpdateAt]; split
    · simp [ihl]
    · split <;> simp [ihr]

theorem rbUpdateAt_eq_nil_iff {K V : Type} (cmp : K → K → Ordering) (key : K) (v' : V)
    (t : Pure.RbTree K V) : rbUpdateAt cmp key v' t = .nil ↔ t = .nil := by
  cases t with
  | nil => simp [rbUpdateAt]
  | node c l k v r =>
    simp only [rbUpdateAt]; split
    · simp
    · split <;> simp

theorem rbUpdateAt_keys {K V : Type} (cmp : K → K → Ordering) (key : K) (v' : V)
    (t : Pure.RbTree K V) : (rbUpdateAt cmp key v' t).keys = t.keys := by
  induction t with
  | nil => rfl
  | node c l k v r ihl ihr =>
    simp only [rbUpdateAt]; split
    · simp [Pure.RbTree.keys_node, ihl]
    · split <;> simp [Pure.RbTree.keys_node, ihr]

theorem rbUpdateAt_allKeys {K V : Type} {P : K → Prop} (cmp : K → K → Ordering)
    (key : K) (v' : V) (t : Pure.RbTree K V) :
    Pure.RbTree.AllKeys P (rbUpdateAt cmp key v' t) ↔ Pure.RbTree.AllKeys P t := by
  rw [Pure.RbTree.allKeys_iff_mem_toList, Pure.RbTree.allKeys_iff_mem_toList]
  have hkeys := rbUpdateAt_keys cmp key v' t
  simp only [Pure.RbTree.keys] at hkeys
  constructor <;> intro h p hp
  · rcases List.mem_map.1 (hkeys ▸ List.mem_map.2 ⟨p, hp, rfl⟩) with ⟨q, hq, hq1⟩
    exact hq1 ▸ h q hq
  · rcases List.mem_map.1 (hkeys.symm ▸ List.mem_map.2 ⟨p, hp, rfl⟩) with ⟨q, hq, hq1⟩
    exact hq1 ▸ h q hq

theorem rbUpdateAt_isBlackRoot {K V : Type} (cmp : K → K → Ordering) (key : K) (v' : V)
    (t : Pure.RbTree K V) : (rbUpdateAt cmp key v' t).isBlackRoot = t.isBlackRoot := by
  cases t with
  | nil => rfl
  | node c l k v r =>
    simp only [rbUpdateAt]; split
    · cases c <;> simp
    · split <;> cases c <;> simp

theorem rbUpdateAt_blackHeight {K V : Type} (cmp : K → K → Ordering) (key : K) (v' : V)
    (t : Pure.RbTree K V) : (rbUpdateAt cmp key v' t).blackHeight = t.blackHeight := by
  induction t with
  | nil => rfl
  | node c l k v r ihl _ =>
    simp only [rbUpdateAt]; split
    · cases c <;> simp [ihl]
    · split <;> cases c <;> simp

theorem rbUpdateAt_find_self {K V : Type} (cmp : K → K → Ordering) (key : K) (v v' : V)
    {t : Pure.RbTree K V}
    (hfind : (t.toList.find? (fun p => cmp key p.1 == .eq)).map Prod.snd = some v) :
    ((rbUpdateAt cmp key v' t).toList.find? (fun p => cmp key p.1 == .eq)).map Prod.snd =
      some v' := by
  induction t with
  | nil => simp at hfind
  | node c l k w r ihl ihr =>
    simp only [Pure.RbTree.toList_node, List.find?_append] at hfind
    simp only [rbUpdateAt]
    cases hl : l.toList.find? (fun p => cmp key p.1 == .eq) with
    | some kv =>
      simp only [Option.isSome_some, ite_true, Pure.RbTree.toList_node, List.find?_append]
      rw [hl] at hfind
      simp only [Option.some_or, Option.map_some, Option.some.injEq] at hfind
      have hsub := ihl (by rw [hl]; simp [hfind])
      cases hnew : (rbUpdateAt cmp key v' l).toList.find? (fun p => cmp key p.1 == .eq) with
      | none => rw [hnew] at hsub; simp at hsub
      | some kv' => rw [hnew] at hsub; simpa [Option.some_or] using hsub
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
      rw [hl] at hfind; simp only [Option.none_or] at hfind
      cases hcmp : cmp key k == .eq with
      | true => simp [Pure.RbTree.toList_node, List.find?_append, hl, hcmp]
      | false =>
        simp only [Bool.false_eq_true, ite_false, Pure.RbTree.toList_node, List.find?_append,
          hl, Option.none_or]
        simp only [List.find?_cons, hcmp, List.find?_nil, Option.none_or] at hfind ⊢
        exact ihr hfind

theorem rbUpdateAt_find_ne {K V : Type} {lt : K → K → Prop} {cmp : K → K → Ordering}
    (hord : Pure.RbTree.StrictWeakOrder lt cmp) {key key' : K} (hne : cmp key' key ≠ .eq)
    (v' : V) (t : Pure.RbTree K V) :
    ((rbUpdateAt cmp key v' t).toList.find? (fun p => cmp key' p.1 == .eq)) =
      t.toList.find? (fun p => cmp key' p.1 == .eq) := by
  induction t with
  | nil => rfl
  | node c l k w r ihl ihr =>
    simp only [rbUpdateAt]; split
    · simp [Pure.RbTree.toList_node, List.find?_append, ihl]
    · split
      · rename_i hcmp
        have hcmpEq : cmp key k = .eq := eq_of_beq hcmp
        have hne' : (cmp key' k == .eq) = false := by
          cases hc : cmp key' k with
          | lt => rfl | gt => rfl
          | eq =>
            exfalso; apply hne; rw [hord.cmp_eq_iff]
            have h2 := (hord.cmp_eq_iff key' k).1 hc
            exact ⟨fun h => h2.1 (hord.equiv_subst_right hcmpEq h),
                   fun h => h2.2 (hord.equiv_subst_left hcmpEq h)⟩
        simp [Pure.RbTree.toList_node, List.find?_append, hne']
      · simp only [Pure.RbTree.toList_node, List.find?_append, List.find?_cons]
        cases cmp key' k == .eq <;> simp [ihr]

theorem rbUpdateAt_self {K V : Type} (cmp : K → K → Ordering) {key : K} {v : V}
    {t : Pure.RbTree K V}
    (hfind : (t.toList.find? (fun p => cmp key p.1 == .eq)).map Prod.snd = some v) :
    rbUpdateAt cmp key v t = t := by
  induction t with
  | nil => simp at hfind
  | node c l k w r ihl ihr =>
    simp only [Pure.RbTree.toList_node, List.find?_append] at hfind
    simp only [rbUpdateAt]
    cases hl : l.toList.find? (fun p => cmp key p.1 == .eq) with
    | some kv =>
      simp only [Option.isSome_some, ite_true]
      rw [hl] at hfind
      simp only [Option.some_or, Option.map_some, Option.some.injEq] at hfind
      rw [ihl (by rw [hl]; simp [hfind])]
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
      rw [hl] at hfind; simp only [Option.none_or] at hfind
      cases hcmp : cmp key k == .eq with
      | true =>
        simp only [ite_true]
        simp only [List.find?_cons, hcmp, Option.some_or, Option.map_some, Option.some.injEq] at hfind
        rw [hfind]
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        simp only [List.find?_cons, hcmp, List.find?_nil, Option.none_or] at hfind
        rw [ihr hfind]

/-! ## 2. 32-Byte `__tree_node_base<void*>` Header (`CxxRbNodeHdrAt`) -/

/-- 32-byte LLVM `libc++` `__tree_node_base<void*>` header at `nodePtr`:
    `+0` `__left_`, `+8` `__right_`, `+16` `__parent_`, `+24` `__is_black_`, `+25..+31` padding. -/
@[expose] def CxxRbNodeHdrAt (nodePtr leftPtr rightPtr parentPtr : BitVec 64)
    (c : Pure.RBColor) (dq : Dfrac := .full) : SepProp :=
  ⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % 8 = 0 ∧ nodePtr.toNat + Pure.NODE_HEADER_SIZE ≤ 2 ^ 64⌝ ∗
  ptsToU64 nodePtr dq leftPtr ∗
  ptsToU64 (nodePtr + 8#64) dq rightPtr ∗
  ptsToU64 (nodePtr + 16#64) dq parentPtr ∗
  ptsToU8 (nodePtr + 24#64) dq (Pure.isBlackByte c) ∗
  (∃ₛ pad : List (BitVec 8), ⌜pad.length = 7⌝ ∗ ptsTo (nodePtr + 25#64) dq pad)

private theorem pack_pad7 (addr : BitVec 64) (dq : Dfrac) (pad : List (BitVec 8))
    (hpad : pad.length = 7) :
    ptsTo addr dq pad ⊢ (∃ₛ p : List (BitVec 8), ⌜p.length = 7⌝ ∗ ptsTo addr dq p) :=
  Entails.trans (pure_sepConj_intro_left hpad Entails.rfl)
    (sepExists_intro (fun p : List (BitVec 8) => ⌜p.length = 7⌝ ∗ ptsTo addr dq p) pad)

private theorem elim_pure_tail5 {A B C D E Q : SepProp} {φ : Prop}
    (h : φ → (A ∗ B ∗ C ∗ D ∗ E) ⊢ Q) : (A ∗ B ∗ C ∗ D ∗ ⌜φ⌝ ∗ E) ⊢ Q :=
  Entails.trans (by sep_perm : (A ∗ B ∗ C ∗ D ∗ ⌜φ⌝ ∗ E) ⊢ ⌜φ⌝ ∗ A ∗ B ∗ C ∗ D ∗ E)
    (pure_sepConj_elim_left h)

private theorem ptsToU64_to_uninit (addr v : BitVec 64) :
    ptsToU64 addr .full v ⊢ |==> ptsToUninit addr 8 := by
  have hlen : (Arm64.leBytes64 v).length = 8 := rfl
  simpa [ptsToU64, hlen] using ptsTo_uninit_of_full addr (Arm64.leBytes64 v)

/-- Split an owned `CxxRbNodeHdrAt` across `q1 + q2`. -/
theorem cxxRbNodeHdrAt_split_own (nodePtr leftPtr rightPtr parentPtr : BitVec 64)
    (c : Pure.RBColor) (q1 q2 : Qp) :
    CxxRbNodeHdrAt nodePtr leftPtr rightPtr parentPtr c (.own (q1 + q2)) ⊢
      CxxRbNodeHdrAt nodePtr leftPtr rightPtr parentPtr c (.own q1) ∗
      CxxRbNodeHdrAt nodePtr leftPtr rightPtr parentPtr c (.own q2) := by
  simp only [CxxRbNodeHdrAt, ptsToU64, ptsToU8]
  refine pure_sepConj_elim_left (fun h => ?_)
  rw [sepExists_sepConj_right, sepExists_sepConj_right,
      sepExists_sepConj_right, sepExists_sepConj_right]
  refine sepExists_elim (fun pad => elim_pure_tail5 (fun hpad => ?_))
  rw [ptsTo_split_own nodePtr q1 q2, ptsTo_split_own (nodePtr + 8#64) q1 q2,
      ptsTo_split_own (nodePtr + 16#64) q1 q2, ptsTo_split_own (nodePtr + 24#64) q1 q2,
      ptsTo_split_own (nodePtr + 25#64) q1 q2]
  refine Entails.trans
    (by sep_perm :
      ((ptsTo nodePtr (.own q1) (Arm64.leBytes64 leftPtr) ∗ ptsTo nodePtr (.own q2) (Arm64.leBytes64 leftPtr)) ∗
       (ptsTo (nodePtr + 8#64) (.own q1) (Arm64.leBytes64 rightPtr) ∗ ptsTo (nodePtr + 8#64) (.own q2) (Arm64.leBytes64 rightPtr)) ∗
       (ptsTo (nodePtr + 16#64) (.own q1) (Arm64.leBytes64 parentPtr) ∗ ptsTo (nodePtr + 16#64) (.own q2) (Arm64.leBytes64 parentPtr)) ∗
       (ptsTo (nodePtr + 24#64) (.own q1) [Pure.isBlackByte c] ∗ ptsTo (nodePtr + 24#64) (.own q2) [Pure.isBlackByte c]) ∗
       (ptsTo (nodePtr + 25#64) (.own q1) pad ∗ ptsTo (nodePtr + 25#64) (.own q2) pad)) ⊢
      ((ptsTo nodePtr (.own q1) (Arm64.leBytes64 leftPtr) ∗ ptsTo (nodePtr + 8#64) (.own q1) (Arm64.leBytes64 rightPtr) ∗
        ptsTo (nodePtr + 16#64) (.own q1) (Arm64.leBytes64 parentPtr) ∗ ptsTo (nodePtr + 24#64) (.own q1) [Pure.isBlackByte c] ∗
        ptsTo (nodePtr + 25#64) (.own q1) pad) ∗
       (ptsTo nodePtr (.own q2) (Arm64.leBytes64 leftPtr) ∗ ptsTo (nodePtr + 8#64) (.own q2) (Arm64.leBytes64 rightPtr) ∗
        ptsTo (nodePtr + 16#64) (.own q2) (Arm64.leBytes64 parentPtr) ∗ ptsTo (nodePtr + 24#64) (.own q2) [Pure.isBlackByte c] ∗
        ptsTo (nodePtr + 25#64) (.own q2) pad)))
    (sepConj_mono ?_ ?_)
  · exact pure_sepConj_intro_left h (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (pack_pad7 _ (.own q1) pad hpad)))))
  · exact pure_sepConj_intro_left h (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (pack_pad7 _ (.own q2) pad hpad)))))

/-- Reclaim an exclusive 32-byte `CxxRbNodeHdrAt` into contiguous `ptsToUninit nodePtr 32`. -/
theorem cxxRbNodeHdrAt_to_ptsToUninit (nodePtr leftPtr rightPtr parentPtr : BitVec 64)
    (c : Pure.RBColor) :
    CxxRbNodeHdrAt nodePtr leftPtr rightPtr parentPtr c .full ⊢
      |==> ptsToUninit nodePtr Pure.NODE_HEADER_SIZE := by
  simp only [CxxRbNodeHdrAt]
  refine pure_sepConj_elim_left (fun _ => ?_)
  rw [sepExists_sepConj_right, sepExists_sepConj_right,
      sepExists_sepConj_right, sepExists_sepConj_right]
  refine sepExists_elim (fun pad => elim_pure_tail5 (fun hpad => ?_))
  have h24 : ptsToU8 (nodePtr + 24#64) .full (Pure.isBlackByte c) ⊢
      |==> ptsToUninit (nodePtr + 24#64) 1 := by
    simpa [ptsToU8] using ptsTo_uninit_of_full (nodePtr + 24#64) [Pure.isBlackByte c]
  have h25 : ptsTo (nodePtr + 25#64) .full pad ⊢ |==> ptsToUninit (nodePtr + 25#64) 7 := by
    simpa [hpad] using ptsTo_uninit_of_full (nodePtr + 25#64) pad
  have hmerge :
      (ptsToUninit nodePtr 8 ∗ ptsToUninit (nodePtr + 8#64) 8 ∗
       ptsToUninit (nodePtr + 16#64) 8 ∗ ptsToUninit (nodePtr + 24#64) 1 ∗
       ptsToUninit (nodePtr + 25#64) 7) ⊢ ptsToUninit nodePtr Pure.NODE_HEADER_SIZE := by
    have ha1 := ptsToUninit_add (addr := nodePtr + 24#64) (m := 1) (n := 7) (by omega)
    have ha2 := ptsToUninit_add (addr := nodePtr + 16#64) (m := 8) (n := 8) (by omega)
    have ha3 := ptsToUninit_add (addr := nodePtr + 8#64) (m := 8) (n := 16) (by omega)
    have ha4 := ptsToUninit_add (addr := nodePtr) (m := 8) (n := 24) (by omega)
    have o1 : nodePtr + 24#64 + BitVec.ofNat 64 1 = nodePtr + 25#64 := by bv_omega
    have o2 : nodePtr + 16#64 + BitVec.ofNat 64 8 = nodePtr + 24#64 := by bv_omega
    have o3 : nodePtr + 8#64 + BitVec.ofNat 64 8 = nodePtr + 16#64 := by bv_omega
    rw [o1] at ha1; rw [o2] at ha2; rw [o3] at ha3
    rw [← ha1, ← ha2, ← ha3, ← ha4]; exact Entails.rfl
  refine Entails.trans
    (sepConj_mono (ptsToU64_to_uninit nodePtr leftPtr)
      (sepConj_mono (ptsToU64_to_uninit (nodePtr + 8#64) rightPtr)
        (sepConj_mono (ptsToU64_to_uninit (nodePtr + 16#64) parentPtr)
          (sepConj_mono h24 h25)))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (bupd_sepConj _ _)))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_sepConj _ _))) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) ?_
  exact Entails.trans (bupd_sepConj _ _) (bupd_mono hmerge)

/-! ## 3. Recursive Linked Red-Black Subtree (`CxxRbSubtreeAt`) -/

/-- Recursive separation-logic ownership of a linked LLVM `libc++` `std::__tree` subtree rooted at
    `rootPtr` with parent link `parentPtr`, payload byte offset `valOff`, per-node allocator block
    token `nodeBlock`, and parametric key-value payload predicate `kvRep`. -/
@[expose] def CxxRbSubtreeAt {K V : Type} (valOff : Nat)
    (nodeBlock : BitVec 64 → SepProp)
    (kvRep : BitVec 64 → K → V → SepProp)
    (parentPtr rootPtr : BitVec 64) : Pure.RbTree K V → SepProp
  | .nil => ⌜rootPtr = 0#64⌝
  | .node c l k v r =>
      ⌜rootPtr ≠ 0#64⌝ ∗
      ∃ₛ (lPtr rPtr : BitVec 64),
        CxxRbNodeHdrAt rootPtr lPtr rPtr parentPtr c .full ∗
        kvRep (rootPtr + BitVec.ofNat 64 valOff) k v ∗
        nodeBlock rootPtr ∗
        CxxRbSubtreeAt valOff nodeBlock kvRep rootPtr lPtr l ∗
        CxxRbSubtreeAt valOff nodeBlock kvRep rootPtr rPtr r

@[simp] theorem cxxRbSubtreeAt_nil {K V : Type} (valOff : Nat)
    (nodeBlock : BitVec 64 → SepProp) (kvRep : BitVec 64 → K → V → SepProp)
    (parentPtr rootPtr : BitVec 64) :
    CxxRbSubtreeAt valOff nodeBlock kvRep parentPtr rootPtr (.nil : Pure.RbTree K V) =
      ⌜rootPtr = 0#64⌝ := rfl

@[simp] theorem cxxRbSubtreeAt_node {K V : Type} (valOff : Nat)
    (nodeBlock : BitVec 64 → SepProp) (kvRep : BitVec 64 → K → V → SepProp)
    (parentPtr rootPtr : BitVec 64)
    (c : Pure.RBColor) (l : Pure.RbTree K V) (k : K) (v : V) (r : Pure.RbTree K V) :
    CxxRbSubtreeAt valOff nodeBlock kvRep parentPtr rootPtr (.node c l k v r) =
      (⌜rootPtr ≠ 0#64⌝ ∗
       ∃ₛ (lPtr rPtr : BitVec 64),
         CxxRbNodeHdrAt rootPtr lPtr rPtr parentPtr c .full ∗
         kvRep (rootPtr + BitVec.ofNat 64 valOff) k v ∗
         nodeBlock rootPtr ∗
         CxxRbSubtreeAt valOff nodeBlock kvRep rootPtr lPtr l ∗
         CxxRbSubtreeAt valOff nodeBlock kvRep rootPtr rPtr r) := rfl

private theorem pack_subtree_node {K V : Type} (valOff : Nat)
    (nodeBlock : BitVec 64 → SepProp) (kvRep : BitVec 64 → K → V → SepProp)
    (parentPtr rootPtr lPtr rPtr : BitVec 64)
    (c : Pure.RBColor) (l : Pure.RbTree K V) (k : K) (v : V) (r : Pure.RbTree K V)
    (hne : rootPtr ≠ 0#64) :
    (CxxRbNodeHdrAt rootPtr lPtr rPtr parentPtr c .full ∗
     kvRep (rootPtr + BitVec.ofNat 64 valOff) k v ∗
     nodeBlock rootPtr ∗
     CxxRbSubtreeAt valOff nodeBlock kvRep rootPtr lPtr l ∗
     CxxRbSubtreeAt valOff nodeBlock kvRep rootPtr rPtr r) ⊢
      CxxRbSubtreeAt valOff nodeBlock kvRep parentPtr rootPtr (.node c l k v r) := by
  simp only [cxxRbSubtreeAt_node]
  refine pure_sepConj_intro_left hne (Entails.trans
    (sepExists_intro (fun rP =>
      CxxRbNodeHdrAt rootPtr lPtr rP parentPtr c .full ∗
      kvRep (rootPtr + BitVec.ofNat 64 valOff) k v ∗ nodeBlock rootPtr ∗
      CxxRbSubtreeAt valOff nodeBlock kvRep rootPtr lPtr l ∗
      CxxRbSubtreeAt valOff nodeBlock kvRep rootPtr rP r) rPtr)
    (sepExists_intro (fun lP =>
      ∃ₛ rP,
        CxxRbNodeHdrAt rootPtr lP rP parentPtr c .full ∗
        kvRep (rootPtr + BitVec.ofNat 64 valOff) k v ∗ nodeBlock rootPtr ∗
        CxxRbSubtreeAt valOff nodeBlock kvRep rootPtr lP l ∗
        CxxRbSubtreeAt valOff nodeBlock kvRep rootPtr rP r) lPtr))

/-- Null root pointer iff the logical subtree is `.nil`. -/
theorem cxxRbSubtreeAt_root_eq_zero_iff {K V : Type} (valOff : Nat)
    (nodeBlock : BitVec 64 → SepProp) (kvRep : BitVec 64 → K → V → SepProp)
    (parentPtr rootPtr : BitVec 64) (t : Pure.RbTree K V) :
    CxxRbSubtreeAt valOff nodeBlock kvRep parentPtr rootPtr t ⊢
      ⌜rootPtr = 0#64 ↔ t = .nil⌝ := by
  cases t with
  | nil => exact pure_elim (fun h => pure_intro ⟨fun _ => rfl, fun _ => h⟩)
  | node c l k v r =>
    simp only [cxxRbSubtreeAt_node]
    exact pure_sepConj_elim_left (fun hne => pure_intro ⟨fun h0 => absurd h0 hne, fun h => by cases h⟩)

/-- Covariance of `CxxRbSubtreeAt` in the payload predicate `kvRep`. -/
theorem cxxRbSubtreeAt_mono_kv {K V : Type} {valOff : Nat}
    {nodeBlock : BitVec 64 → SepProp}
    {kvRep₁ kvRep₂ : BitVec 64 → K → V → SepProp}
    (hmono : ∀ p k v, kvRep₁ p k v ⊢ kvRep₂ p k v)
    (parentPtr rootPtr : BitVec 64) (t : Pure.RbTree K V) :
    CxxRbSubtreeAt valOff nodeBlock kvRep₁ parentPtr rootPtr t ⊢
      CxxRbSubtreeAt valOff nodeBlock kvRep₂ parentPtr rootPtr t := by
  induction t generalizing parentPtr rootPtr with
  | nil => exact Entails.rfl
  | node c l k v r ihl ihr =>
    simp only [cxxRbSubtreeAt_node]
    refine sepConj_mono_right _ (sepExists_mono (fun lPtr => sepExists_mono (fun rPtr => ?_)))
    exact sepConj_mono_right _ (sepConj_mono (hmono _ k v)
      (sepConj_mono_right _ (sepConj_mono (ihl rootPtr lPtr) (ihr rootPtr rPtr))))

/-- Covariance of `CxxRbSubtreeAt` in the per-node allocator block token `nodeBlock`. -/
theorem cxxRbSubtreeAt_mono_block {K V : Type} {valOff : Nat}
    {nodeBlock₁ nodeBlock₂ : BitVec 64 → SepProp}
    {kvRep : BitVec 64 → K → V → SepProp}
    (hmono : ∀ p, nodeBlock₁ p ⊢ nodeBlock₂ p)
    (parentPtr rootPtr : BitVec 64) (t : Pure.RbTree K V) :
    CxxRbSubtreeAt valOff nodeBlock₁ kvRep parentPtr rootPtr t ⊢
      CxxRbSubtreeAt valOff nodeBlock₂ kvRep parentPtr rootPtr t := by
  induction t generalizing parentPtr rootPtr with
  | nil => exact Entails.rfl
  | node c l k v r ihl ihr =>
    simp only [cxxRbSubtreeAt_node]
    refine sepConj_mono_right _ (sepExists_mono (fun lPtr => sepExists_mono (fun rPtr => ?_)))
    exact sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono (hmono rootPtr) (sepConj_mono (ihl rootPtr lPtr) (ihr rootPtr rPtr))))

/-! ## 4. 24-Byte `std::__tree` Header (`CxxRbTreeAtPtr`, `CxxRbTreeAt`, `CxxRbTreeRbAt`, `CxxRbTreeInvAt`) -/

/-- Exposed-pointer 24-byte LLVM `libc++` `std::__tree` header + owned subtree at `treePtr`:
    `+0` `__begin_node_`, `+8` `__pair1_` end-node `__left_` (`rootPtr`), `+16` `__size_`. -/
@[expose] def CxxRbTreeAtPtr {K V : Type} (valOff : Nat)
    (nodeBlock : BitVec 64 → SepProp)
    (kvRep : BitVec 64 → K → V → SepProp)
    (treePtr beginPtr rootPtr : BitVec 64) (t : Pure.RbTree K V) : SepProp :=
  ⌜treePtr ≠ 0#64 ∧ treePtr.toNat % 8 = 0 ∧
    treePtr.toNat + Pure.TREE_HEADER_SIZE ≤ 2 ^ 64 ∧
    t.size < 2 ^ 64 ∧
    (t = .nil → beginPtr = treePtr + 8#64) ∧
    (t ≠ .nil → beginPtr ≠ 0#64 ∧ beginPtr ≠ treePtr + 8#64)⌝ ∗
  ptsToU64 treePtr .full beginPtr ∗
  ptsToU64 (treePtr + 8#64) .full rootPtr ∗
  ptsToU64 (treePtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
  CxxRbSubtreeAt valOff nodeBlock kvRep (treePtr + 8#64) rootPtr t

/-- Pure-invariant-separate 24-byte `std::__tree` ownership at `treePtr`. -/
@[expose] def CxxRbTreeAt {K V : Type} (valOff : Nat)
    (nodeBlock : BitVec 64 → SepProp)
    (kvRep : BitVec 64 → K → V → SepProp)
    (treePtr : BitVec 64) (t : Pure.RbTree K V) : SepProp :=
  ∃ₛ (beginPtr rootPtr : BitVec 64),
    CxxRbTreeAtPtr valOff nodeBlock kvRep treePtr beginPtr rootPtr t

/-- Balanced `std::__tree` ownership combining `CxxRbTreeAt` with `Pure.RbTree.RbInv`. -/
@[expose] def CxxRbTreeRbAt {K V : Type} (valOff : Nat)
    (nodeBlock : BitVec 64 → SepProp)
    (kvRep : BitVec 64 → K → V → SepProp)
    (treePtr : BitVec 64) (t : Pure.RbTree K V) : SepProp :=
  ⌜t.RbInv⌝ ∗ CxxRbTreeAt valOff nodeBlock kvRep treePtr t

/-- Combined red-black + BST invariant ownership of `std::__tree` ordered by `lt`. -/
@[expose] def CxxRbTreeInvAt {K V : Type} (lt : K → K → Prop) (valOff : Nat)
    (nodeBlock : BitVec 64 → SepProp)
    (kvRep : BitVec 64 → K → V → SepProp)
    (treePtr : BitVec 64) (t : Pure.RbTree K V) : SepProp :=
  ⌜t.RbInv ∧ t.BstInv lt⌝ ∗ CxxRbTreeAt valOff nodeBlock kvRep treePtr t

/-- Default-constructed empty `std::__tree` (`__begin_node_ = treePtr + 8`, `__left_ = 0`,
    `__size_ = 0`) with exposed pointers. -/
theorem cxxRbTreeAtPtr_empty {K V : Type} {valOff : Nat}
    {nodeBlock : BitVec 64 → SepProp} {kvRep : BitVec 64 → K → V → SepProp}
    {treePtr : BitVec 64}
    (hne : treePtr ≠ 0#64) (hal : treePtr.toNat % 8 = 0)
    (hbnd : treePtr.toNat + Pure.TREE_HEADER_SIZE ≤ 2 ^ 64) :
    (ptsToU64 treePtr .full (treePtr + 8#64) ∗
     ptsToU64 (treePtr + 8#64) .full 0#64 ∗
     ptsToU64 (treePtr + 16#64) .full 0#64) ⊢
      CxxRbTreeAtPtr valOff nodeBlock kvRep treePtr (treePtr + 8#64) 0#64
        (.nil : Pure.RbTree K V) := by
  simp only [CxxRbTreeAtPtr, cxxRbSubtreeAt_nil, Pure.RbTree.size_nil]
  refine pure_sepConj_intro_left
    ⟨hne, hal, hbnd, by omega, fun _ => trivial, fun h => absurd rfl h⟩ ?_
  have h0 : BitVec.ofNat 64 0 = 0#64 := rfl
  rw [h0]
  have h1 :
      (ptsToU64 treePtr .full (treePtr + 8#64) ∗ ptsToU64 (treePtr + 8#64) .full 0#64 ∗
       ptsToU64 (treePtr + 16#64) .full 0#64) ⊢
      (ptsToU64 treePtr .full (treePtr + 8#64) ∗ ptsToU64 (treePtr + 8#64) .full 0#64 ∗
       ptsToU64 (treePtr + 16#64) .full 0#64 ∗ emp) := by sep_perm
  exact Entails.trans h1
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (pure_intro trivial))))

/-- Default-constructed empty `CxxRbTreeAt` (`__begin_node_ = treePtr + 8`, `__left_ = 0`,
    `__size_ = 0`). -/
theorem cxxRbTreeAt_empty {K V : Type} {valOff : Nat}
    {nodeBlock : BitVec 64 → SepProp} {kvRep : BitVec 64 → K → V → SepProp}
    {treePtr : BitVec 64}
    (hne : treePtr ≠ 0#64) (hal : treePtr.toNat % 8 = 0)
    (hbnd : treePtr.toNat + Pure.TREE_HEADER_SIZE ≤ 2 ^ 64) :
    (ptsToU64 treePtr .full (treePtr + 8#64) ∗
     ptsToU64 (treePtr + 8#64) .full 0#64 ∗
     ptsToU64 (treePtr + 16#64) .full 0#64) ⊢
      CxxRbTreeAt valOff nodeBlock kvRep treePtr (.nil : Pure.RbTree K V) := by
  simp only [CxxRbTreeAt]
  exact Entails.trans
    (cxxRbTreeAtPtr_empty (valOff := valOff) (nodeBlock := nodeBlock) (kvRep := kvRep) hne hal hbnd)
    (Entails.trans
      (sepExists_intro (fun rP => CxxRbTreeAtPtr valOff nodeBlock kvRep treePtr (treePtr + 8#64) rP .nil) 0#64)
      (sepExists_intro (fun bP => ∃ₛ rP, CxxRbTreeAtPtr valOff nodeBlock kvRep treePtr bP rP .nil)
        (treePtr + 8#64)))

/-- Default-constructed empty `CxxRbTreeRbAt` (automatically satisfying `Pure.RbTree.rbInv_nil`). -/
theorem cxxRbTreeRbAt_empty {K V : Type} {valOff : Nat}
    {nodeBlock : BitVec 64 → SepProp} {kvRep : BitVec 64 → K → V → SepProp}
    {treePtr : BitVec 64}
    (hne : treePtr ≠ 0#64) (hal : treePtr.toNat % 8 = 0)
    (hbnd : treePtr.toNat + Pure.TREE_HEADER_SIZE ≤ 2 ^ 64) :
    (ptsToU64 treePtr .full (treePtr + 8#64) ∗
     ptsToU64 (treePtr + 8#64) .full 0#64 ∗
     ptsToU64 (treePtr + 16#64) .full 0#64) ⊢
      CxxRbTreeRbAt valOff nodeBlock kvRep treePtr (.nil : Pure.RbTree K V) :=
  pure_sepConj_intro_left Pure.RbTree.rbInv_nil (cxxRbTreeAt_empty hne hal hbnd)

/-- Covariance of `CxxRbTreeAt` in `kvRep`. -/
theorem cxxRbTreeAt_mono_kv {K V : Type} {valOff : Nat}
    {nodeBlock : BitVec 64 → SepProp}
    {kvRep₁ kvRep₂ : BitVec 64 → K → V → SepProp}
    (hmono : ∀ p k v, kvRep₁ p k v ⊢ kvRep₂ p k v)
    (treePtr : BitVec 64) (t : Pure.RbTree K V) :
    CxxRbTreeAt valOff nodeBlock kvRep₁ treePtr t ⊢
      CxxRbTreeAt valOff nodeBlock kvRep₂ treePtr t := by
  simp only [CxxRbTreeAt, CxxRbTreeAtPtr]
  refine sepExists_mono (fun _ => sepExists_mono (fun rootPtr => ?_))
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (cxxRbSubtreeAt_mono_kv hmono (treePtr + 8#64) rootPtr t))))

/-- Covariance of `CxxRbTreeAt` in `nodeBlock`. -/
theorem cxxRbTreeAt_mono_block {K V : Type} {valOff : Nat}
    {nodeBlock₁ nodeBlock₂ : BitVec 64 → SepProp}
    {kvRep : BitVec 64 → K → V → SepProp}
    (hmono : ∀ p, nodeBlock₁ p ⊢ nodeBlock₂ p)
    (treePtr : BitVec 64) (t : Pure.RbTree K V) :
    CxxRbTreeAt valOff nodeBlock₁ kvRep treePtr t ⊢
      CxxRbTreeAt valOff nodeBlock₂ kvRep treePtr t := by
  simp only [CxxRbTreeAt, CxxRbTreeAtPtr]
  refine sepExists_mono (fun _ => sepExists_mono (fun rootPtr => ?_))
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (cxxRbSubtreeAt_mono_block hmono (treePtr + 8#64) rootPtr t))))

/-! ## 5. Ramified-Frame Focus & In-Place Lookup/Update (`CxxFocus`) -/

/-- Focus the root node's `(k, v)` payload inside `CxxRbSubtreeAt` as a `CxxFocus`. -/
theorem cxxRbSubtreeAt_focus_root_kv {K V : Type}
    (valOff : Nat) (nodeBlock : BitVec 64 → SepProp)
    (kvRep : BitVec 64 → K → V → SepProp)
    (parentPtr rootPtr : BitVec 64)
    (c : Pure.RBColor) (l : Pure.RbTree K V) (k : K) (v : V) (r : Pure.RbTree K V) :
    CxxRbSubtreeAt valOff nodeBlock kvRep parentPtr rootPtr (.node c l k v r) ⊢
      CxxFocus (fun p (kv : K × V) => kvRep p kv.1 kv.2)
        (CxxRbSubtreeAt valOff nodeBlock kvRep parentPtr rootPtr)
        (fun kv' => .node c l kv'.1 kv'.2 r)
        (rootPtr + BitVec.ofNat 64 valOff) (k, v) := by
  simp only [cxxRbSubtreeAt_node]
  refine pure_sepConj_elim_left (fun hne => sepExists_elim (fun lPtr => sepExists_elim (fun rPtr => ?_)))
  refine CxxFocus.intro
    (R := CxxRbNodeHdrAt rootPtr lPtr rPtr parentPtr c .full ∗ nodeBlock rootPtr ∗
          CxxRbSubtreeAt valOff nodeBlock kvRep rootPtr lPtr l ∗
          CxxRbSubtreeAt valOff nodeBlock kvRep rootPtr rPtr r)
    (by sep_perm) (fun kv' => Entails.trans (by sep_perm)
      (pack_subtree_node valOff nodeBlock kvRep parentPtr rootPtr lPtr rPtr c l kv'.1 kv'.2 r hne))

/-- Focus only the value `v` at the root node (keeping key `k` fixed) as a `CxxFocus`. -/
theorem cxxRbSubtreeAt_focus_root_val {K V : Type}
    (valOff : Nat) (nodeBlock : BitVec 64 → SepProp)
    (kvRep : BitVec 64 → K → V → SepProp)
    (parentPtr rootPtr : BitVec 64)
    (c : Pure.RBColor) (l : Pure.RbTree K V) (k : K) (v : V) (r : Pure.RbTree K V) :
    CxxRbSubtreeAt valOff nodeBlock kvRep parentPtr rootPtr (.node c l k v r) ⊢
      CxxFocus (fun p v' => kvRep p k v')
        (CxxRbSubtreeAt valOff nodeBlock kvRep parentPtr rootPtr)
        (fun v' => .node c l k v' r)
        (rootPtr + BitVec.ofNat 64 valOff) v := by
  simp only [cxxRbSubtreeAt_node]
  refine pure_sepConj_elim_left (fun hne => sepExists_elim (fun lPtr => sepExists_elim (fun rPtr => ?_)))
  refine CxxFocus.intro
    (R := CxxRbNodeHdrAt rootPtr lPtr rPtr parentPtr c .full ∗ nodeBlock rootPtr ∗
          CxxRbSubtreeAt valOff nodeBlock kvRep rootPtr lPtr l ∗
          CxxRbSubtreeAt valOff nodeBlock kvRep rootPtr rPtr r)
    (by sep_perm) (fun v' => Entails.trans (by sep_perm)
      (pack_subtree_node valOff nodeBlock kvRep parentPtr rootPtr lPtr rPtr c l k v' r hne))

private theorem pack_lookup_exists {K V : Type} (cmp : K → K → Ordering) (valOff : Nat)
    (kvRep : BitVec 64 → K → V → SepProp)
    (containerRep : Pure.RbTree K V → SepProp)
    (update : V → Pure.RbTree K V) (key : K) (v : V)
    (nodePtr : BitVec 64) (kStored : K)
    (hne : nodePtr ≠ 0#64) (hcmp : cmp key kStored = .eq) :
    CxxFocus (fun p v' => kvRep p kStored v') containerRep update
      (nodePtr + BitVec.ofNat 64 valOff) v ⊢
      ∃ₛ (nP : BitVec 64) (kS : K),
        ⌜nP ≠ 0#64 ∧ cmp key kS = .eq⌝ ∗
        CxxFocus (fun p v' => kvRep p kS v') containerRep update
          (nP + BitVec.ofNat 64 valOff) v :=
  Entails.trans (pure_sepConj_intro_left ⟨hne, hcmp⟩ Entails.rfl)
    (Entails.trans
      (sepExists_intro (fun kS => ⌜nodePtr ≠ 0#64 ∧ cmp key kS = .eq⌝ ∗
        CxxFocus (fun p v' => kvRep p kS v') containerRep update
          (nodePtr + BitVec.ofNat 64 valOff) v) kStored)
      (sepExists_intro (fun nP => ∃ₛ kS, ⌜nP ≠ 0#64 ∧ cmp key kS = .eq⌝ ∗
        CxxFocus (fun p v' => kvRep p kS v') containerRep update
          (nP + BitVec.ofNat 64 valOff) v) nodePtr))

private theorem cxxRbSubtreeAt_find_acc {K V : Type} (cmp : K → K → Ordering)
    (valOff : Nat) (nodeBlock : BitVec 64 → SepProp)
    (kvRep : BitVec 64 → K → V → SepProp)
    (parentPtr rootPtr : BitVec 64) (t : Pure.RbTree K V) {key : K} {v : V}
    (hfind : (t.toList.find? (fun p => cmp key p.1 == .eq)).map Prod.snd = some v) :
    CxxRbSubtreeAt valOff nodeBlock kvRep parentPtr rootPtr t ⊢
      ∃ₛ (nodePtr : BitVec 64) (kStored : K),
        ⌜nodePtr ≠ 0#64 ∧ cmp key kStored = .eq⌝ ∗
        CxxFocus (fun p v' => kvRep p kStored v')
          (CxxRbSubtreeAt valOff nodeBlock kvRep parentPtr rootPtr)
          (fun v' => rbUpdateAt cmp key v' t)
          (nodePtr + BitVec.ofNat 64 valOff) v := by
  induction t generalizing parentPtr rootPtr with
  | nil => simp at hfind
  | node c l k w r ihl ihr =>
    simp only [Pure.RbTree.toList_node, List.find?_append] at hfind
    cases hl : l.toList.find? (fun p => cmp key p.1 == .eq) with
    | some kv =>
      rw [hl] at hfind
      simp only [Option.some_or, Option.map_some, Option.some.injEq] at hfind
      have hupd : (fun v' => rbUpdateAt cmp key v' (.node c l k w r)) =
          (fun v' => .node c (rbUpdateAt cmp key v' l) k w r) := by
        funext v'; simp [rbUpdateAt, hl]
      rw [hupd]; simp only [cxxRbSubtreeAt_node]
      refine pure_sepConj_elim_left (fun hne => sepExists_elim (fun lPtr => sepExists_elim (fun rPtr => ?_)))
      let F : SepProp :=
        CxxRbNodeHdrAt rootPtr lPtr rPtr parentPtr c .full ∗
        kvRep (rootPtr + BitVec.ofNat 64 valOff) k w ∗
        nodeBlock rootPtr ∗ CxxRbSubtreeAt valOff nodeBlock kvRep rootPtr rPtr r
      have hsub := ihl rootPtr lPtr (by rw [hl]; simp [hfind])
      refine Entails.trans (by dsimp only [F]; sep_perm) (Entails.trans (sepConj_mono_left F hsub) ?_)
      rw [sepExists_sepConj_left]; refine sepExists_elim (fun nodePtr => ?_)
      rw [sepExists_sepConj_left]; refine sepExists_elim (fun kStored => ?_)
      rw [sepConj_assoc]; refine pure_sepConj_elim_left (fun ⟨hnp, hcmp⟩ => ?_)
      refine Entails.trans (CxxFocus.reframe _ _ _ _ _ F) ?_
      refine Entails.trans (CxxFocus.mono_container (fun l' =>
        Entails.trans (by dsimp only [F]; sep_perm)
          (pack_subtree_node valOff nodeBlock kvRep parentPtr rootPtr lPtr rPtr c l' k w r hne))) ?_
      exact pack_lookup_exists cmp valOff kvRep _ _ key v nodePtr kStored hnp hcmp
    | none =>
      rw [hl] at hfind; simp only [Option.none_or] at hfind
      cases hcmp : cmp key k == .eq with
      | true =>
        simp only [List.find?_cons, hcmp, Option.some_or, Option.map_some, Option.some.injEq] at hfind
        subst hfind
        have hupd : (fun v' => rbUpdateAt cmp key v' (.node c l k w r)) =
            (fun v' => .node c l k v' r) := by
          funext v'; simp [rbUpdateAt, hl, hcmp]
        rw [hupd]; simp only [cxxRbSubtreeAt_node]
        refine pure_sepConj_elim_left (fun hne => ?_)
        refine Entails.trans (pure_sepConj_intro_left hne Entails.rfl) ?_
        refine Entails.trans (cxxRbSubtreeAt_focus_root_val valOff nodeBlock kvRep
          parentPtr rootPtr c l k w r) ?_
        exact pack_lookup_exists cmp valOff kvRep _ _ key w rootPtr k hne (eq_of_beq hcmp)
      | false =>
        simp only [List.find?_cons, hcmp, List.find?_nil, Option.none_or] at hfind
        have hupd : (fun v' => rbUpdateAt cmp key v' (.node c l k w r)) =
            (fun v' => .node c l k w (rbUpdateAt cmp key v' r)) := by
          funext v'; simp [rbUpdateAt, hl, hcmp]
        rw [hupd]; simp only [cxxRbSubtreeAt_node]
        refine pure_sepConj_elim_left (fun hne => sepExists_elim (fun lPtr => sepExists_elim (fun rPtr => ?_)))
        let F : SepProp :=
          CxxRbNodeHdrAt rootPtr lPtr rPtr parentPtr c .full ∗
          kvRep (rootPtr + BitVec.ofNat 64 valOff) k w ∗
          nodeBlock rootPtr ∗ CxxRbSubtreeAt valOff nodeBlock kvRep rootPtr lPtr l
        have hsub := ihr rootPtr rPtr hfind
        refine Entails.trans (by dsimp only [F]; sep_perm) (Entails.trans (sepConj_mono_left F hsub) ?_)
        rw [sepExists_sepConj_left]; refine sepExists_elim (fun nodePtr => ?_)
        rw [sepExists_sepConj_left]; refine sepExists_elim (fun kStored => ?_)
        rw [sepConj_assoc]; refine pure_sepConj_elim_left (fun ⟨hnp, hcmp'⟩ => ?_)
        refine Entails.trans (CxxFocus.reframe _ _ _ _ _ F) ?_
        refine Entails.trans (CxxFocus.mono_container (fun r' =>
          Entails.trans (by dsimp only [F]; sep_perm)
            (pack_subtree_node valOff nodeBlock kvRep parentPtr rootPtr lPtr rPtr c l k w r' hne))) ?_
        exact pack_lookup_exists cmp valOff kvRep _ _ key v nodePtr kStored hnp hcmp'

/-- Parametric ramified-frame lookup for `CxxRbSubtreeAt`: given `Pure.RbTree.StrictWeakOrder lt cmp`,
    `t.BstInv lt`, and `t.lookup cmp key = some v`, yields a `CxxFocus` on the matching node's
    value `v` so in-place updates (`map[k] = v'`) re-plug cleanly preserving size, keys, root
    color, black-height, and lookup behavior across all keys. -/
theorem cxxRbSubtreeAt_lookup_acc {K V : Type} {lt : K → K → Prop} {cmp : K → K → Ordering}
    (hord : Pure.RbTree.StrictWeakOrder lt cmp)
    (valOff : Nat) (nodeBlock : BitVec 64 → SepProp)
    (kvRep : BitVec 64 → K → V → SepProp)
    (parentPtr rootPtr : BitVec 64) {t : Pure.RbTree K V}
    (hbst : t.BstInv lt) {key : K} {v : V}
    (hlookup : t.lookup cmp key = some v) :
    CxxRbSubtreeAt valOff nodeBlock kvRep parentPtr rootPtr t ⊢
      ∃ₛ (nodePtr : BitVec 64) (kStored : K),
        ⌜nodePtr ≠ 0#64 ∧ cmp key kStored = .eq ∧
          ∀ v', (rbUpdateAt cmp key v' t).size = t.size ∧
                (rbUpdateAt cmp key v' t).keys = t.keys ∧
                (rbUpdateAt cmp key v' t).isBlackRoot = t.isBlackRoot ∧
                (rbUpdateAt cmp key v' t).blackHeight = t.blackHeight ∧
                ((rbUpdateAt cmp key v' t).toList.find? (fun p => cmp key p.1 == .eq)).map Prod.snd =
                  some v' ∧
                (∀ k', cmp k' key ≠ .eq →
                  ((rbUpdateAt cmp key v' t).toList.find? (fun p => cmp k' p.1 == .eq)) =
                    t.toList.find? (fun p => cmp k' p.1 == .eq))⌝ ∗
        CxxFocus (fun p v' => kvRep p kStored v')
          (CxxRbSubtreeAt valOff nodeBlock kvRep parentPtr rootPtr)
          (fun v' => rbUpdateAt cmp key v' t)
          (nodePtr + BitVec.ofNat 64 valOff) v := by
  have hfind : (t.toList.find? (fun p => cmp key p.1 == .eq)).map Prod.snd = some v := by
    rw [← Pure.RbTree.lookup_toList hord hbst key]; exact hlookup
  refine Entails.trans (cxxRbSubtreeAt_find_acc cmp valOff nodeBlock kvRep
    parentPtr rootPtr t hfind) ?_
  refine sepExists_mono (fun _ => sepExists_mono (fun _ => pure_sepConj_elim_left (fun ⟨hne, hcmp⟩ => ?_)))
  exact pure_sepConj_intro_left ⟨hne, hcmp, fun v' =>
    ⟨rbUpdateAt_size cmp key v' t, rbUpdateAt_keys cmp key v' t,
     rbUpdateAt_isBlackRoot cmp key v' t, rbUpdateAt_blackHeight cmp key v' t,
     rbUpdateAt_find_self cmp key v v' hfind,
     fun k' hne' => rbUpdateAt_find_ne hord hne' v' t⟩⟩ Entails.rfl

/-- Lift `cxxRbSubtreeAt_lookup_acc` to `CxxRbTreeAt`, preserving header size and pointers. -/
theorem cxxRbTreeAt_lookup_acc {K V : Type} {lt : K → K → Prop} {cmp : K → K → Ordering}
    (hord : Pure.RbTree.StrictWeakOrder lt cmp)
    (valOff : Nat) (nodeBlock : BitVec 64 → SepProp)
    (kvRep : BitVec 64 → K → V → SepProp)
    (treePtr : BitVec 64) {t : Pure.RbTree K V}
    (hbst : t.BstInv lt) {key : K} {v : V}
    (hlookup : t.lookup cmp key = some v) :
    CxxRbTreeAt valOff nodeBlock kvRep treePtr t ⊢
      ∃ₛ (nodePtr : BitVec 64) (kStored : K),
        ⌜nodePtr ≠ 0#64 ∧ cmp key kStored = .eq⌝ ∗
        CxxFocus (fun p v' => kvRep p kStored v')
          (CxxRbTreeAt valOff nodeBlock kvRep treePtr)
          (fun v' => rbUpdateAt cmp key v' t)
          (nodePtr + BitVec.ofNat 64 valOff) v := by
  have hfind : (t.toList.find? (fun p => cmp key p.1 == .eq)).map Prod.snd = some v := by
    rw [← Pure.RbTree.lookup_toList hord hbst key]; exact hlookup
  simp only [CxxRbTreeAt]
  refine sepExists_elim (fun beginPtr => sepExists_elim (fun rootPtr => ?_))
  simp only [CxxRbTreeAtPtr]
  refine pure_sepConj_elim_left (fun hhdr => ?_)
  let H : SepProp :=
    ptsToU64 treePtr .full beginPtr ∗ ptsToU64 (treePtr + 8#64) .full rootPtr ∗
    ptsToU64 (treePtr + 16#64) .full (BitVec.ofNat 64 t.size)
  have hsub := cxxRbSubtreeAt_find_acc cmp valOff nodeBlock kvRep (treePtr + 8#64) rootPtr t hfind
  refine Entails.trans (by dsimp only [H]; sep_perm) (Entails.trans (sepConj_mono_left H hsub) ?_)
  rw [sepExists_sepConj_left]; refine sepExists_elim (fun nodePtr => ?_)
  rw [sepExists_sepConj_left]; refine sepExists_elim (fun kStored => ?_)
  rw [sepConj_assoc]; refine pure_sepConj_elim_left (fun ⟨hnp, hcmp⟩ => ?_)
  refine Entails.trans (CxxFocus.reframe _ _ _ _ _ H) ?_
  have hclose :
      CxxFocus (fun p v' => kvRep p kStored v')
        (fun t' => CxxRbSubtreeAt valOff nodeBlock kvRep (treePtr + 8#64) rootPtr t' ∗ H)
        (fun v' => rbUpdateAt cmp key v' t) (nodePtr + BitVec.ofNat 64 valOff) v ⊢
      CxxFocus (fun p v' => kvRep p kStored v')
        (CxxRbTreeAt valOff nodeBlock kvRep treePtr)
        (fun v' => rbUpdateAt cmp key v' t) (nodePtr + BitVec.ofNat 64 valOff) v := by
    simp only [CxxFocus]
    refine sepConj_mono_right _ (sepForall_mono (fun v' => sepImp_mono Entails.rfl ?_))
    simp only [CxxRbTreeAt, CxxRbTreeAtPtr]
    rcases hhdr with ⟨h1, h2, h3, h4, h5, h6⟩
    have hhdr' :
        treePtr ≠ 0#64 ∧ treePtr.toNat % 8 = 0 ∧
        treePtr.toNat + Pure.TREE_HEADER_SIZE ≤ 2 ^ 64 ∧
        (rbUpdateAt cmp key v' t).size < 2 ^ 64 ∧
        (rbUpdateAt cmp key v' t = .nil → beginPtr = treePtr + 8#64) ∧
        (rbUpdateAt cmp key v' t ≠ .nil → beginPtr ≠ 0#64 ∧ beginPtr ≠ treePtr + 8#64) :=
      ⟨h1, h2, h3, by rw [rbUpdateAt_size]; exact h4,
       fun hn => h5 ((rbUpdateAt_eq_nil_iff cmp key v' t).1 hn),
       fun hn => h6 (fun h0 => hn ((rbUpdateAt_eq_nil_iff cmp key v' t).2 h0))⟩
    have hre :
        (CxxRbSubtreeAt valOff nodeBlock kvRep (treePtr + 8#64) rootPtr (rbUpdateAt cmp key v' t) ∗ H) ⊢
        (ptsToU64 treePtr .full beginPtr ∗ ptsToU64 (treePtr + 8#64) .full rootPtr ∗
         ptsToU64 (treePtr + 16#64) .full (BitVec.ofNat 64 (rbUpdateAt cmp key v' t).size) ∗
         CxxRbSubtreeAt valOff nodeBlock kvRep (treePtr + 8#64) rootPtr (rbUpdateAt cmp key v' t)) := by
      rw [rbUpdateAt_size]; dsimp only [H]; sep_perm
    exact Entails.trans (pure_sepConj_intro_left hhdr' hre)
      (Entails.trans
        (sepExists_intro (fun rP => CxxRbTreeAtPtr valOff nodeBlock kvRep treePtr beginPtr rP
          (rbUpdateAt cmp key v' t)) rootPtr)
        (sepExists_intro (fun bP => ∃ₛ rP, CxxRbTreeAtPtr valOff nodeBlock kvRep treePtr bP rP
          (rbUpdateAt cmp key v' t)) beginPtr))
  exact Entails.trans hclose (pack_lookup_exists cmp valOff kvRep _ _ key v nodePtr kStored hnp hcmp)

/-- Lift `cxxRbTreeAt_lookup_acc` to `CxxRbTreeInvAt` given preservation of `RbInv ∧ BstInv lt`
    under `rbUpdateAt`. -/
theorem cxxRbTreeInvAt_lookup_acc {K V : Type} {lt : K → K → Prop} {cmp : K → K → Ordering}
    (hord : Pure.RbTree.StrictWeakOrder lt cmp)
    (valOff : Nat) (nodeBlock : BitVec 64 → SepProp)
    (kvRep : BitVec 64 → K → V → SepProp)
    (treePtr : BitVec 64) {t : Pure.RbTree K V} {key : K} {v : V}
    (hlookup : t.lookup cmp key = some v)
    (hpres : ∀ v', t.RbInv → t.BstInv lt →
      (rbUpdateAt cmp key v' t).RbInv ∧ (rbUpdateAt cmp key v' t).BstInv lt) :
    CxxRbTreeInvAt lt valOff nodeBlock kvRep treePtr t ⊢
      ∃ₛ (nodePtr : BitVec 64) (kStored : K),
        ⌜nodePtr ≠ 0#64 ∧ cmp key kStored = .eq⌝ ∗
        CxxFocus (fun p v' => kvRep p kStored v')
          (CxxRbTreeInvAt lt valOff nodeBlock kvRep treePtr)
          (fun v' => rbUpdateAt cmp key v' t)
          (nodePtr + BitVec.ofNat 64 valOff) v := by
  simp only [CxxRbTreeInvAt]
  refine pure_sepConj_elim_left (fun ⟨hrb, hbst⟩ => ?_)
  refine Entails.trans (cxxRbTreeAt_lookup_acc hord valOff nodeBlock kvRep treePtr hbst hlookup) ?_
  refine sepExists_mono (fun _ => sepExists_mono (fun _ => sepConj_mono_right _ ?_))
  simp only [CxxFocus]
  exact sepConj_mono_right _ (sepForall_mono (fun v' =>
    sepImp_mono Entails.rfl (pure_sepConj_intro_left (hpres v' hrb hbst) Entails.rfl)))

end VerifiedLibraries.Libcxx

end
