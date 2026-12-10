/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure

/-!
# Pure Red-Black Tree & Layout Model for LLVM `libc++` `std::__tree`

Pure functional model, invariants, and AArch64 ABI layout constants for LLVM `22.1.8` `libc++`
`std::__1::__tree` (backing `std::map`, `std::set`, `std::multimap`, and `std::multiset`):
- `RBColor` (`red` / `black`) and `__is_black_` byte encoding (`0#8` / `1#8`).
- AArch64 struct field offsets for `__tree_node_base<void*>` (32-byte header), `__tree_end_node`
  (8 bytes), and `__tree` header (24 bytes).
- Functional red-black tree `RbTree K V` with `size`, `toList`, `keys`, `blackHeight`, `BstInv`,
  `RbInv`, `lookup`, `minKey?`, `maxKey?`, Okasaki `insert`, and core correctness theorems.
- Pointer-linked graph representation (`TreeNodeAddr`, `TreeNodeLinks`, `TreeNodeMap`) with
  `treeMin` and `treeNext` modeling `__tree_min` and `__tree_next_iter`.

Imports **only** `ProofLib.Pure` (`pure-import-boundary`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx.Pure

/-! ## 1. Node Color & ABI Layout Constants (AArch64 `libc++`) -/

/-- Red-black tree node color (`__tree_node_base::__is_black_`). -/
inductive RBColor where
  | red
  | black
  deriving DecidableEq, Repr, BEq

/-- Encode `RBColor` as the C++ `bool __is_black_` byte (`0#8` = red, `1#8` = black). -/
def isBlackByte : RBColor → BitVec 8
  | .red => 0#8
  | .black => 1#8

/-- Decode a C++ `bool __is_black_` byte into `RBColor` (`0#8` = red, nonzero = black). -/
@[expose] def rbColorOfByte (b : BitVec 8) : RBColor :=
  if b == 0#8 then .red else .black

@[simp] theorem isBlackByte_red : isBlackByte .red = 0#8 := by rfl
@[simp] theorem isBlackByte_black : isBlackByte .black = 1#8 := by rfl

@[simp] theorem rbColorOfByte_isBlackByte (c : RBColor) :
    rbColorOfByte (isBlackByte c) = c := by
  cases c <;> rfl

theorem isBlackByte_rbColorOfByte {b : BitVec 8} (h : b = 0#8 ∨ b = 1#8) :
    isBlackByte (rbColorOfByte b) = b := by
  rcases h with rfl | rfl <;> rfl

theorem isBlackByte_injective {c₁ c₂ : RBColor} (h : isBlackByte c₁ = isBlackByte c₂) :
    c₁ = c₂ := by
  cases c₁ <;> cases c₂ <;> first | rfl | exact absurd h (by decide)

/-- `__tree_node_base<void*>::__left_` byte offset (inherited from `__tree_end_node`). -/
@[expose] def OFF_LEFT : Nat := 0

/-- `__tree_node_base<void*>::__right_` byte offset. -/
@[expose] def OFF_RIGHT : Nat := 8

/-- `__tree_node_base<void*>::__parent_` byte offset. -/
@[expose] def OFF_PARENT : Nat := 16

/-- `__tree_node_base<void*>::__is_black_` byte offset. -/
@[expose] def OFF_IS_BLACK : Nat := 24

/-- Total header size in bytes of `__tree_node_base<void*>` (including 7 bytes tail padding). -/
@[expose] def NODE_HEADER_SIZE : Nat := 32

/-- `__tree_end_node::__left_` byte offset (points to the tree root, or null when empty). -/
@[expose] def END_NODE_OFF_LEFT : Nat := 0

/-- Total size in bytes of `__tree_end_node<__node_base_pointer>`. -/
@[expose] def END_NODE_SIZE : Nat := 8

/-- `__tree::__begin_node_` byte offset (points to leftmost node, or `&__pair1_.__end_node_` when empty). -/
@[expose] def OFF_BEGIN_NODE : Nat := 0

/-- `__tree::__pair1_` (`__end_node`) byte offset. -/
@[expose] def OFF_PAIR1_END : Nat := 8

/-- `__tree::__pair3_` (`__size_`) byte offset. -/
@[expose] def OFF_SIZE : Nat := 16

/-- Total size in bytes of the `std::__tree` header object. -/
@[expose] def TREE_HEADER_SIZE : Nat := 24

/-! ## 2. Functional Red-Black Tree & Basic Projections -/

/-- Pure functional red-black tree mapping keys `K` to values `V`. -/
inductive RbTree (K V : Type) where
  | nil
  | node (c : RBColor) (l : RbTree K V) (k : K) (v : V) (r : RbTree K V)
  deriving DecidableEq, Repr

namespace RbTree

/-- Number of nodes in `t`. -/
def size {K V : Type} : RbTree K V → Nat
  | .nil => 0
  | .node _ l _ _ r => l.size + 1 + r.size

@[simp] theorem size_nil {K V : Type} : (RbTree.nil : RbTree K V).size = 0 := by rfl

@[simp] theorem size_node {K V : Type} (c : RBColor) (l : RbTree K V) (k : K) (v : V)
    (r : RbTree K V) :
    (RbTree.node c l k v r).size = l.size + 1 + r.size := by rfl

/-- In-order traversal of `t`. -/
def toList {K V : Type} : RbTree K V → List (K × V)
  | .nil => []
  | .node _ l k v r => l.toList ++ [(k, v)] ++ r.toList

@[simp] theorem toList_nil {K V : Type} : (RbTree.nil : RbTree K V).toList = [] := by rfl

@[simp] theorem toList_node {K V : Type} (c : RBColor) (l : RbTree K V) (k : K) (v : V)
    (r : RbTree K V) :
    (RbTree.node c l k v r).toList = l.toList ++ [(k, v)] ++ r.toList := by rfl

/-- In-order key list of `t`. -/
@[expose] def keys {K V : Type} (t : RbTree K V) : List K :=
  t.toList.map Prod.fst

@[simp] theorem keys_nil {K V : Type} : (RbTree.nil : RbTree K V).keys = [] := by
  simp [keys]

theorem keys_node {K V : Type} (c : RBColor) (l : RbTree K V) (k : K) (v : V)
    (r : RbTree K V) :
    (RbTree.node c l k v r).keys = l.keys ++ [k] ++ r.keys := by
  simp [keys]

theorem size_eq_toList_length {K V : Type} (t : RbTree K V) :
    t.size = t.toList.length := by
  induction t with
  | nil => rfl
  | node _ l _ _ r ihl ihr =>
    simp [ihl, ihr]
    omega

theorem keys_length {K V : Type} (t : RbTree K V) :
    t.keys.length = t.size := by
  simp [keys, size_eq_toList_length]

/-- Leftmost (minimum) key-value pair in `t`, if non-empty. -/
def minKey? {K V : Type} : RbTree K V → Option (K × V)
  | .nil => none
  | .node _ .nil k v _ => some (k, v)
  | .node _ l _ _ _ => l.minKey?

/-- Rightmost (maximum) key-value pair in `t`, if non-empty. -/
def maxKey? {K V : Type} : RbTree K V → Option (K × V)
  | .nil => none
  | .node _ _ k v .nil => some (k, v)
  | .node _ _ _ _ r => r.maxKey?

private theorem getLast?_append_ne_nil {α : Type} (xs ys : List α) (hne : ys ≠ []) :
    (xs ++ ys).getLast? = ys.getLast? := by
  cases ys with
  | nil => exact absurd rfl hne
  | cons y ys' =>
    induction xs with
    | nil => rfl
    | cons x xs' ih =>
      simp only [List.cons_append, List.getLast?_cons, ih]
      cases ys' <;> rfl

theorem minKey?_eq_head? {K V : Type} (t : RbTree K V) :
    t.minKey? = t.toList.head? := by
  induction t with
  | nil => rfl
  | node c l k v r ihl _ =>
    cases l with
    | nil => rfl
    | node cl ll kl vl rl =>
      change (RbTree.node cl ll kl vl rl).minKey? =
        ((RbTree.node cl ll kl vl rl).toList ++ [(k, v)] ++ r.toList).head?
      have hne : (RbTree.node cl ll kl vl rl).toList ≠ [] := by
        intro h
        have hlen := congrArg List.length h
        rw [← size_eq_toList_length] at hlen
        simp at hlen
      rw [ihl]
      cases hxs : (RbTree.node cl ll kl vl rl).toList with
      | nil => exact absurd hxs hne
      | cons hd tl => rfl

theorem maxKey?_eq_getLast? {K V : Type} (t : RbTree K V) :
    t.maxKey? = t.toList.getLast? := by
  induction t with
  | nil => rfl
  | node _ l k v r _ ihr =>
    cases r with
    | nil =>
      simp [maxKey?]
    | node cr lr kr vr rr =>
      change (RbTree.node cr lr kr vr rr).maxKey? =
        (l.toList ++ [(k, v)] ++ (RbTree.node cr lr kr vr rr).toList).getLast?
      have hne : (RbTree.node cr lr kr vr rr).toList ≠ [] := by
        intro h
        have hlen := congrArg List.length h
        rw [← size_eq_toList_length] at hlen
        simp at hlen
      rw [ihr, getLast?_append_ne_nil _ _ hne]

/-! ## 3. Height, Black-Height, BST Invariant, and Red-Black Invariant -/

/-- Tree height (maximum number of nodes along any root-to-leaf path). -/
def height {K V : Type} : RbTree K V → Nat
  | .nil => 0
  | .node _ l _ _ r => 1 + max l.height r.height

/-- Leftmost black-node count along paths from root to leaves. -/
def blackHeight {K V : Type} : RbTree K V → Nat
  | .nil => 0
  | .node .black l _ _ _ => l.blackHeight + 1
  | .node .red l _ _ _ => l.blackHeight

@[simp] theorem blackHeight_nil {K V : Type} : (RbTree.nil : RbTree K V).blackHeight = 0 := by rfl

@[simp] theorem blackHeight_node_black {K V : Type} (l : RbTree K V) (k : K) (v : V)
    (r : RbTree K V) :
    (RbTree.node .black l k v r).blackHeight = l.blackHeight + 1 := by rfl

@[simp] theorem blackHeight_node_red {K V : Type} (l : RbTree K V) (k : K) (v : V)
    (r : RbTree K V) :
    (RbTree.node .red l k v r).blackHeight = l.blackHeight := by rfl

/-- Whether the root of `t` is black (leaves `nil` are black). -/
def isBlackRoot {K V : Type} : RbTree K V → Bool
  | .nil => true
  | .node .black _ _ _ _ => true
  | .node .red _ _ _ _ => false

@[simp] theorem isBlackRoot_nil {K V : Type} : (RbTree.nil : RbTree K V).isBlackRoot = true := by rfl

@[simp] theorem isBlackRoot_node_black {K V : Type} (l : RbTree K V) (k : K) (v : V)
    (r : RbTree K V) :
    (RbTree.node .black l k v r).isBlackRoot = true := by rfl

@[simp] theorem isBlackRoot_node_red {K V : Type} (l : RbTree K V) (k : K) (v : V)
    (r : RbTree K V) :
    (RbTree.node .red l k v r).isBlackRoot = false := by rfl

/-- Every key stored in `t` satisfies `P`. -/
def AllKeys {K V : Type} (P : K → Prop) : RbTree K V → Prop
  | .nil => True
  | .node _ l k _ r => AllKeys P l ∧ P k ∧ AllKeys P r

theorem allKeys_iff_mem_toList {K V : Type} {P : K → Prop} (t : RbTree K V) :
    AllKeys P t ↔ ∀ p ∈ t.toList, P p.1 := by
  induction t with
  | nil => simp [AllKeys]
  | node _ l k v r ihl ihr =>
    simp only [AllKeys, toList_node, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rw [ihl, ihr]
    constructor
    · rintro ⟨hl, hk, hr⟩ p ((hp | rfl) | hp)
      · exact hl p hp
      · exact hk
      · exact hr p hp
    · intro h
      refine ⟨fun p hp => h p (Or.inl (Or.inl hp)),
              h (k, v) (Or.inl (Or.inr rfl)),
              fun p hp => h p (Or.inr hp)⟩

theorem allKeys_mono {K V : Type} {P Q : K → Prop} (h : ∀ k, P k → Q k) {t : RbTree K V}
    (ht : AllKeys P t) :
    AllKeys Q t := by
  induction t with
  | nil => trivial
  | node _ l k _ r ihl ihr =>
    exact ⟨ihl ht.1, h k ht.2.1, ihr ht.2.2⟩

/-- Binary search tree ordering invariant with respect to strict order `lt`. -/
def BstInv {K V : Type} (lt : K → K → Prop) : RbTree K V → Prop
  | .nil => True
  | .node _ l k _ r =>
    BstInv lt l ∧ BstInv lt r ∧ AllKeys (fun x => lt x k) l ∧ AllKeys (fun x => lt k x) r

theorem bstInv_left {K V : Type} {lt : K → K → Prop} {c : RBColor} {l r : RbTree K V}
    {k : K} {v : V} (h : BstInv lt (.node c l k v r)) :
    BstInv lt l := h.1

theorem bstInv_right {K V : Type} {lt : K → K → Prop} {c : RBColor} {l r : RbTree K V}
    {k : K} {v : V} (h : BstInv lt (.node c l k v r)) :
    BstInv lt r := h.2.1

/-- Local red-child invariant: no red node has a red child. -/
def RedInv {K V : Type} : RbTree K V → Prop
  | .nil => True
  | .node .black l _ _ r => RedInv l ∧ RedInv r
  | .node .red l _ _ r => l.isBlackRoot = true ∧ r.isBlackRoot = true ∧ RedInv l ∧ RedInv r

/-- Uniform black-height invariant: left and right subtrees have equal `blackHeight`. -/
def BhInv {K V : Type} : RbTree K V → Prop
  | .nil => True
  | .node _ l _ _ r => l.blackHeight = r.blackHeight ∧ BhInv l ∧ BhInv r

/-- Full red-black tree invariant: black root, no red-red edges, uniform black height. -/
@[expose] def RbInv {K V : Type} (t : RbTree K V) : Prop :=
  t.isBlackRoot = true ∧ RedInv t ∧ BhInv t

theorem rbInv_nil {K V : Type} : RbInv (RbTree.nil : RbTree K V) :=
  ⟨by rfl, trivial, trivial⟩

theorem blackHeight_le_height {K V : Type} (t : RbTree K V) :
    t.blackHeight ≤ t.height := by
  induction t with
  | nil => exact Nat.le_refl 0
  | node c l _ _ r ihl _ =>
    cases c <;> simp only [blackHeight, height] <;> omega

theorem two_pow_blackHeight_le_size_succ {K V : Type} {t : RbTree K V} (hbh : BhInv t) :
    2 ^ t.blackHeight ≤ t.size + 1 := by
  induction t with
  | nil => simp
  | node c l _ _ r ihl ihr =>
    rcases hbh with ⟨heq, hbl, hbr⟩
    have hl := ihl hbl
    have hr := ihr hbr
    rw [← heq] at hr
    cases c with
    | red =>
      simp only [blackHeight_node_red, size_node]
      omega
    | black =>
      simp only [blackHeight_node_black, size_node, Nat.pow_succ]
      omega

/-- Under `RbInv`, a non-empty tree has `blackHeight ≥ 1` and `2 ^ blackHeight ≤ size + 1`. -/
theorem rbInv_blackHeight_ge {K V : Type} {t : RbTree K V} (hrb : RbInv t) (hne : t ≠ .nil) :
    1 ≤ t.blackHeight ∧ 2 ^ t.blackHeight ≤ t.size + 1 := by
  refine ⟨?_, two_pow_blackHeight_le_size_succ hrb.2.2⟩
  cases t with
  | nil => exact absurd rfl hne
  | node c l k v r =>
    cases c with
    | red => exact absurd hrb.1 (by simp)
    | black => simp

/-! ## 4. Strict Weak Order, Lookup, and Okasaki Balance / Insert -/

/-- Strict weak order law relating a three-way comparator `cmp` to a strict relation `lt`. -/
structure StrictWeakOrder {K : Type} (lt : K → K → Prop) (cmp : K → K → Ordering) : Prop where
  cmp_lt_iff : ∀ a b, cmp a b = .lt ↔ lt a b
  cmp_gt_iff : ∀ a b, cmp a b = .gt ↔ lt b a
  irrefl : ∀ a, ¬lt a a
  trans : ∀ {a b c}, lt a b → lt b c → lt a c
  equiv_subst_left : ∀ {a b c}, cmp a b = .eq → lt a c → lt b c
  equiv_subst_right : ∀ {a b c}, cmp a b = .eq → lt c a → lt c b

theorem StrictWeakOrder.cmp_eq_iff {K : Type} {lt : K → K → Prop} {cmp : K → K → Ordering}
    (h : StrictWeakOrder lt cmp) (a b : K) :
    cmp a b = .eq ↔ ¬lt a b ∧ ¬lt b a := by
  cases hcmp : cmp a b with
  | lt =>
    have hlt : lt a b := (h.cmp_lt_iff a b).mp hcmp
    simp [hlt]
  | gt =>
    have hgt : lt b a := (h.cmp_gt_iff a b).mp hcmp
    simp [hgt]
  | eq =>
    have hn1 : ¬lt a b := fun hab => by
      have := (h.cmp_lt_iff a b).mpr hab
      rw [hcmp] at this
      exact Ordering.noConfusion this
    have hn2 : ¬lt b a := fun hba => by
      have := (h.cmp_gt_iff a b).mpr hba
      rw [hcmp] at this
      exact Ordering.noConfusion this
    simp [hn1, hn2]

theorem StrictWeakOrder.cmp_self {K : Type} {lt : K → K → Prop} {cmp : K → K → Ordering}
    (h : StrictWeakOrder lt cmp) (a : K) :
    cmp a a = .eq :=
  (h.cmp_eq_iff a a).mpr ⟨h.irrefl a, h.irrefl a⟩

/-- Binary search lookup in `t` using three-way comparator `cmp`. -/
def lookup {K V : Type} (cmp : K → K → Ordering) : RbTree K V → K → Option V
  | .nil, _ => none
  | .node _ l k v r, key =>
    match cmp key k with
    | .lt => l.lookup cmp key
    | .eq => some v
    | .gt => r.lookup cmp key

private theorem find?_eq_none_of_all {α : Type} {p : α → Bool} {xs : List α}
    (h : ∀ x ∈ xs, p x = false) :
    xs.find? p = none := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.find?]
    rw [h hd (by simp)]
    exact ih (fun x hx => h x (by simp [hx]))

/-- Lookup on a valid BST agrees with scanning the in-order list `t.toList` for an equivalent key. -/
theorem lookup_toList {K V : Type} {lt : K → K → Prop} {cmp : K → K → Ordering}
    (hord : StrictWeakOrder lt cmp) {t : RbTree K V} (hbst : BstInv lt t) (key : K) :
    t.lookup cmp key = (t.toList.find? (fun p => cmp key p.1 == .eq)).map Prod.snd := by
  induction t with
  | nil => rfl
  | node _ l k v r ihl ihr =>
    rcases hbst with ⟨hl, hr, hallL, hallR⟩
    rw [allKeys_iff_mem_toList] at hallL hallR
    simp only [lookup, toList_node]
    cases hcmp : cmp key k with
    | lt =>
      have hlt : lt key k := (hord.cmp_lt_iff key k).mp hcmp
      have hneqK : (cmp key k == .eq) = false := by simp [hcmp]
      have hnoneR : r.toList.find? (fun p => cmp key p.1 == .eq) = none := by
        apply find?_eq_none_of_all
        intro p hp
        have hkp : lt k p.1 := hallR p hp
        have hltp : lt key p.1 := hord.trans hlt hkp
        have hcmpp : cmp key p.1 = .lt := (hord.cmp_lt_iff key p.1).mpr hltp
        simp [hcmpp]
      rw [ihl hl, List.find?_append, List.find?_append, hnoneR]
      cases hfl : l.toList.find? (fun p => cmp key p.1 == .eq) <;> simp [hneqK]
    | eq =>
      have hnoneL : l.toList.find? (fun p => cmp key p.1 == .eq) = none := by
        apply find?_eq_none_of_all
        intro p hp
        have hpk : lt p.1 k := hallL p hp
        have hpkey : lt p.1 key := hord.equiv_subst_right
          ((hord.cmp_eq_iff k key).mpr (by
            have heq := (hord.cmp_eq_iff key k).mp hcmp
            exact ⟨heq.2, heq.1⟩)) hpk
        have hcmpp : cmp key p.1 = .gt := (hord.cmp_gt_iff key p.1).mpr hpkey
        simp [hcmpp]
      rw [List.find?_append, List.find?_append, hnoneL]
      simp [hcmp]
    | gt =>
      have hgt : lt k key := (hord.cmp_gt_iff key k).mp hcmp
      have hneqK : (cmp key k == .eq) = false := by simp [hcmp]
      have hnoneL : l.toList.find? (fun p => cmp key p.1 == .eq) = none := by
        apply find?_eq_none_of_all
        intro p hp
        have hpk : lt p.1 k := hallL p hp
        have hpkey : lt p.1 key := hord.trans hpk hgt
        have hcmpp : cmp key p.1 = .gt := (hord.cmp_gt_iff key p.1).mpr hpkey
        simp [hcmpp]
      rw [ihr hr, List.find?_append, List.find?_append, hnoneL]
      simp [hneqK]

/-- Okasaki's 4-case red-black rebalancing rotation. -/
def balance {K V : Type} : RBColor → RbTree K V → K → V → RbTree K V → RbTree K V
  | .black, .node .red (.node .red a x xv b) y yv c, z, zv, d =>
    .node .red (.node .black a x xv b) y yv (.node .black c z zv d)
  | .black, .node .red a x xv (.node .red b y yv c), z, zv, d =>
    .node .red (.node .black a x xv b) y yv (.node .black c z zv d)
  | .black, a, x, xv, .node .red (.node .red b y yv c) z zv d =>
    .node .red (.node .black a x xv b) y yv (.node .black c z zv d)
  | .black, a, x, xv, .node .red b y yv (.node .red c z zv d) =>
    .node .red (.node .black a x xv b) y yv (.node .black c z zv d)
  | c, l, k, v, r =>
    .node c l k v r

/-- Paint the root of a non-empty tree black. -/
def makeBlack {K V : Type} : RbTree K V → RbTree K V
  | .nil => .nil
  | .node _ l k v r => .node .black l k v r

/-- Recursive insertion before blackening the root. -/
def insertAux {K V : Type} (cmp : K → K → Ordering) (key : K) (val : V) :
    RbTree K V → RbTree K V
  | .nil => .node .red .nil key val .nil
  | .node c l k v r =>
    match cmp key k with
    | .lt => balance c (insertAux cmp key val l) k v r
    | .eq => .node c l key val r
    | .gt => balance c l k v (insertAux cmp key val r)

/-- Insert or overwrite `(key, val)` in `t`, restoring red-black invariants. -/
@[expose] def insert {K V : Type} (cmp : K → K → Ordering) (key : K) (val : V)
    (t : RbTree K V) : RbTree K V :=
  makeBlack (insertAux cmp key val t)

theorem toList_balance {K V : Type} (c : RBColor) (l : RbTree K V) (k : K) (v : V)
    (r : RbTree K V) :
    (balance c l k v r).toList = l.toList ++ [(k, v)] ++ r.toList := by
  fun_cases balance c l k v r <;> simp [List.append_assoc]

theorem size_balance {K V : Type} (c : RBColor) (l : RbTree K V) (k : K) (v : V)
    (r : RbTree K V) :
    (balance c l k v r).size = l.size + 1 + r.size := by
  rw [size_eq_toList_length, toList_balance]
  simp [← size_eq_toList_length]
  omega

theorem toList_makeBlack {K V : Type} (t : RbTree K V) :
    (makeBlack t).toList = t.toList := by
  cases t <;> rfl

theorem allKeys_balance {K V : Type} {P : K → Prop} (c : RBColor) (l : RbTree K V) (k : K) (v : V)
    (r : RbTree K V) :
    AllKeys P (balance c l k v r) ↔ AllKeys P l ∧ P k ∧ AllKeys P r := by
  rw [allKeys_iff_mem_toList, toList_balance]
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  rw [allKeys_iff_mem_toList, allKeys_iff_mem_toList]
  constructor
  · intro h
    exact ⟨fun p hp => h p (Or.inl (Or.inl hp)),
           h (k, v) (Or.inl (Or.inr rfl)),
           fun p hp => h p (Or.inr hp)⟩
  · rintro ⟨hl, hk, hr⟩ p ((hp | rfl) | hp)
    · exact hl p hp
    · exact hk
    · exact hr p hp

theorem bstInv_balance {K V : Type} {lt : K → K → Prop}
    (htrans : ∀ a b c, lt a b → lt b c → lt a c)
    {c : RBColor} {l r : RbTree K V} {k : K} {v : V}
    (h : BstInv lt (.node c l k v r)) :
    BstInv lt (balance c l k v r) := by
  fun_cases balance c l k v r
  · rcases h with ⟨⟨⟨ha, hb, hax, hbx⟩, hc, ⟨hay, hxy, hby⟩, hcy⟩, hd, ⟨⟨_, _, _⟩, hyz, hcz⟩, hdz⟩
    exact ⟨⟨ha, hb, hax, hbx⟩, ⟨hc, hd, hcz, hdz⟩,
      ⟨hay, hxy, hby⟩,
      ⟨hcy, hyz, allKeys_mono (fun _ hu => htrans _ _ _ hyz hu) hdz⟩⟩
  · rcases h with ⟨⟨ha, ⟨hb, hc, hby, hcy⟩, hax, ⟨hbx, hxy, _⟩⟩, hd, ⟨_, _, ⟨_, hyz, hcz⟩⟩, hdz⟩
    exact ⟨⟨ha, hb, hax, hbx⟩, ⟨hc, hd, hcz, hdz⟩,
      ⟨allKeys_mono (fun _ hu => htrans _ _ _ hu hxy) hax, hxy, hby⟩,
      ⟨hcy, hyz, allKeys_mono (fun _ hu => htrans _ _ _ hyz hu) hdz⟩⟩
  · rcases h with ⟨ha, ⟨⟨hb, hc, hby, hcy⟩, hd, ⟨_, hyz, hcz⟩, hdz⟩, hax, ⟨⟨hbx, hxy, _⟩, _, _⟩⟩
    exact ⟨⟨ha, hb, hax, hbx⟩, ⟨hc, hd, hcz, hdz⟩,
      ⟨allKeys_mono (fun _ hu => htrans _ _ _ hu hxy) hax, hxy, hby⟩,
      ⟨hcy, hyz, allKeys_mono (fun _ hu => htrans _ _ _ hyz hu) hdz⟩⟩
  · rcases h with ⟨ha, ⟨hb, ⟨hc, hd, hcz, hdz⟩, hby, ⟨hcy, hyz, hdy⟩⟩, hax, ⟨hbx, hxy, _⟩⟩
    exact ⟨⟨ha, hb, hax, hbx⟩, ⟨hc, hd, hcz, hdz⟩,
      ⟨allKeys_mono (fun _ hu => htrans _ _ _ hu hxy) hax, hxy, hby⟩,
      ⟨hcy, hyz, hdy⟩⟩
  · exact h

private theorem allKeys_insertAux {K V : Type} {P : K → Prop} (cmp : K → K → Ordering)
    {key : K} {val : V} {t : RbTree K V} (hkey : P key) (ht : AllKeys P t) :
    AllKeys P (insertAux cmp key val t) := by
  induction t with
  | nil => exact ⟨trivial, hkey, trivial⟩
  | node c l k v r ihl ihr =>
    simp only [insertAux]
    cases cmp key k with
    | lt => exact (allKeys_balance ..).mpr ⟨ihl ht.1, ht.2.1, ht.2.2⟩
    | eq => exact ⟨ht.1, hkey, ht.2.2⟩
    | gt => exact (allKeys_balance ..).mpr ⟨ht.1, ht.2.1, ihr ht.2.2⟩

private theorem bstInv_insertAux {K V : Type} {lt : K → K → Prop} {cmp : K → K → Ordering}
    (hord : StrictWeakOrder lt cmp) {key : K} {val : V} {t : RbTree K V} (hbst : BstInv lt t) :
    BstInv lt (insertAux cmp key val t) := by
  have htr : ∀ a b c, lt a b → lt b c → lt a c := fun _ _ _ => hord.trans
  induction t with
  | nil => exact ⟨trivial, trivial, trivial, trivial⟩
  | node c l k v r ihl ihr =>
    rcases hbst with ⟨hl, hr, hallL, hallR⟩
    simp only [insertAux]
    cases hcmp : cmp key k with
    | lt =>
      have hlt : lt key k := (hord.cmp_lt_iff key k).mp hcmp
      exact bstInv_balance htr ⟨ihl hl, hr, allKeys_insertAux cmp hlt hallL, hallR⟩
    | eq =>
      have heq_sym : cmp k key = .eq := (hord.cmp_eq_iff k key).mpr (by
        have h := (hord.cmp_eq_iff key k).mp hcmp
        exact ⟨h.2, h.1⟩)
      exact ⟨hl, hr,
        allKeys_mono (fun _ hx => hord.equiv_subst_right heq_sym hx) hallL,
        allKeys_mono (fun _ hx => hord.equiv_subst_left heq_sym hx) hallR⟩
    | gt =>
      have hgt : lt k key := (hord.cmp_gt_iff key k).mp hcmp
      exact bstInv_balance htr ⟨hl, ihr hr, hallL, allKeys_insertAux cmp hgt hallR⟩

/-- `insert` preserves the binary search tree invariant. -/
theorem bstInv_insert {K V : Type} {lt : K → K → Prop} {cmp : K → K → Ordering}
    (hord : StrictWeakOrder lt cmp) {key : K} {val : V} {t : RbTree K V} (hbst : BstInv lt t) :
    BstInv lt (insert cmp key val t) := by
  have h := bstInv_insertAux hord (key := key) (val := val) hbst
  unfold insert
  cases haux : insertAux cmp key val t with
  | nil => trivial
  | node c l k v r =>
    rw [haux] at h
    exact h

/-- `RedInv` relaxed at the root only (a red root may temporarily have one red child before `balance`). -/
private def AlmostRedInv {K V : Type} : RbTree K V → Prop
  | .nil => True
  | .node _ l _ _ r => RedInv l ∧ RedInv r

private theorem redInv_implies_almost {K V : Type} {t : RbTree K V} (h : RedInv t) :
    AlmostRedInv t := by
  cases t with
  | nil => trivial
  | node c l k v r =>
    cases c with
    | black => exact h
    | red => exact ⟨h.2.2.1, h.2.2.2⟩

private theorem redInv_balance_left {K V : Type} {l r : RbTree K V} {k : K} {v : V}
    (hl : AlmostRedInv l) (hr : RedInv r) :
    RedInv (balance .black l k v r) := by
  generalize hc : RBColor.black = c
  fun_cases balance c l k v r
  · exact ⟨rfl, rfl, ⟨hl.1.2.2.1, hl.1.2.2.2⟩, ⟨hl.2, hr⟩⟩
  · exact ⟨rfl, rfl, ⟨hl.1, hl.2.2.2.1⟩, ⟨hl.2.2.2.2, hr⟩⟩
  · exact absurd hr.1 (by simp)
  · exact absurd hr.2.1 (by simp)
  · case _ h1 h2 _ _ =>
    subst hc
    refine ⟨?_, hr⟩
    cases l with
    | nil => trivial
    | node cl ll kl vl rl =>
      cases cl with
      | black => exact hl
      | red =>
        rcases hl with ⟨hll, hrl⟩
        have hbl : ll.isBlackRoot = true := by
          cases ll with
          | nil => rfl
          | node cll _ _ _ _ =>
            cases cll with
            | black => rfl
            | red => exact False.elim (h1 _ _ _ _ _ _ _ rfl rfl)
        have hbr : rl.isBlackRoot = true := by
          cases rl with
          | nil => rfl
          | node crl _ _ _ _ =>
            cases crl with
            | black => rfl
            | red => exact False.elim (h2 _ _ _ _ _ _ _ rfl rfl)
        exact ⟨hbl, hbr, hll, hrl⟩

private theorem redInv_balance_right {K V : Type} {l r : RbTree K V} {k : K} {v : V}
    (hl : RedInv l) (hr : AlmostRedInv r) :
    RedInv (balance .black l k v r) := by
  generalize hc : RBColor.black = c
  fun_cases balance c l k v r
  · exact absurd hl.1 (by simp)
  · exact absurd hl.2.1 (by simp)
  · exact ⟨rfl, rfl, ⟨hl, hr.1.2.2.1⟩, ⟨hr.1.2.2.2, hr.2⟩⟩
  · exact ⟨rfl, rfl, ⟨hl, hr.1⟩, ⟨hr.2.2.2.1, hr.2.2.2.2⟩⟩
  · case _ _ _ h3 h4 =>
    subst hc
    refine ⟨hl, ?_⟩
    cases r with
    | nil => trivial
    | node cr lr kr vr rr =>
      cases cr with
      | black => exact hr
      | red =>
        rcases hr with ⟨hlr, hrr⟩
        have hbl : lr.isBlackRoot = true := by
          cases lr with
          | nil => rfl
          | node clr _ _ _ _ =>
            cases clr with
            | black => rfl
            | red => exact False.elim (h3 _ _ _ _ _ _ _ rfl rfl)
        have hbr : rr.isBlackRoot = true := by
          cases rr with
          | nil => rfl
          | node crr _ _ _ _ =>
            cases crr with
            | black => rfl
            | red => exact False.elim (h4 _ _ _ _ _ _ _ rfl rfl)
        exact ⟨hbl, hbr, hlr, hrr⟩

private theorem bhInv_balance {K V : Type} (c : RBColor) {l r : RbTree K V} (k : K) (v : V)
    (heq : l.blackHeight = r.blackHeight) (hbl : BhInv l) (hbr : BhInv r) :
    BhInv (balance c l k v r) ∧
      (balance c l k v r).blackHeight = (RbTree.node c l k v r).blackHeight := by
  fun_cases balance c l k v r
  · rcases hbl with ⟨h1, ⟨h2, ha, hb⟩, hc⟩
    simp only [BhInv, blackHeight_node_red, blackHeight_node_black] at h1 h2 heq ⊢
    exact ⟨⟨by omega, ⟨h2, ha, hb⟩, ⟨by omega, hc, hbr⟩⟩, trivial⟩
  · rcases hbl with ⟨h1, ha, ⟨h2, hb, hc⟩⟩
    simp only [BhInv, blackHeight_node_red, blackHeight_node_black] at h1 h2 heq ⊢
    exact ⟨⟨by omega, ⟨by omega, ha, hb⟩, ⟨by omega, hc, hbr⟩⟩, trivial⟩
  · rcases hbr with ⟨h1, ⟨h2, hb, hc⟩, hd⟩
    simp only [BhInv, blackHeight_node_red, blackHeight_node_black] at h1 h2 heq ⊢
    exact ⟨⟨by omega, ⟨by omega, hbl, hb⟩, ⟨by omega, hc, hd⟩⟩, trivial⟩
  · rcases hbr with ⟨h1, hb, ⟨h2, hc, hd⟩⟩
    simp only [BhInv, blackHeight_node_red, blackHeight_node_black] at h1 h2 heq ⊢
    exact ⟨⟨by omega, ⟨by omega, hbl, hb⟩, ⟨h2, hc, hd⟩⟩, trivial⟩
  · exact ⟨⟨heq, hbl, hbr⟩, rfl⟩

private theorem insertAux_rb_props {K V : Type} (cmp : K → K → Ordering) (key : K) (val : V)
    (t : RbTree K V) (hred : RedInv t) (hbh : BhInv t) :
    BhInv (insertAux cmp key val t) ∧
    (insertAux cmp key val t).blackHeight = t.blackHeight ∧
    AlmostRedInv (insertAux cmp key val t) ∧
    (t.isBlackRoot = true → RedInv (insertAux cmp key val t)) := by
  induction t with
  | nil =>
    exact ⟨⟨rfl, trivial, trivial⟩, rfl, ⟨trivial, trivial⟩, fun _ => ⟨rfl, rfl, trivial, trivial⟩⟩
  | node c l k v r ihl ihr =>
    rcases hbh with ⟨heq, hbl, hbr⟩
    cases c with
    | black =>
      rcases hred with ⟨hrl, hrr⟩
      rcases ihl hrl hbl with ⟨hbl', hbhl', hal', _⟩
      rcases ihr hrr hbr with ⟨hbr', hbhr', har', _⟩
      simp only [insertAux]
      cases cmp key k with
      | lt =>
        have hbal := bhInv_balance .black k v (by omega) hbl' hbr
        have hred' := redInv_balance_left (k := k) (v := v) hal' hrr
        exact ⟨hbal.1, by rw [hbal.2]; simp [hbhl'], redInv_implies_almost hred', fun _ => hred'⟩
      | eq =>
        exact ⟨⟨heq, hbl, hbr⟩, rfl, ⟨hrl, hrr⟩, fun _ => ⟨hrl, hrr⟩⟩
      | gt =>
        have hbal := bhInv_balance .black k v (by omega) hbl hbr'
        have hred' := redInv_balance_right (k := k) (v := v) hrl har'
        exact ⟨hbal.1, by rw [hbal.2]; simp, redInv_implies_almost hred', fun _ => hred'⟩
    | red =>
      rcases hred with ⟨hblroot, hbrroot, hrl, hrr⟩
      rcases ihl hrl hbl with ⟨hbl', hbhl', _, hrl'⟩
      rcases ihr hrr hbr with ⟨hbr', hbhr', _, hrr'⟩
      have hrl_ok := hrl' hblroot
      have hrr_ok := hrr' hbrroot
      simp only [insertAux]
      cases cmp key k with
      | lt =>
        have hbal := bhInv_balance .red k v (by omega) hbl' hbr
        exact ⟨hbal.1, by rw [hbal.2]; simp [hbhl'], ⟨hrl_ok, hrr⟩, fun h => absurd h (by simp)⟩
      | eq =>
        exact ⟨⟨heq, hbl, hbr⟩, rfl, ⟨hrl, hrr⟩, fun h => absurd h (by simp)⟩
      | gt =>
        have hbal := bhInv_balance .red k v (by omega) hbl hbr'
        exact ⟨hbal.1, by rw [hbal.2]; simp, ⟨hrl, hrr_ok⟩, fun h => absurd h (by simp)⟩

/-- `insert` preserves the full red-black invariant `RbInv`. -/
theorem rbInv_insert {K V : Type} (cmp : K → K → Ordering) (key : K) (val : V)
    {t : RbTree K V} (hrb : RbInv t) :
    RbInv (insert cmp key val t) := by
  rcases insertAux_rb_props cmp key val t hrb.2.1 hrb.2.2 with ⟨hbh', _, hal', _⟩
  unfold insert
  cases haux : insertAux cmp key val t with
  | nil => exact rbInv_nil
  | node c l k v r =>
    rw [haux] at hbh' hal'
    exact ⟨by rfl, hal', hbh'⟩

private theorem lookup_balance {K V : Type} {lt : K → K → Prop} {cmp : K → K → Ordering}
    (hord : StrictWeakOrder lt cmp) {c : RBColor} {l r : RbTree K V} {k : K} {v : V}
    (hbst : BstInv lt (.node c l k v r)) (key : K) :
    (balance c l k v r).lookup cmp key = (RbTree.node c l k v r).lookup cmp key := by
  have htr : ∀ a b c, lt a b → lt b c → lt a c := fun _ _ _ => hord.trans
  rw [lookup_toList hord (bstInv_balance htr hbst) key,
      lookup_toList hord hbst key, toList_balance]
  rfl

private theorem lookup_makeBlack {K V : Type} (cmp : K → K → Ordering) (t : RbTree K V) (key : K) :
    (makeBlack t).lookup cmp key = t.lookup cmp key := by
  cases t <;> rfl

/-- Looking up a just-inserted key returns the inserted value `some val`. -/
theorem lookup_insert_self {K V : Type} {lt : K → K → Prop} {cmp : K → K → Ordering}
    (hord : StrictWeakOrder lt cmp) {t : RbTree K V} (hbst : BstInv lt t)
    (key : K) (val : V) :
    (insert cmp key val t).lookup cmp key = some val := by
  unfold insert
  rw [lookup_makeBlack]
  induction t with
  | nil =>
    simp [insertAux, lookup, hord.cmp_self]
  | node c l k v r ihl ihr =>
    rcases hbst with ⟨hl, hr, hallL, hallR⟩
    simp only [insertAux]
    cases hcmp : cmp key k with
    | lt =>
      have hlt : lt key k := (hord.cmp_lt_iff key k).mp hcmp
      have hbst' : BstInv lt (.node c (insertAux cmp key val l) k v r) :=
        ⟨bstInv_insertAux hord hl, hr, allKeys_insertAux cmp hlt hallL, hallR⟩
      rw [lookup_balance hord hbst' key]
      simp [lookup, hcmp, ihl hl]
    | eq =>
      simp [lookup, hord.cmp_self]
    | gt =>
      have hgt : lt k key := (hord.cmp_gt_iff key k).mp hcmp
      have hbst' : BstInv lt (.node c l k v (insertAux cmp key val r)) :=
        ⟨hl, bstInv_insertAux hord hr, hallL, allKeys_insertAux cmp hgt hallR⟩
      rw [lookup_balance hord hbst' key]
      simp [lookup, hcmp, ihr hr]

end RbTree

/-! ## 5. Pointer-Linked Node Graph & `__tree_next_iter` Model -/

/-- Virtual address of a `__tree_node_base` or `__tree_end_node` in memory (`0#64` = null). -/
abbrev TreeNodeAddr := BitVec 64

/-- Pure link fields stored in a 32-byte `__tree_node_base<void*>` header. -/
structure TreeNodeLinks where
  left : TreeNodeAddr
  right : TreeNodeAddr
  parent : TreeNodeAddr
  isBlack : Bool
  deriving DecidableEq, Repr

/-- Pure partial map from node addresses to their link headers (representing live heap nodes
plus the sentinel `__end_node` whose `left` points to the root). -/
abbrev TreeNodeMap := TreeNodeAddr → Option TreeNodeLinks

/-- Encode the 32-byte `__tree_node_base<void*>` header (with 7 zero padding bytes). -/
@[expose] def TreeNodeLinks.encodeHeaderBytes (n : TreeNodeLinks) : List (BitVec 8) :=
  Arm64.leBytes64 n.left ++
    Arm64.leBytes64 n.right ++
    Arm64.leBytes64 n.parent ++
    [if n.isBlack then 1#8 else 0#8] ++
    List.replicate 7 0#8

theorem TreeNodeLinks.encodeHeaderBytes_length (n : TreeNodeLinks) :
    n.encodeHeaderBytes.length = NODE_HEADER_SIZE := by
  unfold encodeHeaderBytes NODE_HEADER_SIZE
  simp

/-- Encode the 8-byte `__tree_end_node` (`__left_` = root pointer). -/
@[expose] def encodeEndNodeBytes (root : TreeNodeAddr) : List (BitVec 8) :=
  Arm64.leBytes64 root

theorem encodeEndNodeBytes_length (root : TreeNodeAddr) :
    (encodeEndNodeBytes root).length = END_NODE_SIZE := by
  unfold encodeEndNodeBytes END_NODE_SIZE
  simp

/-- Encode the 24-byte `std::__tree` header (`__begin_node_`, `__end_node.__left_`, `__size_`). -/
@[expose] def encodeTreeHeaderBytes (beginNode root : TreeNodeAddr) (sz : Nat) :
    List (BitVec 8) :=
  Arm64.leBytes64 beginNode ++
    Arm64.leBytes64 root ++
    Arm64.leBytes64 (BitVec.ofNat 64 sz)

theorem encodeTreeHeaderBytes_length (beginNode root : TreeNodeAddr) (sz : Nat) :
    (encodeTreeHeaderBytes beginNode root sz).length = TREE_HEADER_SIZE := by
  unfold encodeTreeHeaderBytes TREE_HEADER_SIZE
  simp

/-- Fuel-bounded model of `std::__tree_min(x)`: follow `__left_` while non-null. -/
def treeMin (nodes : TreeNodeMap) : Nat → TreeNodeAddr → TreeNodeAddr
  | 0, x => x
  | fuel + 1, x =>
    match nodes x with
    | some nd =>
      if nd.left != 0#64 then treeMin nodes fuel nd.left else x
    | none => x

/-- Pure model of `std::__tree_is_left_child(x)`: `x == x->__parent_->__left_`. -/
def treeIsLeftChild (nodes : TreeNodeMap) (x : TreeNodeAddr) : Bool :=
  match nodes x with
  | some nd =>
    match nodes nd.parent with
    | some pnd => pnd.left == x
    | none => false
  | none => false

/-- Fuel-bounded parent-ascent loop in `std::__tree_next_iter`:
`while (!__tree_is_left_child(x)) x = x->__parent_; return x->__parent_;`. -/
def treeAscendToLeftAncestor (nodes : TreeNodeMap) : Nat → TreeNodeAddr → TreeNodeAddr
  | 0, x =>
    match nodes x with
    | some nd => nd.parent
    | none => x
  | fuel + 1, x =>
    match nodes x with
    | some nd =>
      if treeIsLeftChild nodes x then nd.parent
      else treeAscendToLeftAncestor nodes fuel nd.parent
    | none => x

/-- Fuel-bounded model of LLVM `libc++` `std::__tree_next_iter(x)`:
- if `x->__right_ != nullptr`, return `__tree_min(x->__right_)`;
- otherwise ascend through parents until `x` is a left child and return `x->__parent_`. -/
def treeNext (nodes : TreeNodeMap) (fuel : Nat) (x : TreeNodeAddr) : TreeNodeAddr :=
  match nodes x with
  | some nd =>
    if nd.right != 0#64 then treeMin nodes fuel nd.right
    else treeAscendToLeftAncestor nodes fuel x
  | none => x

theorem treeMin_leaf {nodes : TreeNodeMap} {fuel : Nat} {x : TreeNodeAddr} {nd : TreeNodeLinks}
    (hx : nodes x = some nd) (hleft : nd.left = 0#64) :
    treeMin nodes (fuel + 1) x = x := by
  simp [treeMin, hx, hleft]

theorem treeMin_step {nodes : TreeNodeMap} {fuel : Nat} {x : TreeNodeAddr} {nd : TreeNodeLinks}
    (hx : nodes x = some nd) (hleft : nd.left ≠ 0#64) :
    treeMin nodes (fuel + 1) x = treeMin nodes fuel nd.left := by
  simp [treeMin, hx, hleft]

theorem treeNext_right_nonnull {nodes : TreeNodeMap} {fuel : Nat} {x : TreeNodeAddr}
    {nd : TreeNodeLinks} (hx : nodes x = some nd) (hright : nd.right ≠ 0#64) :
    treeNext nodes fuel x = treeMin nodes fuel nd.right := by
  simp [treeNext, hx, hright]

theorem treeNext_left_child {nodes : TreeNodeMap} {fuel : Nat} {x : TreeNodeAddr}
    {nd pnd : TreeNodeLinks} (hx : nodes x = some nd) (hright : nd.right = 0#64)
    (hp : nodes nd.parent = some pnd) (hleft : pnd.left = x) :
    treeNext nodes (fuel + 1) x = nd.parent := by
  simp [treeNext, treeAscendToLeftAncestor, treeIsLeftChild, hx, hright, hp, hleft]

theorem treeNext_right_child_step {nodes : TreeNodeMap} {fuel : Nat} {x : TreeNodeAddr}
    {nd pnd : TreeNodeLinks} (hx : nodes x = some nd) (hright : nd.right = 0#64)
    (hp : nodes nd.parent = some pnd) (hne : pnd.left ≠ x) :
    treeNext nodes (fuel + 1) x = treeAscendToLeftAncestor nodes fuel nd.parent := by
  simp [treeNext, treeAscendToLeftAncestor, treeIsLeftChild, hx, hright, hp, hne]

end VerifiedLibraries.Libcxx.Pure
