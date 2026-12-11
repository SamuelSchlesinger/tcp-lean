/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure
public import VerifiedLibraries.Mallocng.Proofs.Pure.Constants
public import VerifiedLibraries.Mallocng.Proofs.Pure.SizeClass
public import VerifiedLibraries.Mallocng.Proofs.Pure.Enframe
public import VerifiedLibraries.Mallocng.Proofs.Pure.Model
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocMetaPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotMask
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.GroupInsertPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotNewPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotTrimPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.FreePure
public import VerifiedLibraries.Mallocng.Proofs.Pure.ReallocSlackPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.ReallocPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.TablePool

/-!
# Outer Heap Pool Invariant & Subtree-Telescoping Bounds (`VerifiedLibraries.Mallocng.Proofs.Pure.TablePoolInv`)

Defines:
1. Slot and group counting projections (`GroupDesc.isAllFree`, `slotUserAllocCount`,
   `GroupDesc.userAllocCount`, `slottedUserAllocCount`, `mmap63UserAllocCount`,
   `totalUserAllocCount`, `slottedUserAllocCountAfter`, `slottedPotential`, `allocPotential`)
   and mask-slot equivalences under `GroupWf`.
2. Outer heap structural invariant `PoolStructInv` (and `PoolStructInv_empty` witness), tracking
   `usage_sum`, `all_free_ring`, `nested_sc_bound`, `meta_supply`, and parent-child `groupId`
   ordering `nested_gid_lt`.
3. Composable pure preservation lemmas across all state transitions (`MallocngState.empty`,
   `initSecret`, `__malloc_alloc_meta` branches, `rotateActiveRingState`, `dequeueEmptyHeadState`,
   `activateHeadGroupState`, `commitUserAllocState`, `insertMmap63GroupState`,
   `insertRootMmapGroupState` / `insertNestedGroupState` chains, `inPlaceResizeState`,
   `mremapResizeState`, `vacateSlotState`, `freeSlotInGroupState`, `enqueueFreedGroupState`,
   `eraseMmapGroupState`, `eraseNestedGroupState`, `returnFreeMetaState`).
4. Subtree-telescoping non-free slot bounds, `inUse < 8` at empty active rings, total group-count
   and fast-`alloc_meta` supply bounds (`< 95 < 101`), and `PoolCore` `poolSmallGids` /
   `HASHBROWN_POOL_OVERHEAD = 524,288` budget arithmetic.

Imports **only** `ProofLib.Pure` and `VerifiedLibraries.Mallocng.Proofs.Pure.*`
(`pure-import-boundary`).
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng.Pure

/-! ## 1. Slot & Group Counting Definitions & `isAllFree` Equivalence -/

/-- Whether every slot `0 .. g.lastIdx` of `g` is marked available or freed in `(g.freedMask ||| g.availMask)`. -/
def GroupDesc.isAllFree (g : GroupDesc) : Bool :=
  ((g.freedMask ||| g.availMask) == fullSlotMask32 g.lastIdx)

/-- `1` on `.userAlloc ..`, `0` on `.free _` or `.nestedGroup ..`. -/
def slotUserAllocCount (sl : SlotStatus) : Nat :=
  match sl with
  | .userAlloc .. => 1
  | _ => 0

/-- `1` on `.nestedGroup ..`, `0` otherwise. -/
def slotNestedCount (sl : SlotStatus) : Nat :=
  match sl with
  | .nestedGroup .. => 1
  | _ => 0

/-- `0` on `.free _`, `1` on `.userAlloc ..` or `.nestedGroup ..`. -/
def slotNonFreeCount (sl : SlotStatus) : Nat :=
  match sl with
  | .free _ => 0
  | .userAlloc .. => 1
  | .nestedGroup .. => 1

/-- Number of live `.userAlloc` slots directly inside `g`. -/
def GroupDesc.userAllocCount (g : GroupDesc) : Nat :=
  (g.slots.map slotUserAllocCount).sum

/-- Number of `.nestedGroup` parent slots directly inside `g`. -/
def GroupDesc.nestedSlotCount (g : GroupDesc) : Nat :=
  (g.slots.map slotNestedCount).sum

/-- Number of non-free (`.userAlloc` or `.nestedGroup`) slots directly inside `g`. -/
def GroupDesc.nonFreeCount (g : GroupDesc) : Nat :=
  (g.slots.map slotNonFreeCount).sum

/-- Total live slotted (`sc < 48`) user allocations across `st.groups`. -/
def slottedUserAllocCount (st : MallocngState) : Nat :=
  ((st.groups.filter (fun g => decide (g.sc < 48))).map GroupDesc.userAllocCount).sum

/-- Total live individual-`mmap` (`sc == 63`) user allocations across `st.groups`. -/
def mmap63UserAllocCount (st : MallocngState) : Nat :=
  ((st.groups.filter (fun g => g.sc == MMAP_SC)).map GroupDesc.userAllocCount).sum

/-- Total live user allocations across `st.groups`. -/
def totalUserAllocCount (st : MallocngState) : Nat :=
  slottedUserAllocCount st + mmap63UserAllocCount st

/-- Total live slotted (`sc < 48`) user allocations in groups created at or after `gidLo`. -/
def slottedUserAllocCountAfter (st : MallocngState) (gidLo : Nat) : Nat :=
  ((st.groups.filter (fun g => decide (g.sc < 48 ∧ gidLo ≤ g.groupId))).map GroupDesc.userAllocCount).sum

/-- Slotted `vaSlots` potential (`32 * slottedUserAllocCount st + slotsAvail`). -/
def slottedPotential (st : MallocngState) (slotsAvail : Nat) : Nat :=
  32 * slottedUserAllocCount st + slotsAvail

/-- Full `vaSlots` potential (`32 * slottedUserAllocCount st + 6 * mmap63UserAllocCount st + slotsAvail`). -/
def allocPotential (st : MallocngState) (slotsAvail : Nat) : Nat :=
  32 * slottedUserAllocCount st + 6 * mmap63UserAllocCount st + slotsAvail

private theorem bv32_getLsbD_false_of_lt_pow {v : BitVec 32} {b i : Nat}
    (hb : v.toNat < 2 ^ b) (hle : b ≤ i) :
    v.getLsbD i = false := by
  change v.toNat.testBit i = false
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hle))

theorem GroupWf.slot_free_iff_mask_bit {st : MallocngState} {g : GroupDesc}
    (hgw : GroupWf st g) {idx : Nat} (hidx : idx < g.slots.length) :
    (g.freedMask ||| g.availMask).getLsbD idx = true ↔
      (match g.slots[idx]'hidx with | .free _ => True | _ => False) := by
  obtain ⟨_, _, _, _, _, hlast32, _, _, _, _, _, _, _, _, _, _, hsl_len,
    _, _, _, _, hvirgin, _, hsl_wf⟩ := hgw
  have hidx_le : idx ≤ g.lastIdx := by omega
  have hw := hsl_wf idx hidx
  have hor_comm : (g.availMask ||| g.freedMask).getLsbD idx = (g.freedMask ||| g.availMask).getLsbD idx := by
    rw [BitVec.getLsbD_or, BitVec.getLsbD_or, Bool.or_comm]
  have hbitSet_eq :
      (((g.availMask ||| g.freedMask).getLsbD idx) || decide (g.activeIdx < idx)) =
        (g.freedMask ||| g.availMask).getLsbD idx := by
    rw [hor_comm]
    by_cases hgt : g.activeIdx < idx
    · have hfr : g.freedMask.getLsbD idx = true := hvirgin idx hgt hidx_le
      rw [BitVec.getLsbD_or, hfr, Bool.true_or, Bool.true_or]
    · simp [hgt]
  dsimp only at hw
  rw [hbitSet_eq] at hw
  cases hsl : g.slots[idx]'hidx with
  | free _ =>
    rw [hsl] at hw
    exact ⟨fun _ => trivial, fun _ => hw⟩
  | userAlloc _ _ _ =>
    rw [hsl] at hw
    exact ⟨(fun ht => by rw [hw.1] at ht; cases ht), False.elim⟩
  | nestedGroup _ _ _ =>
    rw [hsl] at hw
    exact ⟨(fun ht => by rw [hw.1] at ht; cases ht), False.elim⟩

theorem GroupDesc.isAllFree_eq_true_iff {st : MallocngState} {g : GroupDesc}
    (hgw : GroupWf st g) :
    g.isAllFree = true ↔ ∀ sl ∈ g.slots, match sl with | .free _ => True | _ => False := by
  have hlast32 : g.lastIdx < 32 := hgw.2.2.2.2.2.1
  have hsl_len : g.slots.length = g.lastIdx + 1 := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hav_bnd : g.availMask.toNat < 2 ^ (g.lastIdx + 1) :=
    hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hfr_bnd : g.freedMask.toNat < 2 ^ (g.lastIdx + 1) :=
    hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold GroupDesc.isAllFree
  rw [beq_iff_eq]
  constructor
  · intro hmask sl hsl_mem
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hsl_mem
    refine (GroupWf.slot_free_iff_mask_bit hgw hidx).mp ?_
    rw [hmask, fullSlotMask32_getLsbD hlast32]
    exact decide_eq_true (by omega)
  · intro hall
    apply BitVec.eq_of_getLsbD_eq
    intro i hi32
    by_cases hle : i ≤ g.lastIdx
    · have hi_len : i < g.slots.length := by omega
      have hbit := (GroupWf.slot_free_iff_mask_bit hgw hi_len).mpr
        (hall (g.slots[i]'hi_len) (List.getElem_mem hi_len))
      rw [hbit, fullSlotMask32_getLsbD hlast32, decide_eq_true hle]
    · have hgt : g.lastIdx + 1 ≤ i := by omega
      rw [BitVec.getLsbD_or,
        bv32_getLsbD_false_of_lt_pow hfr_bnd hgt,
        bv32_getLsbD_false_of_lt_pow hav_bnd hgt,
        fullSlotMask32_getLsbD hlast32]
      simp [hle]

theorem GroupDesc.isAllFree_eq_false_iff {st : MallocngState} {g : GroupDesc}
    (hgw : GroupWf st g) :
    g.isAllFree = false ↔
      ∃ sl ∈ g.slots, match sl with | .userAlloc .. | .nestedGroup .. => True | .free _ => False := by
  rw [Bool.eq_false_iff]
  constructor
  · intro hnot
    refine Classical.byContradiction fun hno => hnot ((GroupDesc.isAllFree_eq_true_iff hgw).mpr ?_)
    intro sl hsl
    cases sl with
    | free _ => trivial
    | userAlloc a r o => exact False.elim (hno ⟨.userAlloc a r o, hsl, trivial⟩)
    | nestedGroup c r o => exact False.elim (hno ⟨.nestedGroup c r o, hsl, trivial⟩)
  · rintro ⟨sl, hsl, hnf⟩ htrue
    have hf := (GroupDesc.isAllFree_eq_true_iff hgw).mp htrue sl hsl
    cases sl <;> simp_all

theorem GroupDesc.nonFreeCount_eq_add (g : GroupDesc) :
    g.nonFreeCount = g.userAllocCount + g.nestedSlotCount := by
  unfold GroupDesc.nonFreeCount GroupDesc.userAllocCount GroupDesc.nestedSlotCount
  induction g.slots with
  | nil => rfl
  | cons sl rest ih =>
    simp only [List.map_cons, List.sum_cons]
    cases sl <;> simp only [slotNonFreeCount, slotUserAllocCount, slotNestedCount] <;> omega

theorem slottedUserAllocCountAfter_zero (st : MallocngState) :
    slottedUserAllocCountAfter st 0 = slottedUserAllocCount st := by
  unfold slottedUserAllocCountAfter slottedUserAllocCount
  congr 2
  apply List.filter_congr
  intro g _
  simp

/-! ## 2. Outer Heap Boundary Invariant `PoolStructInv` -/

/-- Outer heap structural invariant complementing `MallocngStateInv`:
    1. `usage_sum`: `usage_by_class[sc]` equals the exact total slot count of live `sc`-groups.
    2. `all_free_ring`: any completely free group (`g.isAllFree = true`) is a retained untrimmed
       root `mmap` group (`sizeClassStride g.sc ≤ g.stride`) in `7 ≤ sc < 39`, queued on
       `activeRings[sc]`, and unique in its size class.
    3. `nested_sc_bound`: every nested group (`g.mapPages = 0`) has `g.sc ≤ 19`, `g.sc ∉ {16, 18}`,
       and `1 ≤ g.lastIdx`.
    4. `meta_supply`: every `meta_area` supplies `101` `struct meta` slots across `groups`,
       `freeMetaRing`, and `availMetaCount`.
    5. `nested_gid_lt`: every nested child `g` was created strictly after its parent `pg`
       (`pg.groupId < g.groupId`) inside a parent class `pg.sc ≤ 23` (so `24 ≤ pg.sc → pg.nestedSlotCount = 0`). -/
structure PoolStructInv (st : MallocngState) : Prop where
  usage_sum :
    ∀ sc < 48, (st.usageByClass.getD sc 0#64).toNat =
      ((st.groups.filter (·.sc == sc)).map (fun g => g.lastIdx + 1)).sum
  all_free_ring :
    ∀ g ∈ st.groups, g.isAllFree = true →
      0 < g.mapPages ∧ sizeClassStride g.sc ≤ g.stride ∧ 7 ≤ g.sc ∧ g.sc < 39 ∧
      g.groupId ∈ st.activeRings.getD g.sc [] ∧
      (∀ g2 ∈ st.groups, g2.isAllFree = true → g2.sc = g.sc → g2.groupId = g.groupId)
  nested_sc_bound :
    ∀ g ∈ st.groups, g.mapPages = 0 →
      g.sc ≤ 19 ∧ g.sc ≠ 16 ∧ g.sc ≠ 18 ∧ 1 ≤ g.lastIdx
  meta_supply :
    101 * st.metaAreas.length ≤
      st.groups.length + st.freeMetaRing.length + st.availMetaCount
  nested_gid_lt :
    ∀ g ∈ st.groups, ∀ pg ∈ st.groups, ∀ idx,
      g.parentSlot = some (pg.groupId, idx) → pg.groupId < g.groupId ∧ pg.sc ≤ 23

/-- Intermediate variant of `PoolStructInv` allowing `inFlight` carved `struct meta` slots
    currently in flight (between `__malloc_alloc_meta` and group insertion, or between group
    erasure and `freeMetaRing` push). -/
structure PoolStructInvWithInFlight (st : MallocngState) (inFlight : Nat) : Prop where
  usage_sum :
    ∀ sc < 48, (st.usageByClass.getD sc 0#64).toNat =
      ((st.groups.filter (·.sc == sc)).map (fun g => g.lastIdx + 1)).sum
  all_free_ring :
    ∀ g ∈ st.groups, g.isAllFree = true →
      0 < g.mapPages ∧ sizeClassStride g.sc ≤ g.stride ∧ 7 ≤ g.sc ∧ g.sc < 39 ∧
      g.groupId ∈ st.activeRings.getD g.sc [] ∧
      (∀ g2 ∈ st.groups, g2.isAllFree = true → g2.sc = g.sc → g2.groupId = g.groupId)
  nested_sc_bound :
    ∀ g ∈ st.groups, g.mapPages = 0 →
      g.sc ≤ 19 ∧ g.sc ≠ 16 ∧ g.sc ≠ 18 ∧ 1 ≤ g.lastIdx
  meta_supply :
    101 * st.metaAreas.length ≤
      st.groups.length + st.freeMetaRing.length + st.availMetaCount + inFlight
  nested_gid_lt :
    ∀ g ∈ st.groups, ∀ pg ∈ st.groups, ∀ idx,
      g.parentSlot = some (pg.groupId, idx) → pg.groupId < g.groupId ∧ pg.sc ≤ 23

/-- Intermediate variant of `PoolStructInv` at `alloc_slot` exit where the freshly created active
    group at `excPos` may transiently satisfy `isAllFree = true` prior to committing its slot `0`
    to `.nestedGroup` or `.userAlloc`. -/
structure PoolStructInvExceptAt (st : MallocngState) (excPos inFlight : Nat) : Prop where
  usage_sum :
    ∀ sc < 48, (st.usageByClass.getD sc 0#64).toNat =
      ((st.groups.filter (·.sc == sc)).map (fun g => g.lastIdx + 1)).sum
  all_free_ring :
    ∀ (i : Nat) (hi : i < st.groups.length), i ≠ excPos →
      let g := st.groups[i]'hi
      g.isAllFree = true →
        0 < g.mapPages ∧ sizeClassStride g.sc ≤ g.stride ∧ 7 ≤ g.sc ∧ g.sc < 39 ∧
        g.groupId ∈ st.activeRings.getD g.sc [] ∧
        (∀ (j : Nat) (hj : j < st.groups.length), j ≠ excPos →
          (st.groups[j]'hj).isAllFree = true → (st.groups[j]'hj).sc = g.sc →
          (st.groups[j]'hj).groupId = g.groupId)
  nested_sc_bound :
    ∀ g ∈ st.groups, g.mapPages = 0 →
      g.sc ≤ 19 ∧ g.sc ≠ 16 ∧ g.sc ≠ 18 ∧ 1 ≤ g.lastIdx
  meta_supply :
    101 * st.metaAreas.length ≤
      st.groups.length + st.freeMetaRing.length + st.availMetaCount + inFlight
  nested_gid_lt :
    ∀ g ∈ st.groups, ∀ pg ∈ st.groups, ∀ idx,
      g.parentSlot = some (pg.groupId, idx) → pg.groupId < g.groupId ∧ pg.sc ≤ 23

private theorem stride_eq_of_fields {x y : GroupDesc}
    (hsc : x.sc = y.sc) (hli : x.lastIdx = y.lastIdx) (hmp : x.mapPages = y.mapPages) :
    x.stride = y.stride := by
  unfold GroupDesc.stride; rw [hsc, hli, hmp]

/-- @[inv_witness PoolStructInv] Initial `.bss` state satisfies `PoolStructInv`. -/
theorem PoolStructInv_empty (brk0 : BitVec 64) : PoolStructInv (MallocngState.empty brk0) where
  usage_sum sc hsc := by
    unfold MallocngState.empty
    dsimp only
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    simp [hsc]
  all_free_ring _ hg := nomatch hg
  nested_sc_bound _ hg := nomatch hg
  meta_supply := by unfold MallocngState.empty; simp
  nested_gid_lt _ hg := nomatch hg

/-- @[inv_witness PoolStructInvWithInFlight] Initial `.bss` witness for `PoolStructInvWithInFlight`. -/
theorem PoolStructInvWithInFlight_empty (brk0 : BitVec 64) (k : Nat) :
    PoolStructInvWithInFlight (MallocngState.empty brk0) k := by
  have h := PoolStructInv_empty brk0
  exact ⟨h.1, h.2, h.3, by have := h.4; omega, h.5⟩

/-- @[inv_witness PoolStructInvExceptAt] Initial `.bss` witness for `PoolStructInvExceptAt`. -/
theorem PoolStructInvExceptAt_empty (brk0 : BitVec 64) (excPos k : Nat) :
    PoolStructInvExceptAt (MallocngState.empty brk0) excPos k where
  usage_sum := (PoolStructInv_empty brk0).usage_sum
  all_free_ring _ hi := by unfold MallocngState.empty at hi; nomatch hi
  nested_sc_bound _ hg := nomatch hg
  meta_supply := by unfold MallocngState.empty; simp
  nested_gid_lt _ hg := nomatch hg

theorem PoolStructInvWithInFlight_zero_iff {st : MallocngState} :
    PoolStructInvWithInFlight st 0 ↔ PoolStructInv st := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨h1, h2, h3, by omega, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨h1, h2, h3, by omega, h5⟩

theorem PoolStructInv.toInFlight {st : MallocngState} (h : PoolStructInv st) (k : Nat := 0) :
    PoolStructInvWithInFlight st k :=
  ⟨h.1, h.2, h.3, by have := h.4; omega, h.5⟩

theorem PoolStructInvWithInFlight.toExceptAt {st : MallocngState} {k : Nat}
    (h : PoolStructInvWithInFlight st k) (excPos : Nat) :
    PoolStructInvExceptAt st excPos k where
  usage_sum := h.usage_sum
  all_free_ring i hi _ hfree := by
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := h.all_free_ring (st.groups[i]'hi) (List.getElem_mem hi) hfree
    exact ⟨m1, m2, m3, m4, m5, fun j hj _ hjf hjsc => m6 (st.groups[j]'hj) (List.getElem_mem hj) hjf hjsc⟩
  nested_sc_bound := h.nested_sc_bound
  meta_supply := h.meta_supply
  nested_gid_lt := h.nested_gid_lt

theorem slottedUserAllocCount_empty (brk0 : BitVec 64) :
    slottedUserAllocCount (MallocngState.empty brk0) = 0 := rfl

theorem slottedUserAllocCountAfter_empty (brk0 : BitVec 64) (gidLo : Nat) :
    slottedUserAllocCountAfter (MallocngState.empty brk0) gidLo = 0 := rfl

theorem mmap63UserAllocCount_empty (brk0 : BitVec 64) :
    mmap63UserAllocCount (MallocngState.empty brk0) = 0 := rfl

theorem totalUserAllocCount_empty (brk0 : BitVec 64) :
    totalUserAllocCount (MallocngState.empty brk0) = 0 := rfl

/-! ## 3. Pure Preservation Lemmas Across State Transitions -/

private theorem sum_filter_map_eq {α : Type} (xs : List α) (p : α → Bool) (f : α → Nat) :
    ((xs.filter p).map f).sum = (xs.map fun x => if p x then f x else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases hp : p x <;> simp [hp, ih]

private theorem sum_set_nat_eq (xs : List Nat) {i : Nat} (hi : i < xs.length) (v : Nat) :
    (xs.set i v).sum + xs[i]'hi = xs.sum + v := by
  induction xs generalizing i with
  | nil => nomatch hi
  | cons x rest ih =>
    cases i with
    | zero => simp [List.set]; omega
    | succ j =>
      have hj : j < rest.length := by simpa using hi
      have hrec := ih hj
      simp only [List.set, List.sum_cons, List.getElem_cons_succ]
      omega

private theorem map_set_sum_nat {α : Type} (xs : List α) {i : Nat} (hi : i < xs.length)
    (x' : α) (f : α → Nat) :
    ((xs.set i x').map f).sum + f (xs[i]'hi) = (xs.map f).sum + f x' := by
  have hi' : i < (xs.map f).length := by simp [hi]
  rw [List.map_set]
  simpa using sum_set_nat_eq (xs.map f) hi' (f x')

private theorem eraseIdx_split {α : Type} (xs : List α) {i : Nat} (hi : i < xs.length) :
    xs = xs.take i ++ (xs[i]'hi) :: xs.drop (i + 1) := by
  conv => lhs; rw [← List.take_append_drop i xs]
  rw [List.drop_eq_getElem_cons hi]

private theorem map_eraseIdx_sum_nat {α : Type} (xs : List α) {i : Nat} (hi : i < xs.length)
    (f : α → Nat) :
    ((xs.take i ++ xs.drop (i + 1)).map f).sum + f (xs[i]'hi) = (xs.map f).sum := by
  conv => rhs; rw [eraseIdx_split xs hi]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

private theorem mem_eraseIdx_iff_getElem {α : Type} (xs : List α) {i : Nat} (hi : i < xs.length)
    (y : α) :
    y ∈ xs.take i ++ xs.drop (i + 1) ↔
      ∃ (j : Nat) (hj : j < xs.length), j ≠ i ∧ xs[j]'hj = y := by
  constructor
  · intro hmem
    rw [List.mem_append] at hmem
    rcases hmem with htake | hdrop
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp htake
      have hj_lt : j < i := by simp [Nat.min_eq_left (Nat.le_of_lt hi)] at hj; exact hj
      refine ⟨j, by omega, by omega, ?_⟩
      rw [List.getElem_take]
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hdrop
      have hk_len : i + 1 + k < xs.length := by simp at hk; omega
      refine ⟨i + 1 + k, hk_len, by omega, ?_⟩
      rw [List.getElem_drop]
  · rintro ⟨j, hj, hne, rfl⟩
    rw [List.mem_append]
    by_cases hlt : j < i
    · left
      have hjt : j < (xs.take i).length := by simp [Nat.min_eq_left (Nat.le_of_lt hi), hlt]
      have heq : (xs.take i)[j]'hjt = xs[j]'hj := List.getElem_take
      exact heq ▸ List.getElem_mem hjt
    · right
      have hgt : i + 1 ≤ j := by omega
      have hjd : j - (i + 1) < (xs.drop (i + 1)).length := by simp; omega
      have heq : (xs.drop (i + 1))[j - (i + 1)]'hjd = xs[j]'hj := by
        rw [List.getElem_drop]
        congr 1; omega
      exact heq ▸ List.getElem_mem hjd

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
    obtain ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd
    obtain ⟨l1, l2, rfl⟩ := List.append_of_mem (hsub x List.mem_cons_self)
    have hsub' : ∀ z ∈ xs, z ∈ l1 ++ l2 := fun z hz => by
      have hm := hsub z (List.mem_cons_of_mem x hz)
      simp only [List.mem_append, List.mem_cons] at hm ⊢
      rcases hm with h1 | rfl | h2
      · exact Or.inl h1
      · exact False.elim (hx_not hz)
      · exact Or.inr h2
    have ih := nodup_length_le_of_subset hnd_xs hsub'
    simp only [List.length_cons, List.length_append] at ih ⊢
    omega

private theorem nodup_getElem_inj {α : Type} {xs : List α} (hnd : xs.Nodup)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length)
    (heq : xs[i]'hi = xs[j]'hj) : i = j := by
  induction xs generalizing i j with
  | nil => nomatch hi
  | cons x rest ih =>
    obtain ⟨hx_not, hrest_nd⟩ := List.nodup_cons.mp hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        exfalso
        have hj' : j' < rest.length := by simpa using hj
        have h0 : x = rest[j']'hj' := by simpa using heq
        exact hx_not (h0 ▸ List.getElem_mem hj')
    | succ i' =>
      cases j with
      | zero =>
        exfalso
        have hi' : i' < rest.length := by simpa using hi
        have h0 : x = rest[i']'hi' := by simpa using heq.symm
        exact hx_not (h0 ▸ List.getElem_mem hi')
      | succ j' =>
        exact congrArg Nat.succ (ih hrest_nd (by simpa using hi) (by simpa using hj) (by simpa using heq))

private theorem inv_metaAreas_wf {st : MallocngState} (hinv : MallocngStateInv st) :
    ∀ ma ∈ st.metaAreas,
      ma.base ≠ 0#64 ∧ ma.base.toNat % 4096 = 0 ∧ PURE_MMAP_MIN_ADDR ≤ ma.base.toNat ∧
      ma.base.toNat + 4096 ≤ PURE_USER_VA_LIMIT ∧ ma.carvedSlots ≤ META_AREA_NSLOTS :=
  hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem inv_groupId_nodup {st : MallocngState} (hinv : MallocngStateInv st) :
    (st.groups.map GroupDesc.groupId).Nodup :=
  hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem inv_metaAddr_nodup {st : MallocngState} (hinv : MallocngStateInv st) :
    (st.groups.map GroupDesc.metaAddr).Nodup :=
  hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem inv_groups_wf {st : MallocngState} (hinv : MallocngStateInv st) :
    ∀ g ∈ st.groups, GroupWf st g :=
  hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem inv_parent_ok {st : MallocngState} (hinv : MallocngStateInv st) :
    ∀ g ∈ st.groups, ∀ pid pidx, g.parentSlot = some (pid, pidx) →
      ∃ pg ∈ st.groups, pg.groupId = pid ∧
        ∃ (h : pidx < pg.slots.length) (preq off : Nat),
          pg.slots[pidx]'h = .nestedGroup g.groupId preq off :=
  hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem inv_phys_le {st : MallocngState} (hinv : MallocngStateInv st) :
    4096 * st.metaAreas.length + (st.groups.map GroupDesc.physBytes).sum ≤ MAX_HEAP_PHYS_INIT :=
  hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Under `MallocngStateInv st`, `st.groups.length ≤ 101 * st.metaAreas.length` and every
    per-class slot count sum plus `32` fits strictly below `2 ^ 64`. -/
theorem usage_sum_add32_lt_pow64 {st : MallocngState} (hinv : MallocngStateInv st) (sc : Nat) :
    ((st.groups.filter (·.sc == sc)).map (fun g => g.lastIdx + 1)).sum + 32 < 2 ^ 64 := by
  have hma_wf := inv_metaAreas_wf hinv
  have hgma_nd := inv_metaAddr_nodup hinv
  have hg_wf := inv_groups_wf hinv
  have hphys := inv_phys_le hinv
  let allSlots : List (BitVec 64) :=
    st.metaAreas.flatMap fun ma =>
      (List.range META_AREA_NSLOTS).map fun k => ma.base + BitVec.ofNat 64 (24 + 40 * k)
  have hall_len : allSlots.length = 101 * st.metaAreas.length := by
    dsimp only [allSlots]
    induction st.metaAreas with
    | nil => rfl
    | cons ma rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range,
        List.length_cons, ih]
      have : META_AREA_NSLOTS = 101 := rfl
      omega
  have hsub : ∀ m ∈ st.groups.map GroupDesc.metaAddr, m ∈ allSlots := by
    intro m hm
    obtain ⟨g, hg_mem, rfl⟩ := List.mem_map.mp hm
    obtain ⟨_, _, ⟨ma, hma_mem, k, hk_lt, hm_eq⟩, _⟩ := hg_wf g hg_mem
    have hk101 : k < META_AREA_NSLOTS := Nat.lt_of_lt_of_le hk_lt (hma_wf ma hma_mem).2.2.2.2
    exact List.mem_flatMap.mpr ⟨ma, hma_mem,
      List.mem_map.mpr ⟨k, List.mem_range.mpr hk101, hm_eq.symm⟩⟩
  have hgrp_le : st.groups.length ≤ 101 * st.metaAreas.length := by
    have hle := nodup_length_le_of_subset hgma_nd hsub
    simpa [hall_len] using hle
  have hsum_le : ((st.groups.filter (·.sc == sc)).map (fun g => g.lastIdx + 1)).sum ≤
      32 * st.groups.length := by
    have h1 : ∀ gs : List GroupDesc,
        (∀ g ∈ gs, g.lastIdx < 32) →
        ((gs.filter (·.sc == sc)).map (fun g => g.lastIdx + 1)).sum ≤ 32 * gs.length := by
      intro gs
      induction gs with
      | nil => intros; simp
      | cons g rest ih =>
        intro hall
        have hg32 : g.lastIdx < 32 := hall g List.mem_cons_self
        have hih := ih (fun x hx => hall x (List.mem_cons_of_mem g hx))
        cases hsc_eq : (g.sc == sc) <;>
          simp only [List.filter_cons, hsc_eq, Bool.false_eq_true, ↓reduceIte,
            List.map_cons, List.sum_cons, List.length_cons] <;> omega
    exact h1 st.groups (fun g hg => (hg_wf g hg).2.2.2.2.2.1)
  have hmax : MAX_HEAP_PHYS_INIT = 120 * (2 ^ 30) := rfl
  have hpow : 32 * (101 * ((120 * (2 ^ 30)) / 4096)) + 32 < 2 ^ 64 := by decide
  omega

/-- No-overflow helper for updating `usageByClass[sc]` by `+ cnt'` (`cnt' ≤ 32`). -/
theorem usage_add_toNat_of_inv {st : MallocngState} (hinv : MallocngStateInv st)
    {sc cnt' : Nat} (hsc : sc < 48) (hcnt : cnt' ≤ 32)
    (husg : (st.usageByClass.getD sc 0#64).toNat =
      ((st.groups.filter (·.sc == sc)).map (fun g => g.lastIdx + 1)).sum) :
    (st.usageByClass.getD sc 0#64 + BitVec.ofNat 64 cnt').toNat =
      (st.usageByClass.getD sc 0#64).toNat + cnt' := by
  have hlt := usage_sum_add32_lt_pow64 hinv sc
  have _ := hsc
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, husg,
    Nat.mod_eq_of_lt (by omega : cnt' < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

/-- Auxiliary-field updates (`initSecret`, `bounces`/`unmapSeq`/`seq`/`mmapCounter`) preserve
    `PoolStructInvWithInFlight` and all user-allocation counts. -/
theorem PoolStructInvWithInFlight_of_aux_eq {st st' : MallocngState} {k : Nat}
    (hp : PoolStructInvWithInFlight st k)
    (hgrps : st'.groups = st.groups)
    (hrings : st'.activeRings = st.activeRings)
    (husg : st'.usageByClass = st.usageByClass)
    (hma : st'.metaAreas.length = st.metaAreas.length)
    (hfm : st'.freeMetaRing.length = st.freeMetaRing.length)
    (hav : st'.availMetaCount = st.availMetaCount) :
    PoolStructInvWithInFlight st' k ∧
    slottedUserAllocCount st' = slottedUserAllocCount st ∧
    mmap63UserAllocCount st' = mmap63UserAllocCount st ∧
    (∀ gidLo, slottedUserAllocCountAfter st' gidLo = slottedUserAllocCountAfter st gidLo) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro sc hsc; rw [husg, hgrps]; exact hp.usage_sum sc hsc
    · rw [hgrps, hrings]; exact hp.all_free_ring
    · rw [hgrps]; exact hp.nested_sc_bound
    · have := hp.meta_supply; rw [hma, hfm, hav, hgrps]; omega
    · rw [hgrps]; exact hp.nested_gid_lt
  · simp [slottedUserAllocCount, hgrps]
  · simp [mmap63UserAllocCount, hgrps]
  · intro gidLo; simp [slottedUserAllocCountAfter, hgrps]

theorem PoolStructInv_initSecret {st : MallocngState} (hp : PoolStructInv st) (sec : BitVec 64) :
    PoolStructInv (initSecret st sec) := by
  rw [← PoolStructInvWithInFlight_zero_iff]
  exact (PoolStructInvWithInFlight_of_aux_eq (st' := initSecret st sec)
    (hp.toInFlight 0) rfl rfl rfl rfl rfl rfl).1

/-- `__malloc_alloc_meta` branch 1 (`popFreeMeta`: `freeMetaRing = m :: rest`) increments `inFlight`. -/
theorem PoolStructInvWithInFlight_popFreeMeta {st : MallocngState} {k : Nat}
    {m : BitVec 64} {rest : List (BitVec 64)}
    (hp : PoolStructInvWithInFlight st k)
    (hring : st.freeMetaRing = m :: rest) :
    PoolStructInvWithInFlight { st with freeMetaRing := rest } (k + 1) where
  usage_sum := hp.usage_sum
  all_free_ring := hp.all_free_ring
  nested_sc_bound := hp.nested_sc_bound
  meta_supply := by
    have hms := hp.meta_supply
    rw [hring, List.length_cons] at hms
    dsimp only; omega
  nested_gid_lt := hp.nested_gid_lt

/-- `__malloc_alloc_meta` branch 2 (`carveAvailMetaState`, `0 < st.availMetaCount`) increments `inFlight`. -/
theorem PoolStructInvWithInFlight_carveAvailMeta {st : MallocngState} {k idx : Nat}
    {ma' : MetaAreaDesc}
    (hp : PoolStructInvWithInFlight st k)
    (hav : 0 < st.availMetaCount) :
    PoolStructInvWithInFlight (carveAvailMetaState st idx ma') (k + 1) where
  usage_sum := hp.usage_sum
  all_free_ring := hp.all_free_ring
  nested_sc_bound := hp.nested_sc_bound
  meta_supply := by
    have hms := hp.meta_supply
    dsimp only [carveAvailMetaState]
    rw [List.length_set]
    omega
  nested_gid_lt := hp.nested_gid_lt

/-- `__malloc_alloc_meta` branch 3 (`appendMetaAreaState`, `st.availMetaCount = 0`) increments `inFlight`. -/
theorem PoolStructInvWithInFlight_appendMetaArea {st : MallocngState} {k : Nat}
    (hp : PoolStructInvWithInFlight st k)
    (hav0 : st.availMetaCount = 0)
    (p : BitVec 64) (fromMmap : Bool) (newAvailAreas newShift : Nat)
    (newCtxBrk newBrkCur : BitVec 64) :
    PoolStructInvWithInFlight
      (appendMetaAreaState st p fromMmap newAvailAreas newShift newCtxBrk newBrkCur)
      (k + 1) where
  usage_sum := hp.usage_sum
  all_free_ring := hp.all_free_ring
  nested_sc_bound := hp.nested_sc_bound
  meta_supply := by
    have hms := hp.meta_supply
    rw [hav0] at hms
    dsimp only [appendMetaAreaState]
    cases hgl : st.metaAreas.getLast? with
    | none =>
      have hemp : st.metaAreas = [] := List.getLast?_eq_none_iff.mp hgl
      simp [hemp] at hms ⊢
      omega
    | some lastMa =>
      have hne : st.metaAreas ≠ [] := fun h => by simp [h] at hgl
      have hpos : 0 < st.metaAreas.length := List.length_pos_iff.mpr hne
      simp only [List.length_append, List.length_take, List.length_cons, List.length_nil]
      omega
  nested_gid_lt := hp.nested_gid_lt

/-- `rotateActiveRingState` (`gid :: rest ↦ rest ++ [gid]`) preserves `PoolStructInvWithInFlight`
    and all user-allocation counts. -/
theorem PoolStructInvWithInFlight_rotateActiveRing {st : MallocngState} {k sc gid : Nat}
    {rest : List Nat}
    (hp : PoolStructInvWithInFlight st k)
    (hsc_len : sc < st.activeRings.length)
    (hring : st.activeRings[sc]? = some (gid :: rest)) :
    let st' := rotateActiveRingState st sc gid rest
    PoolStructInvWithInFlight st' k ∧
    slottedUserAllocCount st' = slottedUserAllocCount st ∧
    mmap63UserAllocCount st' = mmap63UserAllocCount st ∧
    (∀ gidLo, slottedUserAllocCountAfter st' gidLo = slottedUserAllocCountAfter st gidLo) ∧
    st'.groups = st.groups := by
  dsimp only [rotateActiveRingState]
  refine ⟨⟨hp.usage_sum, ?_, hp.nested_sc_bound, hp.meta_supply, hp.nested_gid_lt⟩,
    rfl, rfl, fun _ => rfl, rfl⟩
  intro g hg hfree
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hp.all_free_ring g hg hfree
  refine ⟨m1, m2, m3, m4, ?_, m6⟩
  dsimp only
  rw [List.getD_eq_getElem?_getD]
  by_cases heq : sc = g.sc
  · subst heq
    rw [List.getElem?_set_self hsc_len]
    rw [List.getD_eq_getElem?_getD, hring] at m5
    simp only [Option.getD_some, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at m5 ⊢
    exact m5.symm
  · rw [List.getElem?_set_ne heq, ← List.getD_eq_getElem?_getD]
    exact m5

theorem PoolStructInv_rotateActiveRing {st : MallocngState} {sc gid : Nat} {rest : List Nat}
    (hp : PoolStructInv st) (hsc_len : sc < st.activeRings.length)
    (hring : st.activeRings[sc]? = some (gid :: rest)) :
    PoolStructInv (rotateActiveRingState st sc gid rest) :=
  PoolStructInvWithInFlight_zero_iff.mp
    (PoolStructInvWithInFlight_rotateActiveRing (hp.toInFlight 0) hsc_len hring).1

private theorem dequeueGroupMap_fields (gid0 : Nat) (restAddrs : List (BitVec 64))
    (rest : List Nat) (g : GroupDesc) :
    let g' := dequeueGroupMap gid0 restAddrs rest g
    g'.groupId = g.groupId ∧ g'.sc = g.sc ∧ g'.lastIdx = g.lastIdx ∧
    g'.mapPages = g.mapPages ∧ g'.availMask = g.availMask ∧ g'.freedMask = g.freedMask ∧
    g'.parentSlot = g.parentSlot ∧ g'.slots = g.slots ∧ g'.isAllFree = g.isAllFree ∧
    g'.userAllocCount = g.userAllocCount ∧ g'.physBytes = g.physBytes := by
  dsimp only
  unfold dequeueGroupMap GroupDesc.isAllFree GroupDesc.userAllocCount GroupDesc.physBytes
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases rest.idxOf? g.groupId <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `dequeueEmptyHeadState` preserves `PoolStructInvWithInFlight`, all user-allocation counts,
    and `physBytes`. -/
theorem PoolStructInvWithInFlight_dequeueEmptyHead {st : MallocngState} {k sc gid0 : Nat}
    {rest : List Nat}
    (hinv : MallocngStateInv st)
    (hp : PoolStructInvWithInFlight st k)
    (hsc : sc < 48)
    (hring : st.activeRings[sc]? = some (gid0 :: rest))
    (hg0_empty : ∀ g ∈ st.groups, g.groupId = gid0 → g.availMask = 0#32 ∧ g.freedMask = 0#32) :
    let st' := dequeueEmptyHeadState st sc gid0 rest
    PoolStructInvWithInFlight st' k ∧
    slottedUserAllocCount st' = slottedUserAllocCount st ∧
    mmap63UserAllocCount st' = mmap63UserAllocCount st ∧
    (∀ gidLo, slottedUserAllocCountAfter st' gidLo = slottedUserAllocCountAfter st gidLo) ∧
    st'.groups.map GroupDesc.physBytes = st.groups.map GroupDesc.physBytes := by
  dsimp only [dequeueEmptyHeadState]
  generalize rest.map _ = rAddrs
  have hact_len : st.activeRings.length = 48 := hinv.2.2.2.2.2.2.2.1
  have hg_wf : ∀ g ∈ st.groups, GroupWf st g := inv_groups_wf hinv
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro s hs
    rw [hp.usage_sum s hs, sum_filter_map_eq, sum_filter_map_eq, List.map_map]
    congr 2; ext g
    obtain ⟨_, hsc_eq, hl_eq, _⟩ := dequeueGroupMap_fields gid0 rAddrs rest g
    simp [hsc_eq, hl_eq]
  · intro g' hg' hfree'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
    obtain ⟨eid, esc, eli, emp, eav, efm, _, _, eaf, _⟩ := dequeueGroupMap_fields gid0 rAddrs rest g
    rw [eaf] at hfree'
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hp.all_free_ring g hg hfree'
    refine ⟨emp ▸ m1, by rw [esc, stride_eq_of_fields esc eli emp]; exact m2, esc ▸ m3, esc ▸ m4, ?_, ?_⟩
    · dsimp only
      rw [esc, eid, List.getD_eq_getElem?_getD]
      by_cases heq : sc = g.sc
      · subst heq
        rw [List.getElem?_set_self (by omega)]
        rw [List.getD_eq_getElem?_getD, hring] at m5
        simp only [Option.getD_some, List.mem_cons] at m5 ⊢
        rcases m5 with hgid0 | hmem_rest
        · exfalso
          obtain ⟨hav0, hfm0⟩ := hg0_empty g hg hgid0
          have hlast32 : g.lastIdx < 32 := (hg_wf g hg).2.2.2.2.2.1
          unfold GroupDesc.isAllFree at hfree'
          rw [hav0, hfm0, beq_iff_eq] at hfree'
          exact fullSlotMask32_ne_zero hlast32 hfree'.symm
        · exact hmem_rest
      · rw [List.getElem?_set_ne heq, ← List.getD_eq_getElem?_getD]
        exact m5
    · intro g2' hg2' hf2' hsc2'
      obtain ⟨g2, hg2, rfl⟩ := List.mem_map.mp hg2'
      obtain ⟨eid2, esc2, _, _, _, _, _, _, eaf2, _⟩ := dequeueGroupMap_fields gid0 rAddrs rest g2
      rw [eid2, eid]
      exact m6 g2 hg2 (eaf2 ▸ hf2') ((esc2.symm.trans hsc2').trans esc)
  · intro g' hg' hmp'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
    obtain ⟨_, esc, eli, emp, _⟩ := dequeueGroupMap_fields gid0 rAddrs rest g
    rw [esc, eli]
    exact hp.nested_sc_bound g hg (emp ▸ hmp')
  · dsimp only; rw [List.length_map]; exact hp.meta_supply
  · intro g' hg' pg' hpg' idx hpar'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
    obtain ⟨pg, hpg, rfl⟩ := List.mem_map.mp hpg'
    obtain ⟨eid_g, _, _, _, _, _, epar_g, _⟩ := dequeueGroupMap_fields gid0 rAddrs rest g
    obtain ⟨eid_p, esc_p, _⟩ := dequeueGroupMap_fields gid0 rAddrs rest pg
    rw [eid_p, eid_g, esc_p]
    exact hp.nested_gid_lt g hg pg hpg idx (eid_p ▸ epar_g ▸ hpar')
  · unfold slottedUserAllocCount
    rw [sum_filter_map_eq, sum_filter_map_eq, List.map_map]
    congr 2; ext g
    obtain ⟨_, esc, _, _, _, _, _, _, _, eua, _⟩ := dequeueGroupMap_fields gid0 rAddrs rest g
    simp [esc, eua]
  · unfold mmap63UserAllocCount
    rw [sum_filter_map_eq, sum_filter_map_eq, List.map_map]
    congr 2; ext g
    obtain ⟨_, esc, _, _, _, _, _, _, _, eua, _⟩ := dequeueGroupMap_fields gid0 rAddrs rest g
    simp [esc, eua]
  · intro gidLo
    unfold slottedUserAllocCountAfter
    rw [sum_filter_map_eq, sum_filter_map_eq, List.map_map]
    congr 2; ext g
    obtain ⟨eid, esc, _, _, _, _, _, _, _, eua, _⟩ := dequeueGroupMap_fields gid0 rAddrs rest g
    simp [eid, esc, eua]
  · rw [List.map_map]
    apply List.map_congr_left
    intro g _
    exact (dequeueGroupMap_fields gid0 rAddrs rest g).2.2.2.2.2.2.2.2.2.2

theorem PoolStructInv_dequeueEmptyHead {st : MallocngState} {sc gid0 : Nat} {rest : List Nat}
    (hinv : MallocngStateInv st) (hp : PoolStructInv st) (hsc : sc < 48)
    (hring : st.activeRings[sc]? = some (gid0 :: rest))
    (hg0_empty : ∀ g ∈ st.groups, g.groupId = gid0 → g.availMask = 0#32 ∧ g.freedMask = 0#32) :
    let st' := dequeueEmptyHeadState st sc gid0 rest
    PoolStructInv st' ∧
    slottedUserAllocCount st' = slottedUserAllocCount st ∧
    mmap63UserAllocCount st' = mmap63UserAllocCount st ∧
    (∀ gidLo, slottedUserAllocCountAfter st' gidLo = slottedUserAllocCountAfter st gidLo) ∧
    st'.groups.map GroupDesc.physBytes = st.groups.map GroupDesc.physBytes := by
  have h := PoolStructInvWithInFlight_dequeueEmptyHead hinv (hp.toInFlight 0) hsc hring hg0_empty
  exact ⟨PoolStructInvWithInFlight_zero_iff.mp h.1, h.2⟩

/-- `activateHeadGroupState` preserves `isAllFree` pointwise, `PoolStructInvWithInFlight`,
    all user-allocation counts, and `physBytes`. -/
theorem PoolStructInvWithInFlight_activateHeadGroup {st : MallocngState} {k gPos newActive : Nat}
    (hinv : MallocngStateInv st)
    (hp : PoolStructInvWithInFlight st k)
    (hgPos : gPos < st.groups.length)
    (hav0 : (st.groups[gPos]'hgPos).availMask = 0#32)
    (hact_le : newActive ≤ (st.groups[gPos]'hgPos).lastIdx)
    (hne : (fullSlotMask32 newActive &&& (st.groups[gPos]'hgPos).freedMask) ≠ 0#32) :
    let st' := activateHeadGroupState st gPos newActive
    PoolStructInvWithInFlight st' k ∧
    slottedUserAllocCount st' = slottedUserAllocCount st ∧
    mmap63UserAllocCount st' = mmap63UserAllocCount st ∧
    (∀ gidLo, slottedUserAllocCountAfter st' gidLo = slottedUserAllocCountAfter st gidLo) ∧
    st'.groups.map GroupDesc.physBytes = st.groups.map GroupDesc.physBytes := by
  dsimp only
  let g := st.groups[gPos]'hgPos
  let g' : GroupDesc := { g with
    activeIdx := newActive
    availMask := fullSlotMask32 newActive &&& g.freedMask
    freedMask := g.freedMask &&& (0#32 - (2#32 <<< BitVec.ofNat 32 newActive)) }
  have hst'_eq : activateHeadGroupState st gPos newActive = { st with groups := st.groups.set gPos g' } := by
    unfold activateHeadGroupState; rw [List.getElem?_eq_getElem hgPos]
  rw [hst'_eq]
  have hgw : GroupWf st g :=
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g (List.getElem_mem hgPos)
  have hlast32 : g.lastIdx < 32 := hgw.2.2.2.2.2.1
  have hfr_bnd : g.freedMask.toNat < 2 ^ (g.lastIdx + 1) :=
    hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hor_eq : (g'.freedMask ||| g'.availMask) = (g.freedMask ||| g.availMask) := by
    have hact_or := (activateMask_props hact_le hlast32 hfr_bnd hne).2.2.1
    dsimp only [g']
    rw [BitVec.or_comm, hact_or, hav0, BitVec.or_zero]
  have haf_eq : g'.isAllFree = g.isAllFree := by
    unfold GroupDesc.isAllFree; rw [hor_eq]
  have hmem_orig : ∀ x ∈ st.groups.set gPos g',
      x = g' ∨ x ∈ st.groups := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    by_cases hij : i = gPos
    · subst hij; left; simp
    · right; rw [List.getElem_set_ne (Ne.symm hij)]
      exact List.getElem_mem (by simpa using hi)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro sc hsc
    rw [hp.usage_sum sc hsc, sum_filter_map_eq, sum_filter_map_eq]
    have h := map_set_sum_nat st.groups hgPos g' (fun x => if x.sc == sc then x.lastIdx + 1 else 0)
    have hf_eq : (if g'.sc == sc then g'.lastIdx + 1 else 0) =
        (if (st.groups[gPos]'hgPos).sc == sc then (st.groups[gPos]'hgPos).lastIdx + 1 else 0) := rfl
    rw [hf_eq] at h; dsimp only; omega
  · intro x hx hfx
    have hex : ∃ y ∈ st.groups, y.groupId = x.groupId ∧ y.sc = x.sc ∧ y.lastIdx = x.lastIdx ∧
        y.mapPages = x.mapPages ∧ y.isAllFree = true := by
      rcases hmem_orig x hx with rfl | hmem
      · exact ⟨g, List.getElem_mem hgPos, rfl, rfl, rfl, rfl, haf_eq ▸ hfx⟩
      · exact ⟨x, hmem, rfl, rfl, rfl, rfl, hfx⟩
    obtain ⟨y, hy, eid, esc, eli, emp, hfy⟩ := hex
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hp.all_free_ring y hy hfy
    refine ⟨emp ▸ m1, by rw [← esc, ← stride_eq_of_fields esc eli emp]; exact m2, esc ▸ m3, esc ▸ m4, eid ▸ esc ▸ m5, ?_⟩
    intro x2 hx2 hfx2 hsc2
    rcases hmem_orig x2 hx2 with rfl | hm2
    · rw [← eid]
      exact m6 g (List.getElem_mem hgPos) (haf_eq ▸ hfx2) (hsc2.trans esc.symm)
    · rw [← eid]
      exact m6 x2 hm2 hfx2 (hsc2.trans esc.symm)
  · intro x hx hmp
    rcases hmem_orig x hx with rfl | hmem
    · exact hp.nested_sc_bound g (List.getElem_mem hgPos) hmp
    · exact hp.nested_sc_bound x hmem hmp
  · dsimp only; rw [List.length_set]; exact hp.meta_supply
  · intro x hx px hpx idx hpar
    have hx0 : ∃ y ∈ st.groups, y.groupId = x.groupId ∧ y.parentSlot = x.parentSlot := by
      rcases hmem_orig x hx with rfl | hm
      · exact ⟨g, List.getElem_mem hgPos, rfl, rfl⟩
      · exact ⟨x, hm, rfl, rfl⟩
    have hp0 : ∃ py ∈ st.groups, py.groupId = px.groupId ∧ py.sc = px.sc := by
      rcases hmem_orig px hpx with rfl | hm
      · exact ⟨g, List.getElem_mem hgPos, rfl, rfl⟩
      · exact ⟨px, hm, rfl, rfl⟩
    obtain ⟨y, hy, eidy, epary⟩ := hx0
    obtain ⟨py, hpy, eidpy, escpy⟩ := hp0
    rw [← eidpy, ← eidy, ← escpy]
    exact hp.nested_gid_lt y hy py hpy idx (eidpy ▸ epary.trans hpar)
  · unfold slottedUserAllocCount
    rw [sum_filter_map_eq, sum_filter_map_eq]
    have h := map_set_sum_nat st.groups hgPos g'
      (fun x => if decide (x.sc < 48) then x.userAllocCount else 0)
    have hf_eq : (if decide (g'.sc < 48) then g'.userAllocCount else 0) =
        (if decide ((st.groups[gPos]'hgPos).sc < 48) then (st.groups[gPos]'hgPos).userAllocCount else 0) := rfl
    rw [hf_eq] at h; dsimp only; omega
  · unfold mmap63UserAllocCount
    rw [sum_filter_map_eq, sum_filter_map_eq]
    have h := map_set_sum_nat st.groups hgPos g'
      (fun x => if x.sc == MMAP_SC then x.userAllocCount else 0)
    have hf_eq : (if g'.sc == MMAP_SC then g'.userAllocCount else 0) =
        (if (st.groups[gPos]'hgPos).sc == MMAP_SC then (st.groups[gPos]'hgPos).userAllocCount else 0) := rfl
    rw [hf_eq] at h; dsimp only; omega
  · intro gidLo
    unfold slottedUserAllocCountAfter
    rw [sum_filter_map_eq, sum_filter_map_eq]
    have h := map_set_sum_nat st.groups hgPos g'
      (fun x => if decide (x.sc < 48 ∧ gidLo ≤ x.groupId) then x.userAllocCount else 0)
    have hf_eq : (if decide (g'.sc < 48 ∧ gidLo ≤ g'.groupId) then g'.userAllocCount else 0) =
        (if decide ((st.groups[gPos]'hgPos).sc < 48 ∧ gidLo ≤ (st.groups[gPos]'hgPos).groupId)
          then (st.groups[gPos]'hgPos).userAllocCount else 0) := rfl
    rw [hf_eq] at h; dsimp only; omega
  · dsimp only
    rw [List.map_set]
    have hpb : g'.physBytes = (st.groups.map GroupDesc.physBytes)[gPos]'(by simp [hgPos]) := by
      simp [g', g, GroupDesc.physBytes]
    rw [hpb, List.set_getElem_self]

theorem PoolStructInv_activateHeadGroup {st : MallocngState} {gPos newActive : Nat}
    (hinv : MallocngStateInv st) (hp : PoolStructInv st) (hgPos : gPos < st.groups.length)
    (hav0 : (st.groups[gPos]'hgPos).availMask = 0#32)
    (hact_le : newActive ≤ (st.groups[gPos]'hgPos).lastIdx)
    (hne : (fullSlotMask32 newActive &&& (st.groups[gPos]'hgPos).freedMask) ≠ 0#32) :
    let st' := activateHeadGroupState st gPos newActive
    PoolStructInv st' ∧
    slottedUserAllocCount st' = slottedUserAllocCount st ∧
    mmap63UserAllocCount st' = mmap63UserAllocCount st ∧
    (∀ gidLo, slottedUserAllocCountAfter st' gidLo = slottedUserAllocCountAfter st gidLo) ∧
    st'.groups.map GroupDesc.physBytes = st.groups.map GroupDesc.physBytes := by
  have h := PoolStructInvWithInFlight_activateHeadGroup hinv (hp.toInFlight 0) hgPos hav0 hact_le hne
  exact ⟨PoolStructInvWithInFlight_zero_iff.mp h.1, h.2⟩

/-- Committing slot `idx = ctz32Pure g.availMask` of `g = st.groups[gPos]` to `.userAlloc`
    heals any transient `PoolStructInvExceptAt st gPos k` exception (`g'.isAllFree = false`),
    restoring full `PoolStructInvWithInFlight st' k` and incrementing `slottedUserAllocCount` by `1`. -/
theorem PoolStructInvWithInFlight_commitUserAlloc_of_except
    {st : MallocngState} {gPos req off k : Nat}
    (hp : PoolStructInvExceptAt st gPos k)
    (hgPos : gPos < st.groups.length)
    (hsc : (st.groups[gPos]'hgPos).sc < 48)
    (hlast32 : (st.groups[gPos]'hgPos).lastIdx < 32)
    (hact_le : (st.groups[gPos]'hgPos).activeIdx ≤ (st.groups[gPos]'hgPos).lastIdx)
    (hsl_len : (st.groups[gPos]'hgPos).slots.length = (st.groups[gPos]'hgPos).lastIdx + 1)
    (hmask_ne : (st.groups[gPos]'hgPos).availMask ≠ 0#32)
    (hav_bnd : (st.groups[gPos]'hgPos).availMask.toNat < 2 ^ ((st.groups[gPos]'hgPos).activeIdx + 1))
    (hdisj : ((st.groups[gPos]'hgPos).availMask &&& (st.groups[gPos]'hgPos).freedMask) = 0#32)
    (hslot_free : ∃ (hidx : ctz32Pure (st.groups[gPos]'hgPos).availMask < (st.groups[gPos]'hgPos).slots.length)
      (hdr3 : Option (BitVec 8 × BitVec 16)),
      (st.groups[gPos]'hgPos).slots[ctz32Pure (st.groups[gPos]'hgPos).availMask]'hidx = .free hdr3) :
    let g := st.groups[gPos]'hgPos
    let idx := ctz32Pure g.availMask
    let g' : GroupDesc := { g with
      availMask := popLowestBit32 g.availMask
      slots := g.slots.set idx (.userAlloc st.nextAllocId req off) }
    let st' := commitUserAllocState st gPos g'
    g'.isAllFree = false ∧
    PoolStructInvWithInFlight st' k ∧
    slottedUserAllocCount st' = slottedUserAllocCount st + 1 ∧
    mmap63UserAllocCount st' = mmap63UserAllocCount st ∧
    (∀ gidLo, slottedUserAllocCountAfter st' gidLo =
      slottedUserAllocCountAfter st gidLo + (if gidLo ≤ g.groupId then 1 else 0)) ∧
    st'.groups.map GroupDesc.physBytes = st.groups.map GroupDesc.physBytes := by
  intro g idx g' st'
  obtain ⟨hidx_len, hdr3, hsl_eq⟩ := hslot_free
  have hpop := popLowestBit32_props hmask_ne hact_le hlast32 hav_bnd hdisj
  have hidx_le : idx ≤ g.lastIdx := hpop.2.1
  have hor_false : (g'.freedMask ||| g'.availMask).getLsbD idx = false := by
    dsimp only [g', idx]
    rw [BitVec.getLsbD_or, Bool.or_comm, ← BitVec.getLsbD_or]
    exact hpop.2.2.2.2.2.2.2.2.1
  have hg'_not_free : g'.isAllFree = false := by
    unfold GroupDesc.isAllFree
    rw [beq_eq_false_iff_ne]
    intro heq
    have hb := congrArg (fun v => v.getLsbD idx) heq
    rw [hor_false, fullSlotMask32_getLsbD hlast32, decide_eq_true hidx_le] at hb
    cases hb
  have hua_inc : g'.userAllocCount = g.userAllocCount + 1 := by
    unfold GroupDesc.userAllocCount
    have hs := map_set_sum_nat g.slots hidx_len (.userAlloc st.nextAllocId req off) slotUserAllocCount
    rw [hsl_eq] at hs
    dsimp only [g', slotUserAllocCount] at hs ⊢
    omega
  refine ⟨hg'_not_free, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro sc hsc_lt
    dsimp only [st', commitUserAllocState]
    rw [hp.usage_sum sc hsc_lt, sum_filter_map_eq, sum_filter_map_eq]
    have h := map_set_sum_nat st.groups hgPos g' (fun x => if x.sc == sc then x.lastIdx + 1 else 0)
    have hf_eq : (if g'.sc == sc then g'.lastIdx + 1 else 0) =
        (if (st.groups[gPos]'hgPos).sc == sc then (st.groups[gPos]'hgPos).lastIdx + 1 else 0) := rfl
    rw [hf_eq] at h; omega
  · intro x hx hfx
    dsimp only [st', commitUserAllocState] at hx ⊢
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hi_len : i < st.groups.length := by simpa using hi
    by_cases hij : i = gPos
    · subst hij
      rw [List.getElem_set_self] at hfx
      rw [hg'_not_free] at hfx; cases hfx
    · rw [List.getElem_set_ne (Ne.symm hij)] at hfx ⊢
      obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hp.all_free_ring i hi_len hij hfx
      refine ⟨m1, m2, m3, m4, m5, ?_⟩
      intro x2 hx2 hfx2 hsc2
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx2
      have hj_len : j < st.groups.length := by simpa using hj
      by_cases hjp : j = gPos
      · subst hjp
        rw [List.getElem_set_self] at hfx2
        rw [hg'_not_free] at hfx2; cases hfx2
      · rw [List.getElem_set_ne (Ne.symm hjp)] at hfx2 hsc2 ⊢
        exact m6 j hj_len hjp hfx2 hsc2
  · intro x hx hmp
    dsimp only [st', commitUserAllocState] at hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    by_cases hij : i = gPos
    · subst hij; simp only [List.getElem_set_self] at hmp ⊢
      exact hp.nested_sc_bound g (List.getElem_mem hgPos) hmp
    · rw [List.getElem_set_ne (Ne.symm hij)] at hmp ⊢
      exact hp.nested_sc_bound _ (List.getElem_mem (by simpa using hi)) hmp
  · dsimp only [st', commitUserAllocState]; rw [List.length_set]; exact hp.meta_supply
  · intro x hx px hpx j hpar
    dsimp only [st', commitUserAllocState] at hx hpx
    obtain ⟨i1, hi1, rfl⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨i2, hi2, rfl⟩ := List.mem_iff_getElem.mp hpx
    have hx_eq : ∃ y ∈ st.groups, y.groupId = ((st.groups.set gPos g')[i1]'hi1).groupId ∧
        y.parentSlot = ((st.groups.set gPos g')[i1]'hi1).parentSlot := by
      by_cases e1 : i1 = gPos
      · subst e1; exact ⟨g, List.getElem_mem hgPos, by simp [g', g]⟩
      · exact ⟨st.groups[i1]'(by simpa using hi1), List.getElem_mem _,
          by simp [List.getElem_set_ne (Ne.symm e1)]⟩
    have hp_eq : ∃ py ∈ st.groups, py.groupId = ((st.groups.set gPos g')[i2]'hi2).groupId ∧
        py.sc = ((st.groups.set gPos g')[i2]'hi2).sc := by
      by_cases e2 : i2 = gPos
      · subst e2; exact ⟨g, List.getElem_mem hgPos, by simp [g', g]⟩
      · exact ⟨st.groups[i2]'(by simpa using hi2), List.getElem_mem _,
          by simp [List.getElem_set_ne (Ne.symm e2)]⟩
    obtain ⟨y, hy, ey, epy⟩ := hx_eq
    obtain ⟨py, hpy, epy_id, epy_sc⟩ := hp_eq
    rw [← epy_id, ← ey, ← epy_sc]
    exact hp.nested_gid_lt y hy py hpy j (epy_id ▸ epy.trans hpar)
  · unfold slottedUserAllocCount
    dsimp only [st', commitUserAllocState]
    rw [sum_filter_map_eq, sum_filter_map_eq]
    have h := map_set_sum_nat st.groups hgPos g'
      (fun x => if decide (x.sc < 48) then x.userAllocCount else 0)
    have hsc_g' : g'.sc < 48 := hsc
    dsimp only [g] at hua_inc
    simp only [hsc, hsc_g', decide_true, ↓reduceIte, hua_inc] at h
    omega
  · unfold mmap63UserAllocCount
    dsimp only [st', commitUserAllocState]
    rw [sum_filter_map_eq, sum_filter_map_eq]
    have h := map_set_sum_nat st.groups hgPos g'
      (fun x => if x.sc == MMAP_SC then x.userAllocCount else 0)
    have hne63 : ((st.groups[gPos]'hgPos).sc == MMAP_SC) = false :=
      beq_false_of_ne (by change (st.groups[gPos]'hgPos).sc ≠ 63; omega)
    have hne63' : (g'.sc == MMAP_SC) = false := hne63
    simp only [hne63, hne63', Bool.false_eq_true, ↓reduceIte] at h
    omega
  · intro gidLo
    unfold slottedUserAllocCountAfter
    dsimp only [st', commitUserAllocState]
    rw [sum_filter_map_eq, sum_filter_map_eq]
    have h := map_set_sum_nat st.groups hgPos g'
      (fun x => if decide (x.sc < 48 ∧ gidLo ≤ x.groupId) then x.userAllocCount else 0)
    have hsc_g' : g'.sc < 48 := hsc
    dsimp only [g] at hua_inc
    by_cases hglo : gidLo ≤ g.groupId
    · have hglo_s : gidLo ≤ (st.groups[gPos]'hgPos).groupId := hglo
      have hglo_g' : gidLo ≤ g'.groupId := hglo
      simp only [hsc, hsc_g', hglo, hglo_s, hglo_g', and_self, decide_true, ↓reduceIte, hua_inc] at h ⊢
      omega
    · have hglo_s : ¬ gidLo ≤ (st.groups[gPos]'hgPos).groupId := hglo
      have hglo_g' : ¬ gidLo ≤ g'.groupId := hglo
      simp only [hsc, hsc_g', hglo, hglo_s, hglo_g', and_false, decide_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
      omega
  · dsimp only [st', commitUserAllocState]
    rw [List.map_set]
    have hpb : g'.physBytes = (st.groups.map GroupDesc.physBytes)[gPos]'(by simp [hgPos]) := by
      simp [g', g, GroupDesc.physBytes]
    rw [hpb, List.set_getElem_self]

/-- Fast-path `commitUserAllocState` directly preserves `PoolStructInv` under `MallocngStateInv`. -/
theorem PoolStructInv_commitUserAlloc {st : MallocngState} {gPos req off : Nat}
    (hinv : MallocngStateInv st)
    (hp : PoolStructInv st)
    (hgPos : gPos < st.groups.length)
    (hsc : (st.groups[gPos]'hgPos).sc < 48)
    (hmask_ne : (st.groups[gPos]'hgPos).availMask ≠ 0#32) :
    let g := st.groups[gPos]'hgPos
    let idx := ctz32Pure g.availMask
    let g' : GroupDesc := { g with
      availMask := popLowestBit32 g.availMask
      slots := g.slots.set idx (.userAlloc st.nextAllocId req off) }
    let st' := commitUserAllocState st gPos g'
    g'.isAllFree = false ∧
    PoolStructInv st' ∧
    slottedUserAllocCount st' = slottedUserAllocCount st + 1 ∧
    mmap63UserAllocCount st' = mmap63UserAllocCount st ∧
    (∀ gidLo, slottedUserAllocCountAfter st' gidLo =
      slottedUserAllocCountAfter st gidLo + (if gidLo ≤ g.groupId then 1 else 0)) ∧
    st'.groups.map GroupDesc.physBytes = st.groups.map GroupDesc.physBytes := by
  let g := st.groups[gPos]'hgPos
  have hgw : GroupWf st g :=
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g (List.getElem_mem hgPos)
  obtain ⟨_, _, _, _, _, w6, w7, _, _, _, _, _, _, _, _, _, w17, w18, w19, _, _, _, _, w24⟩ := hgw
  have hp_bits := popLowestBit32_props hmask_ne w7 w6 w19 w18
  have hidx_len : ctz32Pure g.availMask < g.slots.length := by rw [w17]; exact Nat.lt_succ_of_le hp_bits.2.1
  have hw_idx := w24 (ctz32Pure g.availMask) hidx_len
  have hbt : (((g.availMask ||| g.freedMask).getLsbD (ctz32Pure g.availMask)) ||
      decide (g.activeIdx < ctz32Pure g.availMask)) = true := by
    rw [BitVec.getLsbD_or, hp_bits.2.2.2.1]; rfl
  have hfree : ∃ hdr3, g.slots[ctz32Pure g.availMask]'hidx_len = .free hdr3 := by
    dsimp only at hw_idx
    cases hs : g.slots[ctz32Pure g.availMask]'hidx_len with
    | free hdr3 => exact ⟨hdr3, rfl⟩
    | userAlloc _ _ _ => rw [hs, hbt] at hw_idx; exact absurd hw_idx.1 Bool.noConfusion
    | nestedGroup _ _ _ => rw [hs, hbt] at hw_idx; exact absurd hw_idx.1 Bool.noConfusion
  obtain ⟨hdr3, hhdr3⟩ := hfree
  have hout := PoolStructInvWithInFlight_commitUserAlloc_of_except (req := req) (off := off)
    ((hp.toInFlight 0).toExceptAt gPos) hgPos hsc w6 w7 w17 hmask_ne w19 w18 ⟨hidx_len, hdr3, hhdr3⟩
  exact ⟨hout.1, PoolStructInvWithInFlight_zero_iff.mp hout.2.1, hout.2.2⟩

/-- Unified `alloc_slot` exit commit (`AllocSlotPostOk sc req st gPos` + `PoolStructInvExceptAt st gPos 0`
    → `PoolStructInv st'`), handling both `MallocngStateInv` and `TrimmedRootMmapWitness`. -/
theorem PoolStructInv_commitUserAlloc_of_postOk {st : MallocngState} {sc req gPos off : Nat}
    (hsc : sc < 48)
    (hok : AllocSlotPostOk sc req st gPos)
    (hp : PoolStructInvExceptAt st gPos 0) :
    ∃ (hgPos : gPos < st.groups.length),
      let g := st.groups[gPos]'hgPos
      let idx := ctz32Pure g.availMask
      let g' : GroupDesc := { g with
        availMask := popLowestBit32 g.availMask
        slots := g.slots.set idx (.userAlloc st.nextAllocId req off) }
      let st' := commitUserAllocState st gPos g'
      g'.isAllFree = false ∧
      PoolStructInv st' ∧
      slottedUserAllocCount st' = slottedUserAllocCount st + 1 ∧
      mmap63UserAllocCount st' = mmap63UserAllocCount st ∧
      (∀ gidLo, slottedUserAllocCountAfter st' gidLo =
        slottedUserAllocCountAfter st gidLo + (if gidLo ≤ g.groupId then 1 else 0)) ∧
      st'.groups.map GroupDesc.physBytes = st.groups.map GroupDesc.physBytes := by
  rcases hok with ⟨hinv, hgPos, hsc_eq, hmask_ne, _⟩ |
    ⟨st1, m, ga, mp, hdr3, _, rfl, rfl⟩
  · refine ⟨hgPos, ?_⟩
    let g := st.groups[gPos]'hgPos
    have hgw : GroupWf st g :=
      hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g (List.getElem_mem hgPos)
    obtain ⟨_, _, _, _, _, w6, w7, _, _, _, _, _, _, _, _, _, w17, w18, w19, _, _, _, _, w24⟩ := hgw
    have hp_bits := popLowestBit32_props hmask_ne w7 w6 w19 w18
    have hidx_len : ctz32Pure g.availMask < g.slots.length := by rw [w17]; exact Nat.lt_succ_of_le hp_bits.2.1
    have hw_idx := w24 (ctz32Pure g.availMask) hidx_len
    have hbt : (((g.availMask ||| g.freedMask).getLsbD (ctz32Pure g.availMask)) ||
        decide (g.activeIdx < ctz32Pure g.availMask)) = true := by
      rw [BitVec.getLsbD_or, hp_bits.2.2.2.1]; rfl
    have hfree : ∃ hdr, g.slots[ctz32Pure g.availMask]'hidx_len = .free hdr := by
      dsimp only at hw_idx
      cases hs : g.slots[ctz32Pure g.availMask]'hidx_len with
      | free hdr => exact ⟨hdr, rfl⟩
      | userAlloc _ _ _ => rw [hs, hbt] at hw_idx; exact absurd hw_idx.1 Bool.noConfusion
      | nestedGroup _ _ _ => rw [hs, hbt] at hw_idx; exact absurd hw_idx.1 Bool.noConfusion
    obtain ⟨hdr, hhdr⟩ := hfree
    have hout := PoolStructInvWithInFlight_commitUserAlloc_of_except (req := req) (off := off)
      hp hgPos (hsc_eq ▸ hsc) w6 w7 w17 hmask_ne w19 w18 ⟨hidx_len, hdr, hhdr⟩
    exact ⟨hout.1, PoolStructInvWithInFlight_zero_iff.mp hout.2.1, hout.2.2⟩
  · have hgPos : st1.groups.length <
        (insertRootMmapGroupState st1 sc (mkRootMmapGroup st1 m ga sc 0 0 mp hdr3)).groups.length := by
      simp [insertRootMmapGroupState]
    refine ⟨hgPos, ?_⟩
    have hget : (insertRootMmapGroupState st1 sc
        (mkRootMmapGroup st1 m ga sc 0 0 mp hdr3)).groups[st1.groups.length]'hgPos =
        mkRootMmapGroup st1 m ga sc 0 0 mp hdr3 := by
      simp [insertRootMmapGroupState]
    have hnp := newGroupMask_props (activeIdx := 0) (lastIdx := 0) (Nat.le_refl 0) (by decide)
    have hidx0 : ctz32Pure (mkRootMmapGroup st1 m ga sc 0 0 mp hdr3).availMask <
        (mkRootMmapGroup st1 m ga sc 0 0 mp hdr3).slots.length := by
      change ctz32Pure (fullSlotMask32 0) < 1
      rw [hnp.2.2.1]; decide
    have hout := PoolStructInvWithInFlight_commitUserAlloc_of_except (req := req) (off := off)
      hp hgPos (by rw [hget]; exact hsc)
      (by rw [hget]; dsimp [mkRootMmapGroup]; omega)
      (by rw [hget]; dsimp [mkRootMmapGroup]; omega)
      (by rw [hget]; rfl) (by rw [hget]; exact hnp.2.1) (by rw [hget]; exact hnp.2.2.2.2.2.2.1)
      (by rw [hget]; exact hnp.2.2.2.2.1)
      ⟨by rw [hget]; exact hidx0, hdr3, by
        simp only [hget]; change ([SlotStatus.free hdr3] : List SlotStatus)[ctz32Pure (fullSlotMask32 0)]'hidx0 = .free hdr3
        simp [hnp.2.2.1]⟩
    exact ⟨hout.1, PoolStructInvWithInFlight_zero_iff.mp hout.2.1, hout.2.2⟩

/-- `insertMmap63GroupState` consumes `1` in-flight `meta` slot, preserves `PoolStructInv`, leaves
    `slottedUserAllocCount` unchanged, and increments `mmap63UserAllocCount` by `1`. -/
theorem PoolStructInvWithInFlight_insertMmap63Group {st : MallocngState}
    {metaAddr groupAddr : BitVec 64} {mapPages req off k : Nat}
    (hinv : MallocngStateInv st)
    (hp : PoolStructInvWithInFlight st (k + 1))
    (hmp : 0 < mapPages) :
    let newG := mkMmap63Group st metaAddr groupAddr mapPages req off
    let st' := insertMmap63GroupState st newG
    newG.isAllFree = false ∧
    PoolStructInvWithInFlight st' k ∧
    slottedUserAllocCount st' = slottedUserAllocCount st ∧
    mmap63UserAllocCount st' = mmap63UserAllocCount st + 1 ∧
    (∀ gidLo, slottedUserAllocCountAfter st' gidLo = slottedUserAllocCountAfter st gidLo) ∧
    (st'.groups.map GroupDesc.physBytes).sum =
      (st.groups.map GroupDesc.physBytes).sum + mapPages * 4096 := by
  intro newG st'
  have hnew_nf : newG.isAllFree = false := by
    change ((0#32 ||| 0#32) == fullSlotMask32 0) = false; decide
  have hg_wf := inv_groups_wf hinv
  have hpar_inv := inv_parent_ok hinv
  refine ⟨hnew_nf, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro sc hsc
    dsimp only [st', insertMmap63GroupState]
    have hne : (newG.sc == sc) = false := beq_false_of_ne (by dsimp [newG, mkMmap63Group, MMAP_SC]; omega)
    rw [hp.usage_sum sc hsc, List.filter_append, List.filter_cons, hne]
    simp
  · intro g hg hfree
    dsimp only [st', insertMmap63GroupState] at hg ⊢
    rw [List.mem_append, List.mem_singleton] at hg
    rcases hg with hg_old | rfl
    · obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hp.all_free_ring g hg_old hfree
      refine ⟨m1, m2, m3, m4, m5, ?_⟩
      intro g2 hg2 hf2 hsc2
      rw [List.mem_append, List.mem_singleton] at hg2
      rcases hg2 with hg2_old | rfl
      · exact m6 g2 hg2_old hf2 hsc2
      · rw [hnew_nf] at hf2; cases hf2
    · rw [hnew_nf] at hfree; cases hfree
  · intro g hg hmp0
    dsimp only [st', insertMmap63GroupState] at hg
    rw [List.mem_append, List.mem_singleton] at hg
    rcases hg with hg_old | rfl
    · exact hp.nested_sc_bound g hg_old hmp0
    · exfalso; dsimp [newG, mkMmap63Group] at hmp0; omega
  · dsimp only [st', insertMmap63GroupState]
    rw [List.length_append, List.length_singleton]
    have hms := hp.meta_supply; omega
  · intro g hg pg hpg idx hpar
    dsimp only [st', insertMmap63GroupState] at hg hpg
    rw [List.mem_append, List.mem_singleton] at hg hpg
    rcases hg with hg_old | rfl
    · rcases hpg with hpg_old | rfl
      · exact hp.nested_gid_lt g hg_old pg hpg_old idx hpar
      · exfalso
        obtain ⟨pg0, hpg0, hpg0_id, _⟩ := hpar_inv g hg_old newG.groupId idx hpar
        have hlt := (hg_wf pg0 hpg0).1
        dsimp [newG, mkMmap63Group] at hpg0_id
        omega
    · cases hpar
  · unfold slottedUserAllocCount
    dsimp only [st', insertMmap63GroupState]
    rw [List.filter_append, List.filter_cons]
    have hlt48 : decide (newG.sc < 48) = false := rfl
    rw [hlt48]; simp
  · unfold mmap63UserAllocCount
    dsimp only [st', insertMmap63GroupState]
    rw [List.filter_append, List.filter_cons]
    have heq63 : (newG.sc == MMAP_SC) = true := rfl
    have hua1 : newG.userAllocCount = 1 := rfl
    rw [heq63]; simp [hua1]
  · intro gidLo
    unfold slottedUserAllocCountAfter
    dsimp only [st', insertMmap63GroupState]
    rw [List.filter_append, List.filter_cons]
    have hn48 : ¬ (newG.sc < 48) := by dsimp [newG, mkMmap63Group, MMAP_SC]; omega
    simp [hn48]
  · dsimp only [st', insertMmap63GroupState]
    rw [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have hpb : newG.physBytes = mapPages * 4096 := rfl
    rw [hpb]; omega

theorem PoolStructInv_insertMmap63Group {st : MallocngState}
    {metaAddr groupAddr : BitVec 64} {mapPages req off : Nat}
    (hinv : MallocngStateInv st)
    (hp : PoolStructInvWithInFlight st 1)
    (hmp : 0 < mapPages) :
    let newG := mkMmap63Group st metaAddr groupAddr mapPages req off
    let st' := insertMmap63GroupState st newG
    newG.isAllFree = false ∧
    PoolStructInv st' ∧
    slottedUserAllocCount st' = slottedUserAllocCount st ∧
    mmap63UserAllocCount st' = mmap63UserAllocCount st + 1 ∧
    (∀ gidLo, slottedUserAllocCountAfter st' gidLo = slottedUserAllocCountAfter st gidLo) ∧
    (st'.groups.map GroupDesc.physBytes).sum =
      (st.groups.map GroupDesc.physBytes).sum + mapPages * 4096 := by
  have h := PoolStructInvWithInFlight_insertMmap63Group
    (metaAddr := metaAddr) (groupAddr := groupAddr) (req := req) (off := off) hinv hp hmp
  exact ⟨h.1, PoolStructInvWithInFlight_zero_iff.mp h.2.1, h.2.2⟩

private theorem replicate_free_userAllocCount (n : Nat) (hdr : Option (BitVec 8 × BitVec 16)) :
    ((List.replicate n (SlotStatus.free hdr)).map slotUserAllocCount).sum = 0 := by
  simp [slotUserAllocCount]

/-- Inserting a freshly `mmap`-allocated root slotted group (`sc < 48`, `0 < mapPages`,
    `st.activeRings[sc]? = some []`) and adding `lastIdx + 1` to `usageByClass[sc]` consumes `1`
    in-flight `meta` slot and establishes `PoolStructInvExceptAt st' st.groups.length k`
    (transiently exempting the virgin new group until its child/user slot `0` is committed). -/
theorem PoolStructInvExceptAt_insertRootMmapGroup {st : MallocngState}
    {metaAddr groupAddr : BitVec 64} {sc lastIdx activeIdx mapPages k : Nat}
    {hdr3 : Option (BitVec 8 × BitVec 16)}
    (hinv : MallocngStateInv st)
    (hp : PoolStructInvWithInFlight st (k + 1))
    (hsc : sc < 48)
    (hring : st.activeRings[sc]? = some [])
    (hmp : 0 < mapPages)
    (hlast : lastIdx < 32) :
    let newG := mkRootMmapGroup st metaAddr groupAddr sc lastIdx activeIdx mapPages hdr3
    let st' := { insertRootMmapGroupState st sc newG with
      usageByClass := st.usageByClass.set sc
        (st.usageByClass.getD sc 0#64 + BitVec.ofNat 64 (lastIdx + 1)) }
    PoolStructInvExceptAt st' st.groups.length k ∧
    slottedUserAllocCount st' = slottedUserAllocCount st ∧
    mmap63UserAllocCount st' = mmap63UserAllocCount st ∧
    (∀ gidLo, slottedUserAllocCountAfter st' gidLo = slottedUserAllocCountAfter st gidLo) ∧
    (st'.groups.map GroupDesc.physBytes).sum =
      (st.groups.map GroupDesc.physBytes).sum + mapPages * 4096 := by
  intro newG st'
  have husg_len : st.usageByClass.length = 48 := hinv.2.2.2.2.1
  have hact_len : st.activeRings.length = 48 := hinv.2.2.2.2.2.2.2.1
  have hg_wf := inv_groups_wf hinv
  have hpar_inv := inv_parent_ok hinv
  have hua0 : newG.userAllocCount = 0 :=
    replicate_free_userAllocCount (lastIdx + 1) hdr3
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro s hs
    dsimp only [st', insertRootMmapGroupState]
    rw [List.getD_eq_getElem?_getD]
    by_cases heq : sc = s
    · subst heq
      rw [List.getElem?_set_self (by omega), Option.getD_some,
        usage_add_toNat_of_inv hinv hsc (by omega) (hp.usage_sum sc hsc),
        hp.usage_sum sc hsc, List.filter_append, List.filter_cons]
      have hself : (newG.sc == sc) = true := beq_self_eq_true sc
      rw [hself]; simp [newG, mkRootMmapGroup]
    · rw [List.getElem?_set_ne heq, ← List.getD_eq_getElem?_getD,
        hp.usage_sum s hs, List.filter_append, List.filter_cons]
      have hne_s : (newG.sc == s) = false := beq_false_of_ne heq
      rw [hne_s]; simp
  · intro i hi hne_pos g hfree
    dsimp only [g, st', insertRootMmapGroupState] at hi hfree ⊢
    rw [List.length_append, List.length_singleton] at hi
    have hi_lt : i < st.groups.length := by omega
    rw [List.getElem_append_left hi_lt] at hfree ⊢
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ :=
      hp.all_free_ring (st.groups[i]'hi_lt) (List.getElem_mem hi_lt) hfree
    have hsc_ne : sc ≠ (st.groups[i]'hi_lt).sc := by
      intro heq; subst heq
      rw [List.getD_eq_getElem?_getD, hring] at m5
      simp at m5
    refine ⟨m1, m2, m3, m4, ?_, ?_⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hsc_ne, ← List.getD_eq_getElem?_getD]
      exact m5
    · intro j hj hne_j hjfree hjsc
      rw [List.length_append, List.length_singleton] at hj
      have hj_lt : j < st.groups.length := by omega
      rw [List.getElem_append_left hj_lt] at hjfree hjsc ⊢
      exact m6 (st.groups[j]'hj_lt) (List.getElem_mem hj_lt) hjfree hjsc
  · intro g hg hmp0
    dsimp only [st', insertRootMmapGroupState] at hg
    rw [List.mem_append, List.mem_singleton] at hg
    rcases hg with hg_old | rfl
    · exact hp.nested_sc_bound g hg_old hmp0
    · exfalso; dsimp [newG, mkRootMmapGroup] at hmp0; omega
  · dsimp only [st', insertRootMmapGroupState]
    rw [List.length_append, List.length_singleton]
    have hms := hp.meta_supply; omega
  · intro g hg pg hpg idx hpar
    dsimp only [st', insertRootMmapGroupState] at hg hpg
    rw [List.mem_append, List.mem_singleton] at hg hpg
    rcases hg with hg_old | rfl
    · rcases hpg with hpg_old | rfl
      · exact hp.nested_gid_lt g hg_old pg hpg_old idx hpar
      · exfalso
        obtain ⟨pg0, hpg0, hpg0_id, _⟩ := hpar_inv g hg_old newG.groupId idx hpar
        have hlt := (hg_wf pg0 hpg0).1
        dsimp [newG, mkRootMmapGroup] at hpg0_id; omega
    · cases hpar
  · unfold slottedUserAllocCount
    dsimp only [st', insertRootMmapGroupState]
    rw [List.filter_append, List.filter_cons, List.filter_nil]
    cases decide (newG.sc < 48) <;> simp [hua0]
  · unfold mmap63UserAllocCount
    dsimp only [st', insertRootMmapGroupState]
    rw [List.filter_append, List.filter_cons, List.filter_nil]
    have hne63 : (newG.sc == MMAP_SC) = false := beq_false_of_ne (by dsimp [newG, mkRootMmapGroup, MMAP_SC]; omega)
    rw [hne63]; simp
  · intro gidLo
    unfold slottedUserAllocCountAfter
    dsimp only [st', insertRootMmapGroupState]
    rw [List.filter_append, List.filter_cons, List.filter_nil]
    cases decide (newG.sc < 48 ∧ gidLo ≤ newG.groupId) <;> simp [hua0]
  · dsimp only [st', insertRootMmapGroupState]
    rw [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have hpb : newG.physBytes = mapPages * 4096 := rfl
    rw [hpb]; omega

/-- Committing parent slot `pIdx = ctz32Pure pg.availMask` (`sc < pg.sc < 48`) to `.nestedGroup`
    heals any transient `all_free_ring` exemption at `pPos` (`pg'.isAllFree = false`), consumes `1`
    in-flight `meta` slot, adds `lastIdx + 1` to `usageByClass[sc]`, and shifts the transient
    exemption to the newly appended nested group at `st.groups.length`. -/
theorem PoolStructInvExceptAt_insertNestedGroup {st : MallocngState}
    {pPos pOff sc lastIdx parentReq k : Nat}
    {childMeta : BitVec 64}
    (hinv : MallocngStateInv st)
    (hpPos : pPos < st.groups.length)
    (hp : PoolStructInvExceptAt st pPos (k + 1))
    (hsc_lt_p : sc < (st.groups[pPos]'hpPos).sc)
    (hpSc : (st.groups[pPos]'hpPos).sc < 48)
    (hpsc23 : (st.groups[pPos]'hpPos).sc ≤ 23)
    (hpmask_ne : (st.groups[pPos]'hpPos).availMask ≠ 0#32)
    (hring : st.activeRings[sc]? = some [])
    (hnest : sc ≤ 19 ∧ sc ≠ 16 ∧ sc ≠ 18 ∧ 1 ≤ lastIdx) :
    let pg := st.groups[pPos]'hpPos
    let pIdx := ctz32Pure pg.availMask
    let pg' : GroupDesc := { pg with
      availMask := popLowestBit32 pg.availMask
      slots := pg.slots.set pIdx (.nestedGroup st.nextGroupId parentReq pOff) }
    let childG := mkNestedChildGroup st pg pIdx pOff childMeta sc lastIdx parentReq
    let st' := { insertNestedGroupState st pPos pg' sc childG with
      usageByClass := st.usageByClass.set sc
        (st.usageByClass.getD sc 0#64 + BitVec.ofNat 64 (lastIdx + 1)) }
    (lastIdx < 32 →
      pg'.isAllFree = false ∧
      PoolStructInvExceptAt st' st.groups.length k ∧
      slottedUserAllocCount st' = slottedUserAllocCount st ∧
      mmap63UserAllocCount st' = mmap63UserAllocCount st ∧
      (∀ gidLo, slottedUserAllocCountAfter st' gidLo = slottedUserAllocCountAfter st gidLo) ∧
      (st'.groups.map GroupDesc.physBytes).sum = (st.groups.map GroupDesc.physBytes).sum) := by
  intro pg pIdx pg' childG st' hlast
  have hsc : sc < 48 := by omega
  have husg_len : st.usageByClass.length = 48 := hinv.2.2.2.2.1
  have hg_wf := inv_groups_wf hinv
  have hpar_inv := inv_parent_ok hinv
  have hpg_wf : GroupWf st pg := hg_wf pg (List.getElem_mem hpPos)
  have hpl32 : pg.lastIdx < 32 := hpg_wf.2.2.2.2.2.1
  have hpact : pg.activeIdx ≤ pg.lastIdx := hpg_wf.2.2.2.2.2.2.1
  have hpsl_len : pg.slots.length = pg.lastIdx + 1 := hpg_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpdisj : (pg.availMask &&& pg.freedMask) = 0#32 :=
    hpg_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpav_bnd : pg.availMask.toNat < 2 ^ (pg.activeIdx + 1) :=
    hpg_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpw24 := hpg_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hpop := popLowestBit32_props hpmask_ne hpact hpl32 hpav_bnd hpdisj
  have hpIdx_len : pIdx < pg.slots.length := by rw [hpsl_len]; exact Nat.lt_succ_of_le hpop.2.1
  have hbt : (((pg.availMask ||| pg.freedMask).getLsbD pIdx) || decide (pg.activeIdx < pIdx)) = true := by
    rw [BitVec.getLsbD_or, hpop.2.2.2.1]; rfl
  have hp_free : ∃ hdr, pg.slots[pIdx]'hpIdx_len = .free hdr := by
    have hw := hpw24 pIdx hpIdx_len; dsimp only at hw
    cases hs : pg.slots[pIdx]'hpIdx_len with
    | free hdr => exact ⟨hdr, rfl⟩
    | userAlloc _ _ _ => rw [hs, hbt] at hw; exact absurd hw.1 Bool.noConfusion
    | nestedGroup _ _ _ => rw [hs, hbt] at hw; exact absurd hw.1 Bool.noConfusion
  obtain ⟨phdr, hphdr⟩ := hp_free
  have hpg'_nf : pg'.isAllFree = false := by
    unfold GroupDesc.isAllFree; rw [beq_eq_false_iff_ne]; intro heq
    have hb := congrArg (fun v => v.getLsbD pIdx) heq
    have hor0 : (pg'.freedMask ||| pg'.availMask).getLsbD pIdx = false := by
      dsimp only [pg']; rw [BitVec.getLsbD_or, Bool.or_comm, ← BitVec.getLsbD_or]
      exact hpop.2.2.2.2.2.2.2.2.1
    rw [hor0, fullSlotMask32_getLsbD hpl32, decide_eq_true hpop.2.1] at hb; cases hb
  have hpg'_ua : pg'.userAllocCount = pg.userAllocCount := by
    unfold GroupDesc.userAllocCount
    have hs := map_set_sum_nat pg.slots hpIdx_len (.nestedGroup st.nextGroupId parentReq pOff) slotUserAllocCount
    rw [hphdr] at hs; dsimp only [pg', slotUserAllocCount] at hs ⊢; omega
  have hc_ua : childG.userAllocCount = 0 := replicate_free_userAllocCount (lastIdx + 1) none
  refine ⟨hpg'_nf, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro s hs
    dsimp only [st', insertNestedGroupState]
    rw [List.filter_append, List.filter_cons, List.filter_nil, List.map_append, List.sum_append]
    have hset := map_set_sum_nat st.groups hpPos pg' (fun x => if x.sc == s then x.lastIdx + 1 else 0)
    have hf_eq : (if pg'.sc == s then pg'.lastIdx + 1 else 0) =
        (if (st.groups[pPos]'hpPos).sc == s then (st.groups[pPos]'hpPos).lastIdx + 1 else 0) := rfl
    rw [hf_eq] at hset
    have hsum_set : ((List.filter (·.sc == s) (st.groups.set pPos pg')).map (fun g => g.lastIdx + 1)).sum =
        ((st.groups.filter (·.sc == s)).map (fun g => g.lastIdx + 1)).sum := by
      rw [sum_filter_map_eq, sum_filter_map_eq]; omega
    rw [List.getD_eq_getElem?_getD, hsum_set]
    by_cases heq : sc = s
    · subst heq
      rw [List.getElem?_set_self (by omega), Option.getD_some,
        usage_add_toNat_of_inv hinv hsc (by omega) (hp.usage_sum sc hsc), hp.usage_sum sc hsc]
      have hcs : (childG.sc == sc) = true := beq_self_eq_true sc
      rw [hcs]; simp [childG, mkNestedChildGroup]
    · rw [List.getElem?_set_ne heq, ← List.getD_eq_getElem?_getD, hp.usage_sum s hs]
      have hcs : (childG.sc == s) = false := beq_false_of_ne heq
      rw [hcs]; simp
  · intro i hi hne_pos gx hfree
    dsimp only [gx, st', insertNestedGroupState] at hi hfree ⊢
    rw [List.length_append, List.length_set, List.length_singleton] at hi
    have hi_set : i < (st.groups.set pPos pg').length := by rw [List.length_set]; omega
    have hi_lt : i < st.groups.length := by omega
    rw [List.getElem_append_left hi_set] at hfree ⊢
    by_cases hip : i = pPos
    · subst hip; rw [List.getElem_set_self] at hfree; rw [hpg'_nf] at hfree; cases hfree
    · rw [List.getElem_set_ne (Ne.symm hip)] at hfree ⊢
      obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hp.all_free_ring i hi_lt hip hfree
      have hsc_ne : sc ≠ (st.groups[i]'hi_lt).sc := by
        intro heq; subst heq; rw [List.getD_eq_getElem?_getD, hring] at m5; simp at m5
      refine ⟨m1, m2, m3, m4, ?_, ?_⟩
      · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hsc_ne, ← List.getD_eq_getElem?_getD]; exact m5
      · intro j hj hne_j hjfree hjsc
        rw [List.length_append, List.length_set, List.length_singleton] at hj
        have hj_set : j < (st.groups.set pPos pg').length := by rw [List.length_set]; omega
        have hj_lt : j < st.groups.length := by omega
        rw [List.getElem_append_left hj_set] at hjfree hjsc ⊢
        by_cases hjp : j = pPos
        · subst hjp; rw [List.getElem_set_self] at hjfree; rw [hpg'_nf] at hjfree; cases hjfree
        · rw [List.getElem_set_ne (Ne.symm hjp)] at hjfree hjsc ⊢
          exact m6 j hj_lt hjp hjfree hjsc
  · intro x hx hmp0
    dsimp only [st', insertNestedGroupState] at hx
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx_set | rfl
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx_set
      by_cases hip : i = pPos
      · subst hip; rw [List.getElem_set_self] at hmp0 ⊢
        exact hp.nested_sc_bound pg (List.getElem_mem hpPos) hmp0
      · rw [List.getElem_set_ne (Ne.symm hip)] at hmp0 ⊢
        exact hp.nested_sc_bound _ (List.getElem_mem (by simpa using hi)) hmp0
    · exact hnest
  · dsimp only [st', insertNestedGroupState]
    rw [List.length_append, List.length_set, List.length_singleton]
    have hms := hp.meta_supply; omega
  · intro x hx px hpx idx hpar
    dsimp only [st', insertNestedGroupState] at hx hpx
    rw [List.mem_append, List.mem_singleton] at hx hpx
    have hset_orig : ∀ z ∈ st.groups.set pPos pg',
        ∃ y ∈ st.groups, y.groupId = z.groupId ∧ y.parentSlot = z.parentSlot ∧ y.sc = z.sc := fun z hz => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
      by_cases hip : i = pPos
      · subst hip; exact ⟨pg, List.getElem_mem hpPos, by simp [pg', pg]⟩
      · exact ⟨st.groups[i]'(by simpa using hi), List.getElem_mem _, by simp [List.getElem_set_ne (Ne.symm hip)]⟩
    rcases hx with hx_set | rfl
    · obtain ⟨y, hy, ey_id, ey_par, _⟩ := hset_orig x hx_set
      rcases hpx with hpx_set | rfl
      · obtain ⟨py, hpy, epy_id, _, epy_sc⟩ := hset_orig px hpx_set
        rw [← epy_id, ← ey_id, ← epy_sc]
        exact hp.nested_gid_lt y hy py hpy idx (epy_id ▸ ey_par.trans hpar)
      · exfalso
        obtain ⟨pg0, hpg0, hpg0_id, _⟩ := hpar_inv y hy childG.groupId idx (ey_par.trans hpar)
        have hlt := (hg_wf pg0 hpg0).1
        dsimp [childG, mkNestedChildGroup] at hpg0_id; omega
    · dsimp [childG, mkNestedChildGroup] at hpar ⊢
      injection hpar with hpair
      have hpid : pg.groupId = px.groupId := congrArg Prod.fst hpair
      have hpg_lt : pg.groupId < st.nextGroupId := hpg_wf.1
      refine ⟨by omega, ?_⟩
      rcases hpx with hpx_set | rfl
      · obtain ⟨i2, hi2, rfl⟩ := List.mem_iff_getElem.mp hpx_set
        have hi2_len : i2 < st.groups.length := by simpa using hi2
        by_cases hip2 : i2 = pPos
        · subst hip2; simp [pg', pg, hpsc23]
        · exfalso
          rw [List.getElem_set_ne (Ne.symm hip2)] at hpid
          exact hip2 (nodup_getElem_inj (inv_groupId_nodup hinv)
            (by simpa using hpPos) (by simpa using hi2_len) (by simpa [pg] using hpid)).symm
      · dsimp [childG, mkNestedChildGroup] at hpid; omega
  · unfold slottedUserAllocCount
    dsimp only [st', insertNestedGroupState]
    rw [List.filter_append, List.filter_cons, List.filter_nil, List.map_append, List.sum_append,
      sum_filter_map_eq, sum_filter_map_eq]
    have hset := map_set_sum_nat st.groups hpPos pg'
      (fun x => if decide (x.sc < 48) then x.userAllocCount else 0)
    have hsc_pg : pg'.sc = (st.groups[pPos]'hpPos).sc := rfl
    have hf_eq : (if decide (pg'.sc < 48) then pg'.userAllocCount else 0) =
        (if decide ((st.groups[pPos]'hpPos).sc < 48) then (st.groups[pPos]'hpPos).userAllocCount else 0) := by
      dsimp only [pg] at hpg'_ua; rw [hsc_pg, hpg'_ua]
    rw [hf_eq] at hset
    cases decide (childG.sc < 48) <;> simp only [↓reduceIte, Bool.false_eq_true, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, hc_ua] <;> omega
  · unfold mmap63UserAllocCount
    dsimp only [st', insertNestedGroupState]
    rw [List.filter_append, List.filter_cons, List.filter_nil, List.map_append, List.sum_append,
      sum_filter_map_eq, sum_filter_map_eq]
    have hset := map_set_sum_nat st.groups hpPos pg'
      (fun x => if x.sc == MMAP_SC then x.userAllocCount else 0)
    have hsc_pg : pg'.sc = (st.groups[pPos]'hpPos).sc := rfl
    have hf_eq : (if pg'.sc == MMAP_SC then pg'.userAllocCount else 0) =
        (if (st.groups[pPos]'hpPos).sc == MMAP_SC then (st.groups[pPos]'hpPos).userAllocCount else 0) := by
      dsimp only [pg] at hpg'_ua; rw [hsc_pg, hpg'_ua]
    rw [hf_eq] at hset
    have hne63 : (childG.sc == MMAP_SC) = false := beq_false_of_ne (by dsimp [childG, mkNestedChildGroup, MMAP_SC]; omega)
    rw [hne63]; simp only [Bool.false_eq_true, ↓reduceIte, List.map_nil, List.sum_nil]; omega
  · intro gidLo
    unfold slottedUserAllocCountAfter
    dsimp only [st', insertNestedGroupState]
    rw [List.filter_append, List.filter_cons, List.filter_nil, List.map_append, List.sum_append,
      sum_filter_map_eq, sum_filter_map_eq]
    have hset := map_set_sum_nat st.groups hpPos pg'
      (fun x => if decide (x.sc < 48 ∧ gidLo ≤ x.groupId) then x.userAllocCount else 0)
    have hsc_pg : pg'.sc = (st.groups[pPos]'hpPos).sc := rfl
    have hid_pg : pg'.groupId = (st.groups[pPos]'hpPos).groupId := rfl
    have hf_eq : (if decide (pg'.sc < 48 ∧ gidLo ≤ pg'.groupId) then pg'.userAllocCount else 0) =
        (if decide ((st.groups[pPos]'hpPos).sc < 48 ∧ gidLo ≤ (st.groups[pPos]'hpPos).groupId)
          then (st.groups[pPos]'hpPos).userAllocCount else 0) := by
      dsimp only [pg] at hpg'_ua; rw [hsc_pg, hid_pg, hpg'_ua]
    rw [hf_eq] at hset
    cases decide (childG.sc < 48 ∧ gidLo ≤ childG.groupId) <;>
      simp only [↓reduceIte, Bool.false_eq_true, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, hc_ua] <;> omega
  · dsimp only [st', insertNestedGroupState]
    rw [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have hset := map_set_sum_nat st.groups hpPos pg' GroupDesc.physBytes
    have hpb_pg : pg'.physBytes = (st.groups[pPos]'hpPos).physBytes := rfl
    have hpb_ch : childG.physBytes = 0 := by dsimp [childG, mkNestedChildGroup, GroupDesc.physBytes]
    rw [hpb_pg] at hset; rw [hpb_ch]; omega

/-- First halving loop of `alloc_slot` (`inUse < 4 * c` while `c` is even). -/
def medHalve1Pure (inUse : Nat) : Nat → Nat → Nat
  | 0, c => c
  | fuel + 1, c =>
    if c % 2 == 1 then c
    else if inUse < 4 * c then medHalve1Pure inUse fuel (c / 2)
    else c

/-- Second halving loop of `alloc_slot` (`0xfffff < c * stride`). -/
def medHalve2Pure (stride : Nat) : Nat → Nat → Nat
  | 0, c => c
  | fuel + 1, c =>
    if 0xfffff < c * stride then medHalve2Pure stride fuel (c / 2)
    else c

/-- Base slot count selected by `alloc_slot` for `sc < 48` before the `≤ 2048` / `mmap` split. -/
def allocSlotBaseCnt (sc inUse : Nat) : Nat :=
  if sc ≤ 8 then
    let j := if inUse == 0 then 0 else if inUse < 8 then 1 else 2
    (smallCntTabBytes.getD (3 * sc + j) 0#8).toNat
  else
    let c0 := (medCntTabBytes.getD (sc % 4) 0#8).toNat
    let c1 := medHalve1Pure inUse 5 c0
    medHalve2Pure (sizeClassStride sc) 5 c1

/-- `k` iterations of halving `c` while `c` is even (`k ≤ 5` exhausts `medHalve1Pure`). -/
def iterEvenHalve : Nat → Nat → Nat
  | 0, c => c
  | k + 1, c => if c % 2 == 1 then c else iterEvenHalve k (c / 2)

theorem medHalve1Pure_exists_iter (inUse : Nat) :
    ∀ fuel c, ∃ k ≤ fuel, medHalve1Pure inUse fuel c = iterEvenHalve k c
  | 0, _ => ⟨0, Nat.le_refl 0, rfl⟩
  | fuel + 1, c => by
    unfold medHalve1Pure
    by_cases hodd : (c % 2 == 1) = true
    · exact ⟨0, Nat.zero_le _, by simp [hodd, iterEvenHalve]⟩
    · simp only [hodd, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : inUse < 4 * c
      · obtain ⟨k, hk, heq⟩ := medHalve1Pure_exists_iter inUse fuel (c / 2)
        exact ⟨k + 1, Nat.succ_le_succ hk, by simp [hlt, iterEvenHalve, hodd, heq]⟩
      · exact ⟨0, Nat.zero_le _, by simp [hlt, iterEvenHalve]⟩

private theorem small_nested_sc_bound_fin (s : Fin 9) (j : Fin 3) :
    let cnt := (smallCntTabBytes.getD (3 * s.val + j.val) 0#8).toNat
    4 ≤ cnt ∧ cnt ≤ 31 := by
  revert s j; decide

private theorem med_nested_sc_bound_fin (s : Fin 48) (k : Fin 6) :
    9 ≤ s.val →
    let c0 := (medCntTabBytes.getD (s.val % 4) 0#8).toNat
    let cnt := medHalve2Pure (sizeClassStride s.val) 5 (iterEvenHalve k.val c0)
    (2 ≤ cnt ∧ cnt * sizeClassStride s.val + 16 ≤ 2048) →
      (s.val ≤ 19 ∧ s.val ≠ 16 ∧ s.val ≠ 18 ∧ 1 ≤ cnt - 1 ∧ cnt - 1 < 32) := by
  revert s k; decide

/-- Whenever `alloc_slot`'s count computation produces `cnt = allocSlotBaseCnt sc inUse` entering
    the nested-carving branch (`2 ≤ cnt` and `cnt * sizeClassStride sc + 16 ≤ 2048`), the child
    size class automatically satisfies `PoolStructInv.nested_sc_bound` (`sc ≤ 19`, `sc ≠ 16`,
    `sc ≠ 18`, `1 ≤ cnt - 1 < 32`, and `3 ≤ cnt - 1` for `sc ≤ 8`). -/
theorem nested_sc_bound_of_allocSlot_cnt {sc inUse : Nat} (hsc : sc < 48)
    (hcnt2 : 2 ≤ allocSlotBaseCnt sc inUse)
    (hfit : allocSlotBaseCnt sc inUse * sizeClassStride sc + 16 ≤ 2048) :
    let lastIdx := allocSlotBaseCnt sc inUse - 1
    sc ≤ 19 ∧ sc ≠ 16 ∧ sc ≠ 18 ∧ 1 ≤ lastIdx ∧ lastIdx < 32 ∧ (sc ≤ 8 → 3 ≤ lastIdx) := by
  dsimp only
  by_cases hsc8 : sc ≤ 8
  · unfold allocSlotBaseCnt
    simp only [hsc8, ↓reduceIte]
    let j := if inUse == 0 then 0 else if inUse < 8 then 1 else 2
    have hj : j < 3 := by
      dsimp [j]; cases inUse == 0 <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · split <;> omega
      · omega
    obtain ⟨h4, h31⟩ := small_nested_sc_bound_fin ⟨sc, by omega⟩ ⟨j, hj⟩
    dsimp only [j] at h4 h31
    refine ⟨by omega, by omega, by omega, by omega, by omega, fun _ => by omega⟩
  · have h9 : 9 ≤ sc := by omega
    have hent : allocSlotBaseCnt sc inUse =
        medHalve2Pure (sizeClassStride sc) 5
          (medHalve1Pure inUse 5 (medCntTabBytes.getD (sc % 4) 0#8).toNat) := by
      unfold allocSlotBaseCnt; simp [hsc8]
    rw [hent] at hcnt2 hfit ⊢
    obtain ⟨k, hk5, hk_eq⟩ :=
      medHalve1Pure_exists_iter inUse 5 (medCntTabBytes.getD (sc % 4) 0#8).toNat
    rw [hk_eq] at hcnt2 hfit ⊢
    obtain ⟨m1, m2, m3, m4, m5⟩ :=
      med_nested_sc_bound_fin ⟨sc, hsc⟩ ⟨k, by omega⟩ h9 ⟨hcnt2, hfit⟩
    exact ⟨m1, m2, m3, m4, m5, fun h => absurd h hsc8⟩

private theorem filter_set_eq_of_false {α : Type} (xs : List α) {i : Nat} (hi : i < xs.length)
    (v : α) (p : α → Bool) (h0 : p (xs[i]'hi) = false) (hv : p v = false) :
    (xs.set i v).filter p = xs.filter p := by
  induction xs generalizing i with
  | nil => nomatch hi
  | cons x rest ih =>
    cases i with
    | zero =>
      dsimp only [List.set]
      have hx : p x = false := h0
      simp [hx, hv]
    | succ j =>
      have hj : j < rest.length := by simpa using hi
      dsimp only [List.set]
      cases hp_x : p x <;> simp [hp_x, ih hj h0]

/-- Alias for `inPlaceResizeState` (`Pure/ReallocSlackPure.lean`). -/
abbrev inplaceResizeState := inPlaceResizeState

/-- `inPlaceResizeState` preserves `PoolStructInv`, all user-allocation counts, and `physBytes`. -/
theorem PoolStructInv_inPlaceResize {st : MallocngState}
    {gPos idx allocId oldReq newReq oldOff off : Nat}
    (hp : PoolStructInv st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq oldOff) :
    let st' := inPlaceResizeState st gPos idx allocId newReq off
    PoolStructInv st' ∧
    slottedUserAllocCount st' = slottedUserAllocCount st ∧
    mmap63UserAllocCount st' = mmap63UserAllocCount st ∧
    (∀ gidLo, slottedUserAllocCountAfter st' gidLo = slottedUserAllocCountAfter st gidLo) ∧
    st'.groups.map GroupDesc.physBytes = st.groups.map GroupDesc.physBytes := by
  intro st'
  let g := st.groups[gPos]'hgPos
  let g' : GroupDesc := { g with slots := g.slots.set idx (.userAlloc allocId newReq off) }
  have hst' : st' = { st with groups := st.groups.set gPos g' } := by
    unfold st' inPlaceResizeState; rw [List.getElem?_eq_getElem hgPos]
  rw [hst']
  have hua_eq : g'.userAllocCount = (st.groups[gPos]'hgPos).userAllocCount := by
    unfold GroupDesc.userAllocCount
    have hs := map_set_sum_nat g.slots hidx (.userAlloc allocId newReq off) slotUserAllocCount
    rw [hsl] at hs; dsimp only [g', g, slotUserAllocCount] at hs ⊢; omega
  have hmem_orig : ∀ x ∈ st.groups.set gPos g', x = g' ∨ x ∈ st.groups := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    by_cases hij : i = gPos
    · subst hij; left; simp
    · right; rw [List.getElem_set_ne (Ne.symm hij)]; exact List.getElem_mem (by simpa using hi)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro sc hsc
    rw [hp.usage_sum sc hsc, sum_filter_map_eq, sum_filter_map_eq]
    have h := map_set_sum_nat st.groups hgPos g' (fun x => if x.sc == sc then x.lastIdx + 1 else 0)
    have hf_eq : (if g'.sc == sc then g'.lastIdx + 1 else 0) =
        (if (st.groups[gPos]'hgPos).sc == sc then (st.groups[gPos]'hgPos).lastIdx + 1 else 0) := rfl
    rw [hf_eq] at h; dsimp only; omega
  · intro x hx hfx
    have hex : ∃ y ∈ st.groups, y.groupId = x.groupId ∧ y.sc = x.sc ∧ y.lastIdx = x.lastIdx ∧
        y.mapPages = x.mapPages ∧ y.isAllFree = true := by
      rcases hmem_orig x hx with rfl | hm
      · exact ⟨g, List.getElem_mem hgPos, rfl, rfl, rfl, rfl, hfx⟩
      · exact ⟨x, hm, rfl, rfl, rfl, rfl, hfx⟩
    obtain ⟨y, hy, eid, esc, eli, emp, hfy⟩ := hex
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hp.all_free_ring y hy hfy
    refine ⟨emp ▸ m1, by rw [← esc, ← stride_eq_of_fields esc eli emp]; exact m2, esc ▸ m3, esc ▸ m4, eid ▸ esc ▸ m5, ?_⟩
    intro x2 hx2 hfx2 hsc2
    rcases hmem_orig x2 hx2 with rfl | hm2
    · rw [← eid]; exact m6 g (List.getElem_mem hgPos) hfx2 (hsc2.trans esc.symm)
    · rw [← eid]; exact m6 x2 hm2 hfx2 (hsc2.trans esc.symm)
  · intro x hx hmp0
    rcases hmem_orig x hx with rfl | hm
    · exact hp.nested_sc_bound g (List.getElem_mem hgPos) hmp0
    · exact hp.nested_sc_bound x hm hmp0
  · dsimp only; rw [List.length_set]; exact hp.meta_supply
  · intro x hx px hpx j hpar
    have hx0 : ∃ y ∈ st.groups, y.groupId = x.groupId ∧ y.parentSlot = x.parentSlot := by
      rcases hmem_orig x hx with rfl | hm
      · exact ⟨g, List.getElem_mem hgPos, rfl, rfl⟩
      · exact ⟨x, hm, rfl, rfl⟩
    have hp0 : ∃ py ∈ st.groups, py.groupId = px.groupId ∧ py.sc = px.sc := by
      rcases hmem_orig px hpx with rfl | hm
      · exact ⟨g, List.getElem_mem hgPos, rfl, rfl⟩
      · exact ⟨px, hm, rfl, rfl⟩
    obtain ⟨y, hy, ey, epy⟩ := hx0; obtain ⟨py, hpy, epy_id, epy_sc⟩ := hp0
    rw [← epy_id, ← ey, ← epy_sc]; exact hp.nested_gid_lt y hy py hpy j (epy_id ▸ epy.trans hpar)
  · unfold slottedUserAllocCount; rw [sum_filter_map_eq, sum_filter_map_eq]
    have h := map_set_sum_nat st.groups hgPos g' (fun x => if decide (x.sc < 48) then x.userAllocCount else 0)
    have hsc_eq : g'.sc = (st.groups[gPos]'hgPos).sc := rfl
    rw [show (if decide (g'.sc < 48) then g'.userAllocCount else 0) =
      (if decide ((st.groups[gPos]'hgPos).sc < 48) then (st.groups[gPos]'hgPos).userAllocCount else 0) by
      rw [hsc_eq, hua_eq]] at h; dsimp only; omega
  · unfold mmap63UserAllocCount; rw [sum_filter_map_eq, sum_filter_map_eq]
    have h := map_set_sum_nat st.groups hgPos g' (fun x => if x.sc == MMAP_SC then x.userAllocCount else 0)
    have hsc_eq : g'.sc = (st.groups[gPos]'hgPos).sc := rfl
    rw [show (if g'.sc == MMAP_SC then g'.userAllocCount else 0) =
      (if (st.groups[gPos]'hgPos).sc == MMAP_SC then (st.groups[gPos]'hgPos).userAllocCount else 0) by
      rw [hsc_eq, hua_eq]] at h; dsimp only; omega
  · intro gidLo; unfold slottedUserAllocCountAfter; rw [sum_filter_map_eq, sum_filter_map_eq]
    have h := map_set_sum_nat st.groups hgPos g'
      (fun x => if decide (x.sc < 48 ∧ gidLo ≤ x.groupId) then x.userAllocCount else 0)
    have hsc_eq : g'.sc = (st.groups[gPos]'hgPos).sc := rfl
    have hid_eq : g'.groupId = (st.groups[gPos]'hgPos).groupId := rfl
    rw [show (if decide (g'.sc < 48 ∧ gidLo ≤ g'.groupId) then g'.userAllocCount else 0) =
      (if decide ((st.groups[gPos]'hgPos).sc < 48 ∧ gidLo ≤ (st.groups[gPos]'hgPos).groupId)
        then (st.groups[gPos]'hgPos).userAllocCount else 0) by rw [hsc_eq, hid_eq, hua_eq]] at h
    dsimp only; omega
  · dsimp only; rw [List.map_set]
    have hpb : g'.physBytes = (st.groups.map GroupDesc.physBytes)[gPos]'(by simp [hgPos]) := by
      simp [g', g, GroupDesc.physBytes]
    rw [hpb, List.set_getElem_self]

/-- `mremapResizeState` (`sc = MMAP_SC = 63`, `0 < newPages`) preserves `PoolStructInv`, all
    user-allocation counts, and the exact filtered list of slotted (`sc < 48`) groups. -/
theorem PoolStructInv_mremapResize {st : MallocngState}
    {gPos allocId oldReq newReq oldOff off newPages : Nat} {newGroupAddr : BitVec 64}
    (hinv : MallocngStateInv st)
    (hp : PoolStructInv st)
    (hgPos : gPos < st.groups.length)
    (hsc63 : (st.groups[gPos]'hgPos).sc = MMAP_SC)
    (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq oldOff)
    (hmp : 0 < newPages) :
    let st' := mremapResizeState st gPos newGroupAddr newPages allocId newReq off
    PoolStructInv st' ∧
    slottedUserAllocCount st' = slottedUserAllocCount st ∧
    mmap63UserAllocCount st' = mmap63UserAllocCount st ∧
    (∀ gidLo, slottedUserAllocCountAfter st' gidLo = slottedUserAllocCountAfter st gidLo) ∧
    st'.groups.filter (fun x => decide (x.sc < 48)) =
      st.groups.filter (fun x => decide (x.sc < 48)) := by
  intro st'
  let g := st.groups[gPos]'hgPos
  let g' := mremapResizeGroup g newGroupAddr newPages allocId newReq off
  have hst' : st' = { st with groups := st.groups.set gPos g' } := by
    unfold st' mremapResizeState; rw [List.getElem?_eq_getElem hgPos]
  rw [hst']
  have hgw : GroupWf st g := inv_groups_wf hinv g (List.getElem_mem hgPos)
  have hlast0 : g.lastIdx = 0 := (hgw.2.2.2.2.2.2.2.2.2.1 hsc63).1
  have hsl_len1 : g.slots.length = 1 := by
    have hl := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
  have hg_slots : g.slots = [.userAlloc allocId oldReq oldOff] := by
    dsimp only [g] at hsl_len1 ⊢
    cases hs : (st.groups[gPos]'hgPos).slots with
    | nil => simp [hs] at hsl_len1
    | cons a rest =>
      have hr : rest = [] := by simp [hs] at hsl_len1; exact hsl_len1
      subst hr
      have ha : a = .userAlloc allocId oldReq oldOff := by simpa [hs] using hsl
      rw [ha]
  have hua_eq : g'.userAllocCount = (st.groups[gPos]'hgPos).userAllocCount := by
    change ([SlotStatus.userAlloc allocId newReq off].map slotUserAllocCount).sum =
      (g.slots.map slotUserAllocCount).sum
    rw [hg_slots]; rfl
  have haf_eq : g'.isAllFree = g.isAllFree := rfl
  have hg'_sc : g'.sc = MMAP_SC := hsc63
  have hmem_orig : ∀ x ∈ st.groups.set gPos g', x = g' ∨ x ∈ st.groups := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    by_cases hij : i = gPos
    · subst hij; left; simp
    · right; rw [List.getElem_set_ne (Ne.symm hij)]; exact List.getElem_mem (by simpa using hi)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro sc hsc
    rw [hp.usage_sum sc hsc, sum_filter_map_eq, sum_filter_map_eq]
    have h := map_set_sum_nat st.groups hgPos g' (fun x => if x.sc == sc then x.lastIdx + 1 else 0)
    have hf_eq : (if g'.sc == sc then g'.lastIdx + 1 else 0) =
        (if (st.groups[gPos]'hgPos).sc == sc then (st.groups[gPos]'hgPos).lastIdx + 1 else 0) := rfl
    rw [hf_eq] at h; dsimp only; omega
  · intro x hx hfx
    rcases hmem_orig x hx with rfl | hm
    · exfalso
      obtain ⟨_, _, _, m4, _⟩ := hp.all_free_ring g (List.getElem_mem hgPos) (haf_eq ▸ hfx)
      change g.sc < 39 at m4; rw [hsc63] at m4; unfold MMAP_SC at m4; omega
    · obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hp.all_free_ring x hm hfx
      refine ⟨m1, m2, m3, m4, m5, ?_⟩
      intro x2 hx2 hfx2 hsc2
      rcases hmem_orig x2 hx2 with rfl | hm2
      · exfalso; rw [hg'_sc] at hsc2; unfold MMAP_SC at hsc2; omega
      · exact m6 x2 hm2 hfx2 hsc2
  · intro x hx hmp0
    rcases hmem_orig x hx with rfl | hm
    · exfalso; dsimp [g', mremapResizeGroup] at hmp0; omega
    · exact hp.nested_sc_bound x hm hmp0
  · dsimp only; rw [List.length_set]; exact hp.meta_supply
  · intro x hx px hpx j hpar
    have hx0 : ∃ y ∈ st.groups, y.groupId = x.groupId ∧ y.parentSlot = x.parentSlot := by
      rcases hmem_orig x hx with rfl | hm
      · exact ⟨g, List.getElem_mem hgPos, rfl, rfl⟩
      · exact ⟨x, hm, rfl, rfl⟩
    have hp0 : ∃ py ∈ st.groups, py.groupId = px.groupId ∧ py.sc = px.sc := by
      rcases hmem_orig px hpx with rfl | hm
      · exact ⟨g, List.getElem_mem hgPos, rfl, rfl⟩
      · exact ⟨px, hm, rfl, rfl⟩
    obtain ⟨y, hy, ey, epy⟩ := hx0; obtain ⟨py, hpy, epy_id, epy_sc⟩ := hp0
    rw [← epy_id, ← ey, ← epy_sc]; exact hp.nested_gid_lt y hy py hpy j (epy_id ▸ epy.trans hpar)
  · unfold slottedUserAllocCount; dsimp only
    rw [filter_set_eq_of_false st.groups hgPos g' (fun x => decide (x.sc < 48))
      (by simp [hsc63, MMAP_SC]) (by simp [hg'_sc, MMAP_SC])]
  · unfold mmap63UserAllocCount; rw [sum_filter_map_eq, sum_filter_map_eq]
    have h := map_set_sum_nat st.groups hgPos g' (fun x => if x.sc == MMAP_SC then x.userAllocCount else 0)
    have hsc_eq : g'.sc = (st.groups[gPos]'hgPos).sc := rfl
    rw [show (if g'.sc == MMAP_SC then g'.userAllocCount else 0) =
      (if (st.groups[gPos]'hgPos).sc == MMAP_SC then (st.groups[gPos]'hgPos).userAllocCount else 0) by
      rw [hsc_eq, hua_eq]] at h; dsimp only; omega
  · intro gidLo; unfold slottedUserAllocCountAfter; dsimp only
    rw [filter_set_eq_of_false st.groups hgPos g' (fun x => decide (x.sc < 48 ∧ gidLo ≤ x.groupId))
      (by simp [hsc63, MMAP_SC]) (by simp [hg'_sc, MMAP_SC])]
  · exact filter_set_eq_of_false st.groups hgPos g' (fun x => decide (x.sc < 48))
      (by simp [hsc63, MMAP_SC]) (by simp [hg'_sc, MMAP_SC])

/-- `vacateSlotState` (converting `.userAlloc allocId req off` at `(gPos, idx)` to `.free (some hdr3)`)
    preserves `PoolStructInvWithInFlight`, `physBytes`, and decrements the corresponding user-alloc count. -/
theorem PoolStructInvWithInFlight_vacateSlot {st : MallocngState}
    {gPos idx allocId req off k : Nat} (hdr3 : BitVec 8 × BitVec 16)
    (hp : PoolStructInvWithInFlight st k)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off) :
    let g := st.groups[gPos]'hgPos
    let st' := vacateSlotState st gPos idx hdr3
    PoolStructInvWithInFlight st' k ∧
    (g.sc < 48 →
      slottedUserAllocCount st' + 1 = slottedUserAllocCount st ∧
      mmap63UserAllocCount st' = mmap63UserAllocCount st ∧
      ∀ gidLo, slottedUserAllocCountAfter st' gidLo + (if gidLo ≤ g.groupId then 1 else 0) =
        slottedUserAllocCountAfter st gidLo) ∧
    (g.sc = MMAP_SC →
      slottedUserAllocCount st' = slottedUserAllocCount st ∧
      mmap63UserAllocCount st' + 1 = mmap63UserAllocCount st ∧
      ∀ gidLo, slottedUserAllocCountAfter st' gidLo = slottedUserAllocCountAfter st gidLo) ∧
    st'.groups.map GroupDesc.physBytes = st.groups.map GroupDesc.physBytes := by
  intro g st'
  let g' : GroupDesc := { g with slots := g.slots.set idx (.free (some hdr3)) }
  have hst' : st' = { st with groups := st.groups.set gPos g' } := by
    unfold st' vacateSlotState; rw [List.getElem?_eq_getElem hgPos]
  rw [hst']
  have hua_dec : g'.userAllocCount + 1 = (st.groups[gPos]'hgPos).userAllocCount := by
    unfold GroupDesc.userAllocCount
    have hs := map_set_sum_nat g.slots hidx (.free (some hdr3)) slotUserAllocCount
    rw [hsl] at hs; dsimp only [g', g, slotUserAllocCount] at hs ⊢; omega
  have hmem_orig : ∀ x ∈ st.groups.set gPos g', x = g' ∨ x ∈ st.groups := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    by_cases hij : i = gPos
    · subst hij; left; simp
    · right; rw [List.getElem_set_ne (Ne.symm hij)]; exact List.getElem_mem (by simpa using hi)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro sc hsc; rw [hp.usage_sum sc hsc, sum_filter_map_eq, sum_filter_map_eq]
    have h := map_set_sum_nat st.groups hgPos g' (fun x => if x.sc == sc then x.lastIdx + 1 else 0)
    have hf_eq : (if g'.sc == sc then g'.lastIdx + 1 else 0) =
        (if (st.groups[gPos]'hgPos).sc == sc then (st.groups[gPos]'hgPos).lastIdx + 1 else 0) := rfl
    rw [hf_eq] at h; dsimp only; omega
  · intro x hx hfx
    have hex : ∃ y ∈ st.groups, y.groupId = x.groupId ∧ y.sc = x.sc ∧ y.lastIdx = x.lastIdx ∧
        y.mapPages = x.mapPages ∧ y.isAllFree = true := by
      rcases hmem_orig x hx with rfl | hm
      · exact ⟨g, List.getElem_mem hgPos, rfl, rfl, rfl, rfl, hfx⟩
      · exact ⟨x, hm, rfl, rfl, rfl, rfl, hfx⟩
    obtain ⟨y, hy, eid, esc, eli, emp, hfy⟩ := hex
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hp.all_free_ring y hy hfy
    refine ⟨emp ▸ m1, by rw [← esc, ← stride_eq_of_fields esc eli emp]; exact m2, esc ▸ m3, esc ▸ m4, eid ▸ esc ▸ m5, ?_⟩
    intro x2 hx2 hfx2 hsc2
    rcases hmem_orig x2 hx2 with rfl | hm2
    · rw [← eid]; exact m6 g (List.getElem_mem hgPos) hfx2 (hsc2.trans esc.symm)
    · rw [← eid]; exact m6 x2 hm2 hfx2 (hsc2.trans esc.symm)
  · intro x hx hmp0
    rcases hmem_orig x hx with rfl | hm
    · exact hp.nested_sc_bound g (List.getElem_mem hgPos) hmp0
    · exact hp.nested_sc_bound x hm hmp0
  · dsimp only; rw [List.length_set]; exact hp.meta_supply
  · intro x hx px hpx j hpar
    have hx0 : ∃ y ∈ st.groups, y.groupId = x.groupId ∧ y.parentSlot = x.parentSlot := by
      rcases hmem_orig x hx with rfl | hm
      · exact ⟨g, List.getElem_mem hgPos, rfl, rfl⟩
      · exact ⟨x, hm, rfl, rfl⟩
    have hp0 : ∃ py ∈ st.groups, py.groupId = px.groupId ∧ py.sc = px.sc := by
      rcases hmem_orig px hpx with rfl | hm
      · exact ⟨g, List.getElem_mem hgPos, rfl, rfl⟩
      · exact ⟨px, hm, rfl, rfl⟩
    obtain ⟨y, hy, ey, epy⟩ := hx0; obtain ⟨py, hpy, epy_id, epy_sc⟩ := hp0
    rw [← epy_id, ← ey, ← epy_sc]; exact hp.nested_gid_lt y hy py hpy j (epy_id ▸ epy.trans hpar)
  · intro hsc48
    have hsc_g : (st.groups[gPos]'hgPos).sc < 48 := hsc48
    have hsc_g' : g'.sc < 48 := hsc48
    refine ⟨?_, ?_, ?_⟩
    · unfold slottedUserAllocCount; dsimp only; rw [sum_filter_map_eq, sum_filter_map_eq]
      have h := map_set_sum_nat st.groups hgPos g' (fun x => if decide (x.sc < 48) then x.userAllocCount else 0)
      simp only [hsc_g, hsc_g', decide_true, ↓reduceIte] at h; omega
    · unfold mmap63UserAllocCount; dsimp only; rw [sum_filter_map_eq, sum_filter_map_eq]
      have h := map_set_sum_nat st.groups hgPos g' (fun x => if x.sc == MMAP_SC then x.userAllocCount else 0)
      have hne : ((st.groups[gPos]'hgPos).sc == MMAP_SC) = false :=
        beq_false_of_ne (by change (st.groups[gPos]'hgPos).sc ≠ 63; omega)
      have hne' : (g'.sc == MMAP_SC) = false := hne
      simp only [hne, hne', Bool.false_eq_true, ↓reduceIte] at h; omega
    · intro gidLo; unfold slottedUserAllocCountAfter; dsimp only; rw [sum_filter_map_eq, sum_filter_map_eq]
      have h := map_set_sum_nat st.groups hgPos g'
        (fun x => if decide (x.sc < 48 ∧ gidLo ≤ x.groupId) then x.userAllocCount else 0)
      by_cases hglo : gidLo ≤ g.groupId
      · have hs1 : gidLo ≤ (st.groups[gPos]'hgPos).groupId := hglo
        have hs2 : gidLo ≤ g'.groupId := hglo
        simp only [hsc_g, hsc_g', hglo, hs1, hs2, and_self, decide_true, ↓reduceIte] at h ⊢; omega
      · have hs1 : ¬ gidLo ≤ (st.groups[gPos]'hgPos).groupId := hglo
        have hs2 : ¬ gidLo ≤ g'.groupId := hglo
        simp only [hsc_g, hsc_g', hglo, hs1, hs2, and_false, decide_false, Bool.false_eq_true, ↓reduceIte] at h ⊢; omega
  · intro hsc63
    have hsc_g : (st.groups[gPos]'hgPos).sc = MMAP_SC := hsc63
    have hsc_g' : g'.sc = MMAP_SC := hsc63
    refine ⟨?_, ?_, ?_⟩
    · unfold slottedUserAllocCount; dsimp only
      rw [filter_set_eq_of_false st.groups hgPos g' (fun x => decide (x.sc < 48))
        (by simp [hsc_g, MMAP_SC]) (by simp [hsc_g', MMAP_SC])]
    · unfold mmap63UserAllocCount; dsimp only; rw [sum_filter_map_eq, sum_filter_map_eq]
      have h := map_set_sum_nat st.groups hgPos g' (fun x => if x.sc == MMAP_SC then x.userAllocCount else 0)
      simp only [hsc_g, hsc_g', beq_self_eq_true, ↓reduceIte] at h; omega
    · intro gidLo; unfold slottedUserAllocCountAfter; dsimp only
      rw [filter_set_eq_of_false st.groups hgPos g' (fun x => decide (x.sc < 48 ∧ gidLo ≤ x.groupId))
        (by simp [hsc_g, MMAP_SC]) (by simp [hsc_g', MMAP_SC])]
  · dsimp only; rw [List.map_set]
    have hpb : g'.physBytes = (st.groups.map GroupDesc.physBytes)[gPos]'(by simp [hgPos]) := by
      simp [g', g, GroupDesc.physBytes]
    rw [hpb, List.set_getElem_self]

theorem PoolStructInv_vacateSlot {st : MallocngState}
    {gPos idx allocId req off : Nat} (hdr3 : BitVec 8 × BitVec 16)
    (hp : PoolStructInv st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off) :
    let g := st.groups[gPos]'hgPos
    let st' := vacateSlotState st gPos idx hdr3
    PoolStructInv st' ∧
    (g.sc < 48 →
      slottedUserAllocCount st' + 1 = slottedUserAllocCount st ∧
      mmap63UserAllocCount st' = mmap63UserAllocCount st ∧
      ∀ gidLo, slottedUserAllocCountAfter st' gidLo + (if gidLo ≤ g.groupId then 1 else 0) =
        slottedUserAllocCountAfter st gidLo) ∧
    (g.sc = MMAP_SC →
      slottedUserAllocCount st' = slottedUserAllocCount st ∧
      mmap63UserAllocCount st' + 1 = mmap63UserAllocCount st ∧
      ∀ gidLo, slottedUserAllocCountAfter st' gidLo = slottedUserAllocCountAfter st gidLo) ∧
    st'.groups.map GroupDesc.physBytes = st.groups.map GroupDesc.physBytes := by
  have h := PoolStructInvWithInFlight_vacateSlot hdr3 (hp.toInFlight 0) hgPos hidx hsl
  exact ⟨PoolStructInvWithInFlight_zero_iff.mp h.1, h.2⟩

/-- Pure `freedMask` bit-set transition when freeing vacated slot `idx` of `st.groups[gPos]`
    while `st.groups[gPos]` is already in `activeRings`. -/
def freeSlotInGroupState (st : MallocngState) (gPos idx : Nat) : MallocngState :=
  match st.groups[gPos]? with
  | none => st
  | some g =>
      { st with groups := st.groups.set gPos { g with freedMask := g.freedMask ||| (1#32 <<< idx) } }

/-- Setting `freedMask` bit `idx` on a group that remains non-all-free preserves
    `PoolStructInvWithInFlight` and all user-allocation counts. -/
theorem PoolStructInvWithInFlight_freeSlotInGroup_notAllFree {st : MallocngState}
    {k gPos idx : Nat}
    (hp : PoolStructInvWithInFlight st k)
    (hgPos : gPos < st.groups.length)
    (hnot_all :
      ({ (st.groups[gPos]'hgPos) with
         freedMask := (st.groups[gPos]'hgPos).freedMask ||| (1#32 <<< idx) } : GroupDesc).isAllFree = false) :
    let st' := freeSlotInGroupState st gPos idx
    PoolStructInvWithInFlight st' k ∧
    slottedUserAllocCount st' = slottedUserAllocCount st ∧
    mmap63UserAllocCount st' = mmap63UserAllocCount st ∧
    (∀ gidLo, slottedUserAllocCountAfter st' gidLo = slottedUserAllocCountAfter st gidLo) ∧
    st'.groups.map GroupDesc.physBytes = st.groups.map GroupDesc.physBytes := by
  intro st'
  let g := st.groups[gPos]'hgPos
  let g' : GroupDesc := { g with freedMask := g.freedMask ||| (1#32 <<< idx) }
  have hst' : st' = { st with groups := st.groups.set gPos g' } := by
    dsimp only [st', freeSlotInGroupState]; rw [List.getElem?_eq_getElem hgPos]
  rw [hst']
  have hmem_orig : ∀ x ∈ st.groups.set gPos g', x = g' ∨ x ∈ st.groups := by
    intro x hx; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [List.length_set] at hi
    by_cases heq : i = gPos
    · subst heq; left; simp
    · right; rw [List.getElem_set_ne (Ne.symm heq)]; exact List.getElem_mem hi
  have hcnt_eq : ∀ p : GroupDesc → Bool, p g' = p g →
      (((st.groups.set gPos g').filter p).map GroupDesc.userAllocCount).sum =
      ((st.groups.filter p).map GroupDesc.userAllocCount).sum := by
    intro p hp_eq
    rw [sum_filter_map_eq, sum_filter_map_eq]
    have h := map_set_sum_nat st.groups hgPos g' (fun x => if p x then x.userAllocCount else 0)
    have hf_eq : (if p g' then g'.userAllocCount else 0) =
        (if p (st.groups[gPos]'hgPos) then (st.groups[gPos]'hgPos).userAllocCount else 0) := by
      rw [hp_eq]; rfl
    omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩,
    by unfold slottedUserAllocCount; exact hcnt_eq _ rfl,
    by unfold mmap63UserAllocCount; exact hcnt_eq _ rfl,
    fun gidLo => by unfold slottedUserAllocCountAfter; exact hcnt_eq _ rfl,
    ?_⟩
  · intro sc hsc; rw [hp.usage_sum sc hsc]; dsimp only
    rw [sum_filter_map_eq, sum_filter_map_eq]
    have h := map_set_sum_nat st.groups hgPos g' (fun x => if x.sc == sc then x.lastIdx + 1 else 0)
    have hf_eq : (if g'.sc == sc then g'.lastIdx + 1 else 0) =
        (if (st.groups[gPos]'hgPos).sc == sc then (st.groups[gPos]'hgPos).lastIdx + 1 else 0) := rfl
    omega
  · intro x hx hfree
    rcases hmem_orig x hx with rfl | hm
    · rw [hnot_all] at hfree; nomatch hfree
    · obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hp.all_free_ring x hm hfree
      refine ⟨m1, m2, m3, m4, m5, fun g2 hg2 hf2 hsc2 => ?_⟩
      rcases hmem_orig g2 hg2 with rfl | hm2
      · rw [hnot_all] at hf2; nomatch hf2
      · exact m6 g2 hm2 hf2 hsc2
  · intro x hx hmp0
    rcases hmem_orig x hx with rfl | hm
    · exact hp.nested_sc_bound g (List.getElem_mem hgPos) hmp0
    · exact hp.nested_sc_bound x hm hmp0
  · dsimp only; rw [List.length_set]; exact hp.meta_supply
  · intro x hx px hpx j hpar
    have hx0 : ∃ y ∈ st.groups, y.groupId = x.groupId ∧ y.parentSlot = x.parentSlot := by
      rcases hmem_orig x hx with rfl | hm
      · exact ⟨g, List.getElem_mem hgPos, rfl, rfl⟩
      · exact ⟨x, hm, rfl, rfl⟩
    have hp0 : ∃ py ∈ st.groups, py.groupId = px.groupId ∧ py.sc = px.sc := by
      rcases hmem_orig px hpx with rfl | hm
      · exact ⟨g, List.getElem_mem hgPos, rfl, rfl⟩
      · exact ⟨px, hm, rfl, rfl⟩
    obtain ⟨y, hy, ey, epy⟩ := hx0; obtain ⟨py, hpy, epy_id, epy_sc⟩ := hp0
    rw [← epy_id, ← ey, ← epy_sc]; exact hp.nested_gid_lt y hy py hpy j (epy_id ▸ epy.trans hpar)
  · dsimp only; rw [List.map_set]
    have hpb : g'.physBytes = (st.groups.map GroupDesc.physBytes)[gPos]'(by simp [hgPos]) := by
      simp [g', g, GroupDesc.physBytes]
    rw [hpb, List.set_getElem_self]

theorem PoolStructInv_freeSlotInGroup_notAllFree {st : MallocngState}
    {gPos idx : Nat}
    (hp : PoolStructInv st)
    (hgPos : gPos < st.groups.length)
    (hnot_all :
      ({ (st.groups[gPos]'hgPos) with
         freedMask := (st.groups[gPos]'hgPos).freedMask ||| (1#32 <<< idx) } : GroupDesc).isAllFree = false) :
    let st' := freeSlotInGroupState st gPos idx
    PoolStructInv st' ∧
    slottedUserAllocCount st' = slottedUserAllocCount st ∧
    mmap63UserAllocCount st' = mmap63UserAllocCount st ∧
    (∀ gidLo, slottedUserAllocCountAfter st' gidLo = slottedUserAllocCountAfter st gidLo) ∧
    st'.groups.map GroupDesc.physBytes = st.groups.map GroupDesc.physBytes := by
  have h := PoolStructInvWithInFlight_freeSlotInGroup_notAllFree (hp.toInFlight 0) hgPos hnot_all
  exact ⟨PoolStructInvWithInFlight_zero_iff.mp h.1, h.2⟩

/-- `okay_to_free` singleton retention (`0 < g.mapPages`, `sizeClassStride g.sc ≤ g.stride`, `7 ≤ g.sc < 39`,
    `st.activeRings[g.sc]? = some [g.groupId]`): setting `freedMask` bit `idx` preserves
    `PoolStructInvWithInFlight` even when `g` becomes all-free. -/
theorem PoolStructInvWithInFlight_freeSlotInGroup_singletonRetain {st : MallocngState}
    {k gPos idx : Nat}
    (hp : PoolStructInvWithInFlight st k)
    (hgPos : gPos < st.groups.length)
    (hmp : 0 < (st.groups[gPos]'hgPos).mapPages)
    (hstride : sizeClassStride (st.groups[gPos]'hgPos).sc ≤ (st.groups[gPos]'hgPos).stride)
    (hsc7 : 7 ≤ (st.groups[gPos]'hgPos).sc)
    (hsc39 : (st.groups[gPos]'hgPos).sc < 39)
    (hring : st.activeRings[(st.groups[gPos]'hgPos).sc]? = some [(st.groups[gPos]'hgPos).groupId]) :
    let st' := freeSlotInGroupState st gPos idx
    PoolStructInvWithInFlight st' k ∧
    slottedUserAllocCount st' = slottedUserAllocCount st ∧
    mmap63UserAllocCount st' = mmap63UserAllocCount st ∧
    (∀ gidLo, slottedUserAllocCountAfter st' gidLo = slottedUserAllocCountAfter st gidLo) ∧
    st'.groups.map GroupDesc.physBytes = st.groups.map GroupDesc.physBytes := by
  intro st'
  let g := st.groups[gPos]'hgPos
  let g' : GroupDesc := { g with freedMask := g.freedMask ||| (1#32 <<< idx) }
  have hst' : st' = { st with groups := st.groups.set gPos g' } := by
    dsimp only [st', freeSlotInGroupState]; rw [List.getElem?_eq_getElem hgPos]
  rw [hst']
  have hgetD_ring : st.activeRings.getD g.sc [] = [g.groupId] := by
    rw [List.getD_eq_getElem?_getD, hring]; rfl
  have hmem_orig : ∀ x ∈ st.groups.set gPos g', x = g' ∨ x ∈ st.groups := by
    intro x hx; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [List.length_set] at hi
    by_cases heq : i = gPos
    · subst heq; left; simp
    · right; rw [List.getElem_set_ne (Ne.symm heq)]; exact List.getElem_mem hi
  have hcnt_eq : ∀ p : GroupDesc → Bool, p g' = p g →
      (((st.groups.set gPos g').filter p).map GroupDesc.userAllocCount).sum =
      ((st.groups.filter p).map GroupDesc.userAllocCount).sum := by
    intro p hp_eq; rw [sum_filter_map_eq, sum_filter_map_eq]
    have h := map_set_sum_nat st.groups hgPos g' (fun x => if p x then x.userAllocCount else 0)
    have hf_eq : (if p g' then g'.userAllocCount else 0) =
        (if p (st.groups[gPos]'hgPos) then (st.groups[gPos]'hgPos).userAllocCount else 0) := by
      rw [hp_eq]; rfl
    omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩,
    by unfold slottedUserAllocCount; exact hcnt_eq _ rfl,
    by unfold mmap63UserAllocCount; exact hcnt_eq _ rfl,
    fun gidLo => by unfold slottedUserAllocCountAfter; exact hcnt_eq _ rfl,
    ?_⟩
  · intro sc hsc; rw [hp.usage_sum sc hsc]; dsimp only
    rw [sum_filter_map_eq, sum_filter_map_eq]
    have h := map_set_sum_nat st.groups hgPos g' (fun x => if x.sc == sc then x.lastIdx + 1 else 0)
    have hf_eq : (if g'.sc == sc then g'.lastIdx + 1 else 0) =
        (if (st.groups[gPos]'hgPos).sc == sc then (st.groups[gPos]'hgPos).lastIdx + 1 else 0) := rfl
    omega
  · intro x hx hfree
    have huniq_g : ∀ y ∈ st.groups.set gPos g', y.isAllFree = true → y.sc = g.sc → y.groupId = g.groupId := by
      intro y hy hfy hscy
      rcases hmem_orig y hy with rfl | hmy
      · rfl
      · have hmem_r := (hp.all_free_ring y hmy hfy).2.2.2.2.1
        rw [hscy, hgetD_ring, List.mem_singleton] at hmem_r
        exact hmem_r
    rcases hmem_orig x hx with rfl | hm
    · refine ⟨hmp, hstride, hsc7, hsc39, ?_, fun g2 hg2 hf2 hsc2 => huniq_g g2 hg2 hf2 hsc2⟩
      dsimp only [g']; rw [hgetD_ring]; exact List.mem_singleton.mpr rfl
    · obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hp.all_free_ring x hm hfree
      refine ⟨m1, m2, m3, m4, m5, fun g2 hg2 hf2 hsc2 => ?_⟩
      rcases hmem_orig g2 hg2 with rfl | hm2
      ·exact (huniq_g x hx hfree hsc2.symm).symm
      · exact m6 g2 hm2 hf2 hsc2
  · intro x hx hmp0
    rcases hmem_orig x hx with rfl | hm
    · exact hp.nested_sc_bound g (List.getElem_mem hgPos) hmp0
    · exact hp.nested_sc_bound x hm hmp0
  · dsimp only; rw [List.length_set]; exact hp.meta_supply
  · intro x hx px hpx j hpar
    have hx0 : ∃ y ∈ st.groups, y.groupId = x.groupId ∧ y.parentSlot = x.parentSlot := by
      rcases hmem_orig x hx with rfl | hm
      · exact ⟨g, List.getElem_mem hgPos, rfl, rfl⟩
      · exact ⟨x, hm, rfl, rfl⟩
    have hp0 : ∃ py ∈ st.groups, py.groupId = px.groupId ∧ py.sc = px.sc := by
      rcases hmem_orig px hpx with rfl | hm
      · exact ⟨g, List.getElem_mem hgPos, rfl, rfl⟩
      · exact ⟨px, hm, rfl, rfl⟩
    obtain ⟨y, hy, ey, epy⟩ := hx0; obtain ⟨py, hpy, epy_id, epy_sc⟩ := hp0
    rw [← epy_id, ← ey, ← epy_sc]; exact hp.nested_gid_lt y hy py hpy j (epy_id ▸ epy.trans hpar)
  · dsimp only; rw [List.map_set]
    have hpb : g'.physBytes = (st.groups.map GroupDesc.physBytes)[gPos]'(by simp [hgPos]) := by
      simp [g', g, GroupDesc.physBytes]
    rw [hpb, List.set_getElem_self]

theorem PoolStructInv_freeSlotInGroup_singletonRetain {st : MallocngState}
    {gPos idx : Nat}
    (hp : PoolStructInv st)
    (hgPos : gPos < st.groups.length)
    (hmp : 0 < (st.groups[gPos]'hgPos).mapPages)
    (hstride : sizeClassStride (st.groups[gPos]'hgPos).sc ≤ (st.groups[gPos]'hgPos).stride)
    (hsc7 : 7 ≤ (st.groups[gPos]'hgPos).sc)
    (hsc39 : (st.groups[gPos]'hgPos).sc < 39)
    (hring : st.activeRings[(st.groups[gPos]'hgPos).sc]? = some [(st.groups[gPos]'hgPos).groupId]) :
    let st' := freeSlotInGroupState st gPos idx
    PoolStructInv st' ∧
    slottedUserAllocCount st' = slottedUserAllocCount st ∧
    mmap63UserAllocCount st' = mmap63UserAllocCount st ∧
    (∀ gidLo, slottedUserAllocCountAfter st' gidLo = slottedUserAllocCountAfter st gidLo) ∧
    st'.groups.map GroupDesc.physBytes = st.groups.map GroupDesc.physBytes := by
  have h := PoolStructInvWithInFlight_freeSlotInGroup_singletonRetain (idx := idx)
    (hp.toInFlight 0) hgPos hmp hstride hsc7 hsc39 hring
  exact ⟨PoolStructInvWithInFlight_zero_iff.mp h.1, h.2⟩

/-- Per-group update when appending an unqueued vacated group `gidNew` to `ring'` (`= ring ++ [gidNew]`). -/
def enqueueFreedGroupMap (gidNew idx : Nat) (ring' : List Nat) (ringAddrs' : List (BitVec 64))
    (x : GroupDesc) : GroupDesc :=
  if x.groupId == gidNew then
    { x with
      prevMeta := ringPrev ringAddrs' (ring'.length - 1)
      nextMeta := ringNext ringAddrs' (ring'.length - 1)
      freedMask := 1#32 <<< idx }
  else
    match ring'.idxOf? x.groupId with
    | some j => { x with prevMeta := ringPrev ringAddrs' j, nextMeta := ringNext ringAddrs' j }
    | none => x

/-- Appending an unqueued vacated group `st.groups[gPos]` to `activeRings[g.sc]` with `freedMask := 1 <<< idx`. -/
def enqueueFreedGroupState (st : MallocngState) (gPos idx : Nat) : MallocngState :=
  match st.groups[gPos]? with
  | none => st
  | some g =>
      let ring := st.activeRings.getD g.sc []
      let ring' := ring ++ [g.groupId]
      let ringAddrs' := ring'.map fun gid =>
        match st.groups.find? (fun x => x.groupId == gid) with
        | some x => x.metaAddr
        | none => 0#64
      { st with
        groups := st.groups.map (enqueueFreedGroupMap g.groupId idx ring' ringAddrs')
        activeRings := st.activeRings.set g.sc ring' }

private theorem enqueueFreedGroupMap_fields (gidNew idx : Nat) (ring' : List Nat)
    (ringAddrs' : List (BitVec 64)) (x : GroupDesc) :
    (enqueueFreedGroupMap gidNew idx ring' ringAddrs' x).groupId = x.groupId ∧
    (enqueueFreedGroupMap gidNew idx ring' ringAddrs' x).sc = x.sc ∧
    (enqueueFreedGroupMap gidNew idx ring' ringAddrs' x).lastIdx = x.lastIdx ∧
    (enqueueFreedGroupMap gidNew idx ring' ringAddrs' x).mapPages = x.mapPages ∧
    (enqueueFreedGroupMap gidNew idx ring' ringAddrs' x).availMask = x.availMask ∧
    (enqueueFreedGroupMap gidNew idx ring' ringAddrs' x).parentSlot = x.parentSlot ∧
    (enqueueFreedGroupMap gidNew idx ring' ringAddrs' x).slots = x.slots ∧
    (enqueueFreedGroupMap gidNew idx ring' ringAddrs' x).userAllocCount = x.userAllocCount ∧
    (enqueueFreedGroupMap gidNew idx ring' ringAddrs' x).physBytes = x.physBytes ∧
    (x.groupId ≠ gidNew →
      (enqueueFreedGroupMap gidNew idx ring' ringAddrs' x).isAllFree = x.isAllFree) := by
  unfold enqueueFreedGroupMap GroupDesc.isAllFree GroupDesc.userAllocCount GroupDesc.physBytes
  split
  · rename_i heq
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun hne => False.elim (hne (beq_iff_eq.mp heq))⟩
  · cases ring'.idxOf? x.groupId <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-- Enqueuing an unqueued non-all-free vacated group preserves `PoolStructInvWithInFlight`
    and all user-allocation counts. -/
theorem PoolStructInvWithInFlight_enqueueFreedGroup {st : MallocngState}
    {k gPos idx : Nat}
    (hp : PoolStructInvWithInFlight st k)
    (hnd : (st.groups.map GroupDesc.groupId).Nodup)
    (hgPos : gPos < st.groups.length)
    (hsc_len : (st.groups[gPos]'hgPos).sc < st.activeRings.length)
    (hnot_all : (((1#32 <<< idx) ||| (st.groups[gPos]'hgPos).availMask) ==
      fullSlotMask32 (st.groups[gPos]'hgPos).lastIdx) = false) :
    let st' := enqueueFreedGroupState st gPos idx
    PoolStructInvWithInFlight st' k ∧
    slottedUserAllocCount st' = slottedUserAllocCount st ∧
    mmap63UserAllocCount st' = mmap63UserAllocCount st ∧
    (∀ gidLo, slottedUserAllocCountAfter st' gidLo = slottedUserAllocCountAfter st gidLo) ∧
    st'.groups.map GroupDesc.physBytes = st.groups.map GroupDesc.physBytes := by
  intro st'
  let g := st.groups[gPos]'hgPos
  let ring := st.activeRings.getD g.sc []
  let ring' := ring ++ [g.groupId]
  let ringAddrs' := ring'.map fun gid =>
    match st.groups.find? (fun x => x.groupId == gid) with
    | some x => x.metaAddr | none => 0#64
  let upd := enqueueFreedGroupMap g.groupId idx ring' ringAddrs'
  have hst' : st' = { st with groups := st.groups.map upd, activeRings := st.activeRings.set g.sc ring' } := by
    dsimp only [st', enqueueFreedGroupState]; rw [List.getElem?_eq_getElem hgPos]
  rw [hst']
  have hf : ∀ x,
      (upd x).groupId = x.groupId ∧ (upd x).sc = x.sc ∧ (upd x).lastIdx = x.lastIdx ∧
      (upd x).mapPages = x.mapPages ∧ (upd x).availMask = x.availMask ∧
      (upd x).parentSlot = x.parentSlot ∧ (upd x).slots = x.slots ∧
      (upd x).userAllocCount = x.userAllocCount ∧ (upd x).physBytes = x.physBytes ∧
      (x.groupId ≠ g.groupId → (upd x).isAllFree = x.isAllFree) :=
    enqueueFreedGroupMap_fields g.groupId idx ring' ringAddrs'
  have hnot_upd_free : ∀ x ∈ st.groups, (upd x).isAllFree = true → x.groupId ≠ g.groupId ∧ x.isAllFree = true := by
    intro x hx huf
    by_cases heq : x.groupId = g.groupId
    · exfalso
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      have hjg : j = gPos := nodup_getElem_inj hnd (by simpa using hj) (by simpa using hgPos) (by simpa using heq)
      subst hjg
      have huf' : (((1#32 <<< idx) ||| g.availMask) == fullSlotMask32 g.lastIdx) = true := by
        simpa [upd, enqueueFreedGroupMap, g, GroupDesc.isAllFree] using huf
      rw [hnot_all] at huf'; nomatch huf'
    · exact ⟨heq, (hf x).2.2.2.2.2.2.2.2.2 heq ▸ huf⟩
  have hmap_sum : ∀ (p : GroupDesc → Bool) (w : GroupDesc → Nat),
      (∀ x, p (upd x) = p x ∧ w (upd x) = w x) →
      (((st.groups.map upd).filter p).map w).sum = ((st.groups.filter p).map w).sum := by
    intro p w hpw
    rw [List.filter_map, List.map_map]
    have hfp : p ∘ upd = p := funext fun x => (hpw x).1
    have hfw : w ∘ upd = w := funext fun x => (hpw x).2
    rw [hfp, hfw]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩,
    by unfold slottedUserAllocCount; exact hmap_sum _ _ fun x =>
        ⟨congrArg (fun n => decide (n < 48)) (hf x).2.1, (hf x).2.2.2.2.2.2.2.1⟩,
    by unfold mmap63UserAllocCount; exact hmap_sum _ _ fun x =>
        ⟨congrArg (· == MMAP_SC) (hf x).2.1, (hf x).2.2.2.2.2.2.2.1⟩,
    fun gidLo => by unfold slottedUserAllocCountAfter; exact hmap_sum _ _ fun x =>
        ⟨by change decide ((upd x).sc < 48 ∧ gidLo ≤ (upd x).groupId) =
              decide (x.sc < 48 ∧ gidLo ≤ x.groupId)
            rw [(hf x).2.1, (hf x).1], (hf x).2.2.2.2.2.2.2.1⟩,
    by dsimp only; rw [List.map_map]
       exact congrArg (fun f => List.map f st.groups)
         (funext fun x => (hf x).2.2.2.2.2.2.2.2.1)⟩
  · intro sc hsc; rw [hp.usage_sum sc hsc]; dsimp only
    exact (hmap_sum _ _ fun x =>
      ⟨congrArg (· == sc) (hf x).2.1, congrArg (· + 1) (hf x).2.2.1⟩).symm
  · intro y hy hfree
    rw [List.mem_map] at hy; obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨_, hx_free⟩ := hnot_upd_free x hx hfree
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hp.all_free_ring x hx hx_free
    rw [stride_eq_of_fields (hf x).2.1 (hf x).2.2.1 (hf x).2.2.2.1, (hf x).1, (hf x).2.1, (hf x).2.2.2.1]
    refine ⟨m1, m2, m3, m4, ?_, ?_⟩
    · dsimp only; rw [List.getD_eq_getElem?_getD]
      by_cases hsc_eq : g.sc = x.sc
      · rw [← hsc_eq, List.getElem?_set_self hsc_len, Option.getD_some]
        dsimp only [ring', ring]
        rw [hsc_eq]
        exact List.mem_append_left [g.groupId] m5
      · rw [List.getElem?_set_ne hsc_eq, ← List.getD_eq_getElem?_getD]; exact m5
    · intro g2 hg2 hf2 hsc2
      rw [List.mem_map] at hg2; obtain ⟨x2, hx2, rfl⟩ := hg2
      obtain ⟨_, hx2_free⟩ := hnot_upd_free x2 hx2 hf2
      rw [(hf x2).1]; exact m6 x2 hx2 hx2_free ((hf x2).2.1.symm.trans hsc2)
  · intro y hy hmp0
    rw [List.mem_map] at hy; obtain ⟨x, hx, rfl⟩ := hy
    rw [(hf x).2.1, (hf x).2.2.1]
    exact hp.nested_sc_bound x hx ((hf x).2.2.2.1 ▸ hmp0)
  · dsimp only; rw [List.length_map]; exact hp.meta_supply
  · intro y hy py hpy j hpar
    rw [List.mem_map] at hy hpy
    obtain ⟨x, hx, rfl⟩ := hy; obtain ⟨px, hpx, rfl⟩ := hpy
    rw [(hf px).1, (hf x).1, (hf px).2.1]
    exact hp.nested_gid_lt x hx px hpx j ((hf px).1 ▸ ((hf x).2.2.2.2.2.1.symm.trans hpar))

theorem PoolStructInv_enqueueFreedGroup {st : MallocngState}
    {gPos idx : Nat}
    (hp : PoolStructInv st)
    (hnd : (st.groups.map GroupDesc.groupId).Nodup)
    (hgPos : gPos < st.groups.length)
    (hsc_len : (st.groups[gPos]'hgPos).sc < st.activeRings.length)
    (hnot_all : (((1#32 <<< idx) ||| (st.groups[gPos]'hgPos).availMask) ==
      fullSlotMask32 (st.groups[gPos]'hgPos).lastIdx) = false) :
    let st' := enqueueFreedGroupState st gPos idx
    PoolStructInv st' ∧
    slottedUserAllocCount st' = slottedUserAllocCount st ∧
    mmap63UserAllocCount st' = mmap63UserAllocCount st ∧
    (∀ gidLo, slottedUserAllocCountAfter st' gidLo = slottedUserAllocCountAfter st gidLo) ∧
    st'.groups.map GroupDesc.physBytes = st.groups.map GroupDesc.physBytes := by
  have h := PoolStructInvWithInFlight_enqueueFreedGroup (hp.toInFlight 0) hnd hgPos hsc_len hnot_all
  exact ⟨PoolStructInvWithInFlight_zero_iff.mp h.1, h.2⟩

/-- Returning an unlinked group's `meta` slot `m` to `freeMetaRing` (`free_meta`). -/
def returnFreeMetaState (st : MallocngState) (m : BitVec 64) : MallocngState :=
  { st with freeMetaRing := st.freeMetaRing ++ [m] }

theorem PoolStructInvWithInFlight_returnFreeMeta {st : MallocngState} {k : Nat} (m : BitVec 64)
    (hp : PoolStructInvWithInFlight st (k + 1)) :
    let st' := returnFreeMetaState st m
    PoolStructInvWithInFlight st' k ∧
    slottedUserAllocCount st' = slottedUserAllocCount st ∧
    mmap63UserAllocCount st' = mmap63UserAllocCount st ∧
    (∀ gidLo, slottedUserAllocCountAfter st' gidLo = slottedUserAllocCountAfter st gidLo) ∧
    st'.groups = st.groups := by
  dsimp only [returnFreeMetaState]
  refine ⟨⟨hp.usage_sum, hp.all_free_ring, hp.nested_sc_bound, ?_, hp.nested_gid_lt⟩,
    rfl, rfl, fun _ => rfl, rfl⟩
  dsimp only; rw [List.length_append, List.length_singleton]
  have hm := hp.meta_supply; omega

theorem PoolStructInv_returnFreeMeta {st : MallocngState} (m : BitVec 64)
    (hp : PoolStructInvWithInFlight st 1) :
    PoolStructInv (returnFreeMetaState st m) :=
  PoolStructInvWithInFlight_zero_iff.mp (PoolStructInvWithInFlight_returnFreeMeta m hp).1

/-- No-underflow helper for `usage_by_class[sc] -= cnt'` when unlinking a slotted group. -/
theorem usage_sub_toNat_eq {u : List (BitVec 64)} {sc cnt' : Nat}
    (hle : cnt' ≤ (u.getD sc 0#64).toNat) :
    (u.getD sc 0#64 - BitVec.ofNat 64 cnt').toNat = (u.getD sc 0#64).toNat - cnt' := by
  have hlt : cnt' < 2 ^ 64 := Nat.lt_of_le_of_lt hle (u.getD sc 0#64).isLt
  rw [BitVec.toNat_sub_of_le]
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  · rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hle

private theorem eraseGroup_poolStructInv_core {st1 : MallocngState}
    {k gPos : Nat} {optRIdx : Option Nat} {usage' : List (BitVec 64)}
    (upd : GroupDesc → GroupDesc)
    (hp1 : PoolStructInvWithInFlight st1 k)
    (hnd1 : (st1.groups.map GroupDesc.groupId).Nodup)
    (hgPos : gPos < st1.groups.length)
    (hua0 : (st1.groups[gPos]'hgPos).userAllocCount = 0)
    (hupd : ∀ x,
      (upd x).groupId = x.groupId ∧ (upd x).sc = x.sc ∧ (upd x).lastIdx = x.lastIdx ∧
      (upd x).mapPages = x.mapPages ∧ (upd x).parentSlot = x.parentSlot ∧
      (upd x).isAllFree = x.isAllFree ∧ (upd x).userAllocCount = x.userAllocCount ∧
      (upd x).physBytes = x.physBytes)
    (hopt : match optRIdx with
      | none => True
      | some rIdx =>
          let g := st1.groups[gPos]'hgPos
          g.sc < st1.activeRings.length ∧
          ∃ hrIdx : rIdx < (st1.activeRings.getD g.sc []).length,
            (st1.activeRings.getD g.sc [])[rIdx]'hrIdx = g.groupId)
    (husage :
      let g := st1.groups[gPos]'hgPos
      (g.sc < 48 ∧ g.sc < st1.usageByClass.length ∧
        usage' = st1.usageByClass.set g.sc
          (st1.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1))) ∨
      (g.sc = MMAP_SC ∧ usage' = st1.usageByClass)) :
    let g := st1.groups[gPos]'hgPos
    let activeRings' := match optRIdx with
      | none => st1.activeRings
      | some rIdx =>
          let ring := st1.activeRings.getD g.sc []
          st1.activeRings.set g.sc (ring.take rIdx ++ ring.drop (rIdx + 1))
    let st' : MallocngState :=
      { st1 with
        usageByClass := usage'
        groups := (st1.groups.take gPos ++ st1.groups.drop (gPos + 1)).map upd
        activeRings := activeRings' }
    PoolStructInvWithInFlight st' (k + 1) ∧
    slottedUserAllocCount st' = slottedUserAllocCount st1 ∧
    mmap63UserAllocCount st' = mmap63UserAllocCount st1 ∧
    (∀ gidLo, slottedUserAllocCountAfter st' gidLo = slottedUserAllocCountAfter st1 gidLo) ∧
    (st'.groups.map GroupDesc.physBytes).sum + g.physBytes =
      (st1.groups.map GroupDesc.physBytes).sum := by
  intro g activeRings' st'
  have hmap_sum : ∀ (p : GroupDesc → Bool) (w : GroupDesc → Nat),
      (∀ x, p (upd x) = p x ∧ w (upd x) = w x) →
      ((((st1.groups.take gPos ++ st1.groups.drop (gPos + 1)).map upd).filter p).map w).sum =
        (((st1.groups.take gPos ++ st1.groups.drop (gPos + 1)).filter p).map w).sum := by
    intro p w hpw; rw [List.filter_map, List.map_map]
    rw [show p ∘ upd = p from funext fun x => (hpw x).1,
        show w ∘ upd = w from funext fun x => (hpw x).2]
  have hcnt_preserve : ∀ (p : GroupDesc → Bool),
      (∀ x, p (upd x) = p x) →
      (((st'.groups).filter p).map GroupDesc.userAllocCount).sum =
        ((st1.groups.filter p).map GroupDesc.userAllocCount).sum := by
    intro p hp_u
    dsimp only [st']; rw [hmap_sum _ _ fun x => ⟨hp_u x, (hupd x).2.2.2.2.2.2.1⟩]
    rw [sum_filter_map_eq, sum_filter_map_eq]
    have h := map_eraseIdx_sum_nat st1.groups hgPos (fun x => if p x then x.userAllocCount else 0)
    have hz : (if p (st1.groups[gPos]'hgPos) then (st1.groups[gPos]'hgPos).userAllocCount else 0) = 0 := by
      rw [hua0]; split <;> rfl
    omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩,
    by unfold slottedUserAllocCount; exact hcnt_preserve _ fun x => congrArg (fun n => decide (n < 48)) (hupd x).2.1,
    by unfold mmap63UserAllocCount; exact hcnt_preserve _ fun x => congrArg (· == MMAP_SC) (hupd x).2.1,
    fun gidLo => by
      unfold slottedUserAllocCountAfter
      exact hcnt_preserve _ fun x => by
        change decide ((upd x).sc < 48 ∧ gidLo ≤ (upd x).groupId) = decide (x.sc < 48 ∧ gidLo ≤ x.groupId)
        rw [(hupd x).2.1, (hupd x).1],
    ?_⟩
  · intro sc hsc
    dsimp only [st']
    rw [hmap_sum _ _ fun x => ⟨congrArg (· == sc) (hupd x).2.1, congrArg (· + 1) (hupd x).2.2.1⟩]
    rw [sum_filter_map_eq]
    have hsum_er := map_eraseIdx_sum_nat st1.groups hgPos (fun x => if x.sc == sc then x.lastIdx + 1 else 0)
    have hold := hp1.usage_sum sc hsc
    rw [sum_filter_map_eq] at hold
    rcases husage with ⟨hsc48, hsc_ulen, rfl⟩ | ⟨hsc63, rfl⟩
    · rw [List.getD_eq_getElem?_getD]
      by_cases heq : g.sc = sc
      · subst heq
        rw [List.getElem?_set_self hsc_ulen, Option.getD_some]
        have hf_g : (if (st1.groups[gPos]'hgPos).sc == g.sc then (st1.groups[gPos]'hgPos).lastIdx + 1 else 0) =
            g.lastIdx + 1 := by simp [g]
        dsimp only [g] at hsc_ulen hold hsum_er hf_g ⊢
        rw [usage_sub_toNat_eq (by omega)]
        change (st1.usageByClass.getD (st1.groups[gPos]'hgPos).sc 0#64).toNat -
          ((st1.groups[gPos]'hgPos).lastIdx + 1) = _
        omega
      · rw [List.getElem?_set_ne heq, ← List.getD_eq_getElem?_getD]
        have hf_g : (if (st1.groups[gPos]'hgPos).sc == sc then (st1.groups[gPos]'hgPos).lastIdx + 1 else 0) = 0 := by
          simp [beq_false_of_ne heq, g]
        omega
    · have hf_g : (if (st1.groups[gPos]'hgPos).sc == sc then (st1.groups[gPos]'hgPos).lastIdx + 1 else 0) = 0 := by
        have hne : ((st1.groups[gPos]'hgPos).sc == sc) = false :=
          beq_false_of_ne (by change g.sc ≠ sc; rw [hsc63, MMAP_SC]; omega)
        simp [hne]
      omega
  · intro y hy hfree
    dsimp only [st'] at hy; rw [List.mem_map] at hy
    obtain ⟨x0, hx_er, rfl⟩ := hy
    obtain ⟨i, hi, hne_i, rfl⟩ := (mem_eraseIdx_iff_getElem st1.groups hgPos x0).mp hx_er
    let x := st1.groups[i]'hi
    have hx_mem : x ∈ st1.groups := List.getElem_mem hi
    have hx_gid_ne : x.groupId ≠ g.groupId := fun heq =>
      hne_i (nodup_getElem_inj hnd1 (by simpa using hi) (by simpa using hgPos) (by simpa using heq))
    have hx_free : x.isAllFree = true := (hupd x).2.2.2.2.2.1 ▸ hfree
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hp1.all_free_ring x hx_mem hx_free
    rw [stride_eq_of_fields (hupd x).2.1 (hupd x).2.2.1 (hupd x).2.2.2.1, (hupd x).1, (hupd x).2.1, (hupd x).2.2.2.1]
    refine ⟨m1, m2, m3, m4, ?_, ?_⟩
    · dsimp only [st', activeRings']
      cases optRIdx with
      | none => exact m5
      | some rIdx =>
        obtain ⟨hsc_len, hrIdx, hring_r⟩ := hopt
        dsimp only
        rw [List.getD_eq_getElem?_getD]
        by_cases hsc_eq : g.sc = x.sc
        · rw [← hsc_eq, List.getElem?_set_self hsc_len, Option.getD_some]
          have hm5' : x.groupId ∈ st1.activeRings.getD g.sc [] := hsc_eq ▸ m5
          obtain ⟨j, hj, hring_j⟩ := List.getElem_of_mem hm5'
          have hj_ne : j ≠ rIdx := by
            intro hjeq; subst hjeq; exact hx_gid_ne (hring_j.symm.trans hring_r)
          exact (mem_eraseIdx_iff_getElem _ hrIdx x.groupId).mpr ⟨j, hj, hj_ne, hring_j⟩
        · rw [List.getElem?_set_ne hsc_eq, ← List.getD_eq_getElem?_getD]; exact m5
    · intro g2 hg2 hf2 hsc2
      dsimp only [st'] at hg2; rw [List.mem_map] at hg2
      obtain ⟨x2, hx2_er, rfl⟩ := hg2
      obtain ⟨i2, hi2, _, rfl⟩ := (mem_eraseIdx_iff_getElem st1.groups hgPos x2).mp hx2_er
      rw [(hupd (st1.groups[i2]'hi2)).1]
      exact m6 (st1.groups[i2]'hi2) (List.getElem_mem hi2)
        ((hupd (st1.groups[i2]'hi2)).2.2.2.2.2.1 ▸ hf2)
        ((hupd (st1.groups[i2]'hi2)).2.1.symm.trans hsc2)
  · intro y hy hmp0
    dsimp only [st'] at hy; rw [List.mem_map] at hy
    obtain ⟨x0, hx_er, rfl⟩ := hy
    obtain ⟨i, hi, _, rfl⟩ := (mem_eraseIdx_iff_getElem st1.groups hgPos x0).mp hx_er
    rw [(hupd (st1.groups[i]'hi)).2.1, (hupd (st1.groups[i]'hi)).2.2.1]
    exact hp1.nested_sc_bound (st1.groups[i]'hi) (List.getElem_mem hi)
      ((hupd (st1.groups[i]'hi)).2.2.2.1 ▸ hmp0)
  · dsimp only [st']
    rw [← List.eraseIdx_eq_take_drop_succ, List.length_map, List.length_eraseIdx_of_lt hgPos]
    have hm := hp1.meta_supply; omega
  · intro y hy py hpy j hpar
    dsimp only [st'] at hy hpy; rw [List.mem_map] at hy hpy
    obtain ⟨x0, hx_er, rfl⟩ := hy; obtain ⟨px0, hpx_er, rfl⟩ := hpy
    obtain ⟨i, hi, _, rfl⟩ := (mem_eraseIdx_iff_getElem st1.groups hgPos x0).mp hx_er
    obtain ⟨pi, hpi, _, rfl⟩ := (mem_eraseIdx_iff_getElem st1.groups hgPos px0).mp hpx_er
    rw [(hupd (st1.groups[pi]'hpi)).1, (hupd (st1.groups[i]'hi)).1, (hupd (st1.groups[pi]'hpi)).2.1]
    exact hp1.nested_gid_lt (st1.groups[i]'hi) (List.getElem_mem hi)
      (st1.groups[pi]'hpi) (List.getElem_mem hpi) j
      ((hupd (st1.groups[pi]'hpi)).1 ▸ ((hupd (st1.groups[i]'hi)).2.2.2.2.1.symm.trans hpar))
  · dsimp only [st']
    rw [List.map_map,
        show GroupDesc.physBytes ∘ upd = GroupDesc.physBytes from funext fun x => (hupd x).2.2.2.2.2.2.2]
    exact map_eraseIdx_sum_nat st1.groups hgPos GroupDesc.physBytes

/-- Unlink (if queued) and erase an `mmap`-backed group at `gPos` (`nontrivial_free` `munmap` branch). -/
def eraseMmapGroupState (st : MallocngState) (gPos : Nat)
    (optRIdx : Option Nat) (usage' : List (BitVec 64)) : MallocngState :=
  match st.groups[gPos]? with
  | none => st
  | some g =>
      match optRIdx with
      | none =>
          { st with
            usageByClass := usage'
            groups := st.groups.take gPos ++ st.groups.drop (gPos + 1) }
      | some rIdx =>
          let ring := st.activeRings.getD g.sc []
          let rest := ring.take rIdx ++ ring.drop (rIdx + 1)
          let restAddrs := rest.map fun gid =>
            match st.groups.find? (fun x => x.groupId == gid) with
            | some x => x.metaAddr | none => 0#64
          { st with
            usageByClass := usage'
            groups := (st.groups.take gPos ++ st.groups.drop (gPos + 1)).map
              (dequeueGroupMap g.groupId restAddrs rest)
            activeRings := st.activeRings.set g.sc rest }

/-- Erasing an all-free `mmap`-backed group transitions `PoolStructInvWithInFlight st k` to `k + 1`
    (its `meta` slot is now in-flight until `returnFreeMetaState`) while preserving user-allocation counts. -/
theorem PoolStructInvWithInFlight_eraseMmapGroup {st : MallocngState}
    {k gPos : Nat} {optRIdx : Option Nat} {usage' : List (BitVec 64)}
    (hp : PoolStructInvWithInFlight st k)
    (hnd : (st.groups.map GroupDesc.groupId).Nodup)
    (hgPos : gPos < st.groups.length)
    (hua0 : (st.groups[gPos]'hgPos).userAllocCount = 0)
    (hopt : match optRIdx with
      | none => True
      | some rIdx =>
          let g := st.groups[gPos]'hgPos
          g.sc < st.activeRings.length ∧
          ∃ hrIdx : rIdx < (st.activeRings.getD g.sc []).length,
            (st.activeRings.getD g.sc [])[rIdx]'hrIdx = g.groupId)
    (husage :
      let g := st.groups[gPos]'hgPos
      (g.sc < 48 ∧ g.sc < st.usageByClass.length ∧
        usage' = st.usageByClass.set g.sc
          (st.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1))) ∨
      (g.sc = MMAP_SC ∧ usage' = st.usageByClass)) :
    let g := st.groups[gPos]'hgPos
    let st' := eraseMmapGroupState st gPos optRIdx usage'
    PoolStructInvWithInFlight st' (k + 1) ∧
    slottedUserAllocCount st' = slottedUserAllocCount st ∧
    mmap63UserAllocCount st' = mmap63UserAllocCount st ∧
    (∀ gidLo, slottedUserAllocCountAfter st' gidLo = slottedUserAllocCountAfter st gidLo) ∧
    (st'.groups.map GroupDesc.physBytes).sum + g.physBytes =
      (st.groups.map GroupDesc.physBytes).sum := by
  intro g st'
  let upd : GroupDesc → GroupDesc := match optRIdx with
    | none => id
    | some rIdx =>
        let ring := st.activeRings.getD g.sc []
        let rest := ring.take rIdx ++ ring.drop (rIdx + 1)
        let restAddrs := rest.map fun gid =>
          match st.groups.find? (fun x => x.groupId == gid) with
          | some x => x.metaAddr | none => 0#64
        dequeueGroupMap g.groupId restAddrs rest
  have hupd : ∀ x,
      (upd x).groupId = x.groupId ∧ (upd x).sc = x.sc ∧ (upd x).lastIdx = x.lastIdx ∧
      (upd x).mapPages = x.mapPages ∧ (upd x).parentSlot = x.parentSlot ∧
      (upd x).isAllFree = x.isAllFree ∧ (upd x).userAllocCount = x.userAllocCount ∧
      (upd x).physBytes = x.physBytes := by
    intro x; cases optRIdx with
    | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some rIdx =>
      have hd := dequeueGroupMap_fields g.groupId
        (((st.activeRings.getD g.sc []).take rIdx ++ (st.activeRings.getD g.sc []).drop (rIdx + 1)).map
          fun gid => match st.groups.find? (fun y => y.groupId == gid) with | some y => y.metaAddr | none => 0#64)
        ((st.activeRings.getD g.sc []).take rIdx ++ (st.activeRings.getD g.sc []).drop (rIdx + 1)) x
      exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.2.2.1,
        hd.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2⟩
  have hst'_eq : st' =
      { st with
        usageByClass := usage'
        groups := (st.groups.take gPos ++ st.groups.drop (gPos + 1)).map upd
        activeRings := match optRIdx with
          | none => st.activeRings
          | some rIdx =>
              let ring := st.activeRings.getD g.sc []
              st.activeRings.set g.sc (ring.take rIdx ++ ring.drop (rIdx + 1)) } := by
    dsimp only [st', eraseMmapGroupState, upd, g]
    rw [List.getElem?_eq_getElem hgPos]
    cases optRIdx with
    | none => simp
    | some rIdx => rfl
  rw [hst'_eq]
  exact eraseGroup_poolStructInv_core upd hp hnd hgPos hua0 hupd hopt husage

/-- Vacate parent slot `(pPos, pidx)` to `.free (some phdr3)`, unlink (if queued), and erase
    nested group `gPos` (`nontrivial_free` nested collapse step). -/
def eraseNestedGroupState (st : MallocngState) (gPos pPos pidx : Nat)
    (phdr3 : BitVec 8 × BitVec 16) (optRIdx : Option Nat) (usage' : List (BitVec 64)) : MallocngState :=
  match st.groups[gPos]?, st.groups[pPos]? with
  | some g, some pg =>
      let pg' : GroupDesc := { pg with slots := pg.slots.set pidx (.free (some phdr3)) }
      let groups1 := st.groups.set pPos pg'
      match optRIdx with
      | none =>
          { st with
            usageByClass := usage'
            groups := groups1.take gPos ++ groups1.drop (gPos + 1) }
      | some rIdx =>
          let ring := st.activeRings.getD g.sc []
          let rest := ring.take rIdx ++ ring.drop (rIdx + 1)
          let restAddrs := rest.map fun gid =>
            match st.groups.find? (fun x => x.groupId == gid) with
            | some x => x.metaAddr | none => 0#64
          { st with
            usageByClass := usage'
            groups := (groups1.take gPos ++ groups1.drop (gPos + 1)).map
              (dequeueGroupMap g.groupId restAddrs rest)
            activeRings := st.activeRings.set g.sc rest }
  | _, _ => st

/-- Erasing an all-free nested group (`mapPages = 0`) and vacating its parent `.nestedGroup` slot
    transitions `PoolStructInvWithInFlight st k` to `k + 1` while preserving user-allocation counts
    and `(groups.map physBytes).sum`. -/
theorem PoolStructInvWithInFlight_eraseNestedGroup {st : MallocngState}
    {k gPos pPos pidx preq poff : Nat} (phdr3 : BitVec 8 × BitVec 16)
    {optRIdx : Option Nat} {usage' : List (BitVec 64)}
    (hp : PoolStructInvWithInFlight st k)
    (hnd : (st.groups.map GroupDesc.groupId).Nodup)
    (hgPos : gPos < st.groups.length)
    (hpPos : pPos < st.groups.length)
    (hp_ne_g : pPos ≠ gPos)
    (hpidx : pidx < (st.groups[pPos]'hpPos).slots.length)
    (hpg_sl : (st.groups[pPos]'hpPos).slots[pidx]'hpidx =
      .nestedGroup (st.groups[gPos]'hgPos).groupId preq poff)
    (hmap0 : (st.groups[gPos]'hgPos).mapPages = 0)
    (hua0 : (st.groups[gPos]'hgPos).userAllocCount = 0)
    (hopt : match optRIdx with
      | none => True
      | some rIdx =>
          let g := st.groups[gPos]'hgPos
          g.sc < st.activeRings.length ∧
          ∃ hrIdx : rIdx < (st.activeRings.getD g.sc []).length,
            (st.activeRings.getD g.sc [])[rIdx]'hrIdx = g.groupId)
    (husage :
      let g := st.groups[gPos]'hgPos
      g.sc < 48 ∧ g.sc < st.usageByClass.length ∧
      usage' = st.usageByClass.set g.sc
        (st.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1))) :
    let st' := eraseNestedGroupState st gPos pPos pidx phdr3 optRIdx usage'
    PoolStructInvWithInFlight st' (k + 1) ∧
    slottedUserAllocCount st' = slottedUserAllocCount st ∧
    mmap63UserAllocCount st' = mmap63UserAllocCount st ∧
    (∀ gidLo, slottedUserAllocCountAfter st' gidLo = slottedUserAllocCountAfter st gidLo) ∧
    (st'.groups.map GroupDesc.physBytes).sum = (st.groups.map GroupDesc.physBytes).sum := by
  intro st'
  let g := st.groups[gPos]'hgPos
  let pg := st.groups[pPos]'hpPos
  let pg' : GroupDesc := { pg with slots := pg.slots.set pidx (.free (some phdr3)) }
  let st1 : MallocngState := { st with groups := st.groups.set pPos pg' }
  have hgPos1 : gPos < st1.groups.length := by dsimp only [st1]; rw [List.length_set]; exact hgPos
  have hg1_eq : st1.groups[gPos]'hgPos1 = g := List.getElem_set_ne (l := st.groups) hp_ne_g hgPos1
  have hpg'_ua : pg'.userAllocCount = pg.userAllocCount := by
    unfold GroupDesc.userAllocCount; dsimp only [pg']
    have h := map_set_sum_nat pg.slots hpidx (.free (some phdr3)) slotUserAllocCount
    rw [hpg_sl] at h; dsimp only [slotUserAllocCount] at h; omega
  have hmem1 : ∀ x ∈ st1.groups, x = pg' ∨ x ∈ st.groups := by
    intro x hx; dsimp only [st1] at hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [List.length_set] at hi
    by_cases heq : i = pPos
    · subst heq; left; simp
    · right; rw [List.getElem_set_ne (Ne.symm heq)]; exact List.getElem_mem hi
  have hp1 : PoolStructInvWithInFlight st1 k := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro sc hsc; rw [hp.usage_sum sc hsc]; dsimp only [st1]
      rw [sum_filter_map_eq, sum_filter_map_eq]
      have h := map_set_sum_nat st.groups hpPos pg' (fun x => if x.sc == sc then x.lastIdx + 1 else 0)
      have hf_eq : (if pg'.sc == sc then pg'.lastIdx + 1 else 0) =
          (if (st.groups[pPos]'hpPos).sc == sc then (st.groups[pPos]'hpPos).lastIdx + 1 else 0) := rfl
      omega
    · intro x hx hfree
      have hx0 : ∃ y ∈ st.groups, y.groupId = x.groupId ∧ y.sc = x.sc ∧ y.lastIdx = x.lastIdx ∧
          y.mapPages = x.mapPages ∧ y.isAllFree = x.isAllFree := by
        rcases hmem1 x hx with rfl | hm
        · exact ⟨pg, List.getElem_mem hpPos, rfl, rfl, rfl, rfl, rfl⟩
        · exact ⟨x, hm, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨y, hy, eid, esc, elast, emp, efr⟩ := hx0
      obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hp.all_free_ring y hy (efr.trans hfree)
      rw [← stride_eq_of_fields esc elast emp, ← eid, ← esc, ← emp]
      refine ⟨m1, m2, m3, m4, m5, fun g2 hg2 hf2 hsc2 => ?_⟩
      rcases hmem1 g2 hg2 with rfl | hm2
      · exact m6 pg (List.getElem_mem hpPos) hf2 hsc2
      · exact m6 g2 hm2 hf2 hsc2
    · intro x hx hmp0
      rcases hmem1 x hx with rfl | hm
      · exact hp.nested_sc_bound pg (List.getElem_mem hpPos) hmp0
      · exact hp.nested_sc_bound x hm hmp0
    · dsimp only [st1]; rw [List.length_set]; exact hp.meta_supply
    · intro x hx px hpx j hpar
      have hx0 : ∃ y ∈ st.groups, y.groupId = x.groupId ∧ y.parentSlot = x.parentSlot := by
        rcases hmem1 x hx with rfl | hm
        · exact ⟨pg, List.getElem_mem hpPos, rfl, rfl⟩
        · exact ⟨x, hm, rfl, rfl⟩
      have hp0 : ∃ py ∈ st.groups, py.groupId = px.groupId ∧ py.sc = px.sc := by
        rcases hmem1 px hpx with rfl | hm
        · exact ⟨pg, List.getElem_mem hpPos, rfl, rfl⟩
        · exact ⟨px, hm, rfl, rfl⟩
      obtain ⟨y, hy, ey, epy⟩ := hx0; obtain ⟨py, hpy, epy_id, epy_sc⟩ := hp0
      rw [← epy_id, ← ey, ← epy_sc]; exact hp.nested_gid_lt y hy py hpy j (epy_id ▸ epy.trans hpar)
  have hnd1 : (st1.groups.map GroupDesc.groupId).Nodup := by
    dsimp only [st1]; rw [List.map_set]
    have hg_id : pg'.groupId = (st.groups.map GroupDesc.groupId)[pPos]'(by simp [hpPos]) := by simp [pg', pg]
    rwa [hg_id, List.set_getElem_self]
  have hcnt1 : ∀ p : GroupDesc → Bool, p pg' = p pg →
      (((st1.groups).filter p).map GroupDesc.userAllocCount).sum =
        ((st.groups.filter p).map GroupDesc.userAllocCount).sum := by
    intro p hp_eq; dsimp only [st1]; rw [sum_filter_map_eq, sum_filter_map_eq]
    have h := map_set_sum_nat st.groups hpPos pg' (fun x => if p x then x.userAllocCount else 0)
    have hf_eq : (if p pg' then pg'.userAllocCount else 0) =
        (if p (st.groups[pPos]'hpPos) then (st.groups[pPos]'hpPos).userAllocCount else 0) := by
      rw [hp_eq, hpg'_ua]
    omega
  have hphys1 : (st1.groups.map GroupDesc.physBytes).sum = (st.groups.map GroupDesc.physBytes).sum := by
    dsimp only [st1]; rw [List.map_set]
    have hpb : pg'.physBytes = (st.groups.map GroupDesc.physBytes)[pPos]'(by simp [hpPos]) := by
      simp [pg', pg, GroupDesc.physBytes]
    rw [hpb, List.set_getElem_self]
  have hg_pb0 : (st1.groups[gPos]'hgPos1).physBytes = 0 := by
    rw [hg1_eq]; simp [GroupDesc.physBytes, g, hmap0]
  cases optRIdx with
  | none =>
    have hcore := eraseGroup_poolStructInv_core (st1 := st1) (gPos := gPos) (optRIdx := none)
      (usage' := usage') id hp1 hnd1 hgPos1 (by rw [hg1_eq]; exact hua0)
      (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) trivial
      (Or.inl (by dsimp only [st1]; rwa [hg1_eq]))
    have hst'_eq : st' =
        { st1 with
          usageByClass := usage'
          groups := (st1.groups.take gPos ++ st1.groups.drop (gPos + 1)).map id
          activeRings := st1.activeRings } := by
      dsimp only [st', eraseNestedGroupState, st1, pg, pg']
      rw [List.getElem?_eq_getElem hgPos, List.getElem?_eq_getElem hpPos]
      simp
    rw [hst'_eq]
    have hpb_sum := hcore.2.2.2.2
    dsimp only at hpb_sum ⊢
    exact ⟨hcore.1, hcore.2.1.trans (hcnt1 _ rfl), hcore.2.2.1.trans (hcnt1 _ rfl),
      fun gidLo => (hcore.2.2.2.1 gidLo).trans (hcnt1 _ rfl), by omega⟩
  | some rIdx =>
    let ring := st.activeRings.getD g.sc []
    let rest := ring.take rIdx ++ ring.drop (rIdx + 1)
    let restAddrs := rest.map fun gid =>
      match st.groups.find? (fun y => y.groupId == gid) with
      | some y => y.metaAddr | none => 0#64
    let upd := dequeueGroupMap g.groupId restAddrs rest
    have hupd : ∀ x,
        (upd x).groupId = x.groupId ∧ (upd x).sc = x.sc ∧ (upd x).lastIdx = x.lastIdx ∧
        (upd x).mapPages = x.mapPages ∧ (upd x).parentSlot = x.parentSlot ∧
        (upd x).isAllFree = x.isAllFree ∧ (upd x).userAllocCount = x.userAllocCount ∧
        (upd x).physBytes = x.physBytes := by
      intro x; have hd := dequeueGroupMap_fields g.groupId restAddrs rest x
      exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.2.2.1,
        hd.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2⟩
    have hcore := eraseGroup_poolStructInv_core (st1 := st1) (gPos := gPos) (optRIdx := some rIdx)
      (usage' := usage') upd hp1 hnd1 hgPos1 (by rw [hg1_eq]; exact hua0) hupd
      (by dsimp only [st1]; rwa [hg1_eq])
      (Or.inl (by dsimp only [st1]; rwa [hg1_eq]))
    have hst'_eq : st' =
        { st1 with
          usageByClass := usage'
          groups := (st1.groups.take gPos ++ st1.groups.drop (gPos + 1)).map upd
          activeRings :=
            let ring1 := st1.activeRings.getD (st1.groups[gPos]'hgPos1).sc []
            st1.activeRings.set (st1.groups[gPos]'hgPos1).sc (ring1.take rIdx ++ ring1.drop (rIdx + 1)) } := by
      dsimp only [st', eraseNestedGroupState, st1, upd, ring, rest, restAddrs, g, pg, pg']
      rw [List.getElem?_eq_getElem hgPos, List.getElem?_eq_getElem hpPos]
      dsimp only
      rw [hg1_eq]
    rw [hst'_eq]
    have hpb_sum := hcore.2.2.2.2
    dsimp only at hpb_sum ⊢
    exact ⟨hcore.1, hcore.2.1.trans (hcnt1 _ rfl), hcore.2.2.1.trans (hcnt1 _ rfl),
      fun gidLo => (hcore.2.2.2.1 gidLo).trans (hcnt1 _ rfl), by omega⟩

/-! ## 4. Subtree-Telescoping, Empty-Ring `inUse < 8`, Meta-Supply & `PoolCore` Budget Bounds -/

/-! ### 4.1 No All-Free Nested Groups, Live Descendants & Per-Class Non-Free Slot Bounds -/

private theorem inv_activeRings_len {st : MallocngState} (hinv : MallocngStateInv st) :
    st.activeRings.length = 48 :=
  hinv.2.2.2.2.2.2.2.1

private theorem inv_unqueued_wf {st : MallocngState} (hinv : MallocngStateInv st) :
    ∀ g ∈ st.groups,
      (g.sc ≥ 48 ∨ ∀ (hsc : g.sc < st.activeRings.length), g.groupId ∉ st.activeRings[g.sc]'hsc) →
        g.prevMeta = 0#64 ∧ g.nextMeta = 0#64 ∧
        (g.sc < 48 → g.availMask = 0#32 ∧ g.freedMask = 0#32) :=
  hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

private theorem find_beq_of_nodup_map {α : Type} (f : α → Nat) {xs : List α}
    (hnd : (xs.map f).Nodup) {x : α} (hx : x ∈ xs) :
    xs.find? (fun y => f y == f x) = some x := by
  induction xs with
  | nil => nomatch hx
  | cons a rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · simp
    · have hne : (f a == f x) = false :=
        beq_false_of_ne fun heq => hnd.1 (heq ▸ List.mem_map_of_mem hmem)
      simp [hne, ih hnd.2 hmem]

/-- Under `PoolStructInv`, no nested group (`g.mapPages = 0`) is all-free (`okay_to_free` only
    retains root `mmap` groups with `0 < g.mapPages`). -/
theorem nested_group_not_allFree {st : MallocngState} (hp : PoolStructInv st)
    {g : GroupDesc} (hg : g ∈ st.groups) (hmp0 : g.mapPages = 0) :
    g.isAllFree = false := by
  cases hf : g.isAllFree with
  | false => rfl
  | true =>
    have hpos := (hp.all_free_ring g hg hf).1
    omega

private theorem one_le_sum_of_one_mem {ns : List Nat} (h1 : 1 ∈ ns) : 1 ≤ ns.sum := by
  induction ns with
  | nil => nomatch h1
  | cons n rest ih =>
    rw [List.mem_cons] at h1
    rcases h1 with rfl | hr
    · simp
    · have := ih hr; simp; omega

/-- Any well-formed group with `g.isAllFree = false` has at least `1` non-free slot. -/
theorem nonFreeCount_pos_of_not_allFree {st : MallocngState} {g : GroupDesc}
    (hgw : GroupWf st g) (hnot : g.isAllFree = false) :
    1 ≤ g.nonFreeCount := by
  obtain ⟨sl, hsl_mem, hsl_nf⟩ := (GroupDesc.isAllFree_eq_false_iff hgw).mp hnot
  have hsl_one : slotNonFreeCount sl = 1 := by
    cases sl with
    | free _ => nomatch hsl_nf
    | userAlloc _ _ _ => rfl
    | nestedGroup _ _ _ => rfl
  exact one_le_sum_of_one_mem (hsl_one ▸ List.mem_map_of_mem hsl_mem)

/-- Every non-all-free slotted group `g ∈ st.groups` (`g.sc < 48`, `g.isAllFree = false`) has
    at least one live slotted `.userAlloc` descendant `u ∈ st.groups` (`u.sc ≤ g.sc`, `g.groupId ≤ u.groupId`). -/
theorem exists_live_userAlloc_descendant {st : MallocngState}
    (hinv : MallocngStateInv st) (hp : PoolStructInv st)
    {g : GroupDesc} (hg : g ∈ st.groups) (hsc : g.sc < 48) (hnot : g.isAllFree = false) :
    ∃ u ∈ st.groups, u.sc ≤ g.sc ∧ g.groupId ≤ u.groupId ∧ 1 ≤ u.userAllocCount := by
  suffices hrec : ∀ (n : Nat) (x : GroupDesc), x ∈ st.groups → x.sc ≤ n → x.sc < 48 →
      x.isAllFree = false →
      ∃ u ∈ st.groups, u.sc ≤ x.sc ∧ x.groupId ≤ u.groupId ∧ 1 ≤ u.userAllocCount from
    hrec g.sc g hg (Nat.le_refl _) hsc hnot
  intro n
  induction n with
  | zero =>
    intro x hx hx0 _ hxnot
    have hxw := inv_groups_wf hinv x hx
    obtain ⟨sl, hsl_mem, hsl_nf⟩ := (GroupDesc.isAllFree_eq_false_iff hxw).mp hxnot
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hsl_mem
    have hsl_wf := hxw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
    cases hslot : x.slots[idx]'hidx with
    | free _ => rw [hslot] at hsl_nf; nomatch hsl_nf
    | userAlloc _ _ _ =>
      refine ⟨x, hx, Nat.le_refl _, Nat.le_refl _, one_le_sum_of_one_mem ?_⟩
      have h1 : slotUserAllocCount (x.slots[idx]'hidx) = 1 := by simp [hslot, slotUserAllocCount]
      exact h1 ▸ List.mem_map_of_mem (List.getElem_mem hidx)
    | nestedGroup _ _ _ =>
      rw [hslot] at hsl_wf
      obtain ⟨_, _, _, _, cg, _, _, hcg_lt, _⟩ := hsl_wf
      omega
  | succ m ih =>
    intro x hx hxm hx48 hxnot
    by_cases hle_m : x.sc ≤ m
    · exact ih x hx hle_m hx48 hxnot
    · have hxw := inv_groups_wf hinv x hx
      obtain ⟨sl, hsl_mem, hsl_nf⟩ := (GroupDesc.isAllFree_eq_false_iff hxw).mp hxnot
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hsl_mem
      have hsl_wf := hxw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
      cases hslot : x.slots[idx]'hidx with
      | free _ => rw [hslot] at hsl_nf; nomatch hsl_nf
      | userAlloc _ _ _ =>
        refine ⟨x, hx, Nat.le_refl _, Nat.le_refl _, one_le_sum_of_one_mem ?_⟩
        have h1 : slotUserAllocCount (x.slots[idx]'hidx) = 1 := by simp [hslot, slotUserAllocCount]
        exact h1 ▸ List.mem_map_of_mem (List.getElem_mem hidx)
      | nestedGroup _ _ _ =>
        rw [hslot] at hsl_wf
        obtain ⟨_, _, _, _, cg, hcg_mem, _, hcg_lt, hcg_mp0, hcg_par, _⟩ := hsl_wf
        have hgid_lt : x.groupId < cg.groupId := (hp.nested_gid_lt cg hcg_mem x hx idx hcg_par).1
        obtain ⟨u, hu_mem, hu_sc, hu_gid, hu_ua⟩ :=
          ih cg hcg_mem (by omega) (by omega) (nested_group_not_allFree hp hcg_mem hcg_mp0)
        exact ⟨u, hu_mem, by omega, by omega, hu_ua⟩

/-- Walks up `parentSlot` links (using at most `fuel` steps) to the unique ancestor in `st.groups`
    whose size class equals `targetSc`. -/
def ancestorAtSc (st : MallocngState) (targetSc : Nat) : Nat → GroupDesc → Option Nat
  | 0, g => if g.sc == targetSc then some g.groupId else none
  | fuel + 1, g =>
      if g.sc == targetSc then some g.groupId
      else if decide (targetSc < g.sc) then none
      else match g.parentSlot with
        | none => none
        | some (pid, _) =>
            match st.groups.find? (fun x => x.groupId == pid) with
            | none => none
            | some pg => ancestorAtSc st targetSc fuel pg

private theorem ancestorAtSc_fuel_irrel {st : MallocngState} (hinv : MallocngStateInv st)
    (sc : Nat) :
    ∀ (d : Nat) {g : GroupDesc}, g ∈ st.groups → sc - g.sc ≤ d →
      ∀ {f1 f2 : Nat}, sc - g.sc ≤ f1 → sc - g.sc ≤ f2 →
        ancestorAtSc st sc f1 g = ancestorAtSc st sc f2 g := by
  intro d
  induction d with
  | zero =>
    intro g _ hd f1 f2 _ _
    have hge : sc ≤ g.sc := by omega
    have eval_hi : ∀ f, ancestorAtSc st sc f g = if g.sc == sc then some g.groupId else none := by
      intro f; cases f with
      | zero => rfl
      | succ k =>
        dsimp only [ancestorAtSc]
        by_cases heq : g.sc == sc
        · simp [heq]
        · have hlt : sc < g.sc := by have := beq_eq_false_iff_ne.mp (Bool.not_eq_true _ ▸ heq); omega
          simp [heq, hlt]
    rw [eval_hi f1, eval_hi f2]
  | succ m ih =>
    intro g hg hd f1 f2 hf1 hf2
    by_cases hle_m : sc - g.sc ≤ m
    · exact ih hg hle_m hf1 hf2
    · have hlt : g.sc < sc := by omega
      cases f1 with
      | zero => omega
      | succ k1 =>
        cases f2 with
        | zero => omega
        | succ k2 =>
          have hne_b : (g.sc == sc) = false := beq_false_of_ne (by omega)
          have hgt_b : decide (sc < g.sc) = false := decide_eq_false (by omega)
          dsimp only [ancestorAtSc]
          rw [hne_b, hgt_b]
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hpar : g.parentSlot with
          | none => rfl
          | some pair =>
            obtain ⟨pid, pidx⟩ := pair
            obtain ⟨pg, hpg_mem, rfl, hpidx, preq, off, hpg_sl⟩ := inv_parent_ok hinv g hg pid pidx hpar
            have hfind : st.groups.find? (fun x => x.groupId == pg.groupId) = some pg :=
              find_beq_of_nodup_map GroupDesc.groupId (inv_groupId_nodup hinv) hpg_mem
            dsimp only
            rw [hfind]
            have hpg_wf := (inv_groups_wf hinv pg hpg_mem).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 pidx hpidx
            rw [hpg_sl] at hpg_wf
            obtain ⟨_, _, _, _, cg, hcg_mem, hcg_id, hcg_lt, _⟩ := hpg_wf
            obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem hg
            obtain ⟨i2, hi2, rfl⟩ := List.getElem_of_mem hcg_mem
            have hi_eq : i2 = i1 := nodup_getElem_inj (inv_groupId_nodup hinv)
              (by simpa using hi2) (by simpa using hi1) (by simpa using hcg_id)
            subst hi_eq
            exact ih hpg_mem (by omega) (by omega) (by omega)

private theorem ancestorAtSc_some_props {st : MallocngState}
    (hinv : MallocngStateInv st) (hp : PoolStructInv st) (sc : Nat) :
    ∀ (fuel : Nat) {u : GroupDesc}, u ∈ st.groups → ∀ {gid : Nat},
      ancestorAtSc st sc fuel u = some gid →
      ∃ topG ∈ st.groups, topG.groupId = gid ∧ topG.sc = sc ∧
        u.sc ≤ sc ∧ topG.groupId ≤ u.groupId ∧ (u.sc < sc → u.mapPages = 0) := by
  intro fuel
  induction fuel with
  | zero =>
    intro u hu gid hanc
    dsimp only [ancestorAtSc] at hanc
    by_cases heq : u.sc == sc
    · rw [heq] at hanc; simp only [↓reduceIte, Option.some.injEq] at hanc
      have hsc_eq : u.sc = sc := beq_iff_eq.mp heq
      exact ⟨u, hu, hanc, hsc_eq, by omega, Nat.le_refl _, fun hlt => by omega⟩
    · simp [heq] at hanc
  | succ f ih =>
    intro u hu gid hanc
    dsimp only [ancestorAtSc] at hanc
    by_cases heq : u.sc == sc
    · rw [heq] at hanc; simp only [↓reduceIte, Option.some.injEq] at hanc
      have hsc_eq : u.sc = sc := beq_iff_eq.mp heq
      exact ⟨u, hu, hanc, hsc_eq, by omega, Nat.le_refl _, fun hlt => by omega⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hanc
      by_cases hgt : sc < u.sc
      · simp [hgt] at hanc
      · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte] at hanc
        cases hpar : u.parentSlot with
        | none => rw [hpar] at hanc; nomatch hanc
        | some pair =>
          rw [hpar] at hanc
          obtain ⟨pid, pidx⟩ := pair
          obtain ⟨pg, hpg_mem, rfl, _⟩ := inv_parent_ok hinv u hu pid pidx hpar
          dsimp only at hanc
          rw [find_beq_of_nodup_map GroupDesc.groupId (inv_groupId_nodup hinv) hpg_mem] at hanc
          obtain ⟨topG, htop_mem, htop_id, htop_sc, _, htop_le, _⟩ := ih hpg_mem hanc
          have hgid_lt : pg.groupId < u.groupId := (hp.nested_gid_lt u hu pg hpg_mem pidx hpar).1
          have hu_mp0 : u.mapPages = 0 := by
            have hpar_iff := (inv_groups_wf hinv u hu).2.2.2.2.2.2.2.2.2.2.1
            cases hmp : u.mapPages with
            | zero => rfl
            | succ k =>
              have hnone := hpar_iff.mpr (by omega)
              rw [hpar] at hnone; nomatch hnone
          exact ⟨topG, htop_mem, htop_id, htop_sc, by omega, by omega, fun _ => hu_mp0⟩

private theorem ancestorAtSc_child_eq {st : MallocngState} (hinv : MallocngStateInv st)
    {sc : Nat} (hsc : sc < 48) {p : GroupDesc} (hp_mem : p ∈ st.groups) (hp_sc : p.sc ≤ sc)
    {idx : Nat} (hidx : idx < p.slots.length) {cgid preq off : Nat}
    (hsl : p.slots[idx]'hidx = .nestedGroup cgid preq off) :
    ∃ cg ∈ st.groups, cg.groupId = cgid ∧ cg.sc < sc ∧
      cg.parentSlot = some (p.groupId, idx) ∧
      ancestorAtSc st sc 48 cg = ancestorAtSc st sc 48 p := by
  have hwf := (inv_groups_wf hinv p hp_mem).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
  rw [hsl] at hwf
  obtain ⟨_, _, _, _, cg, hcg_mem, hcg_id, hcg_lt, _, hcg_par, _⟩ := hwf
  refine ⟨cg, hcg_mem, hcg_id, by omega, hcg_par, ?_⟩
  have hlt : cg.sc < sc := by omega
  have hne_b : (cg.sc == sc) = false := beq_false_of_ne (by omega)
  have hgt_b : decide (sc < cg.sc) = false := decide_eq_false (by omega)
  change (if cg.sc == sc then some cg.groupId
    else if decide (sc < cg.sc) then none
    else match cg.parentSlot with
      | none => none
      | some (pid, _) =>
          match st.groups.find? (fun x => x.groupId == pid) with
          | none => none
          | some pg => ancestorAtSc st sc 47 pg) = ancestorAtSc st sc 48 p
  rw [hne_b, hgt_b, hcg_par]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [find_beq_of_nodup_map GroupDesc.groupId (inv_groupId_nodup hinv) hp_mem]
  exact ancestorAtSc_fuel_irrel hinv sc (sc - p.sc) hp_mem (Nat.le_refl _) (by omega) (by omega)

private def nestedChildGids (p : GroupDesc) : List Nat :=
  p.slots.filterMap fun sl =>
    match sl with
    | .nestedGroup cgid _ _ => some cgid
    | _ => none

private theorem nestedChildGids_length (p : GroupDesc) :
    (nestedChildGids p).length = p.nestedSlotCount := by
  unfold nestedChildGids GroupDesc.nestedSlotCount
  induction p.slots with
  | nil => rfl
  | cons sl rest ih =>
    cases sl with
    | free _ => simpa [List.filterMap, slotNestedCount] using ih
    | userAlloc _ _ _ => simpa [List.filterMap, slotNestedCount] using ih
    | nestedGroup cgid _ _ => simp [List.filterMap, slotNestedCount, ih]; omega

private theorem mem_nestedChildGids_elim {p : GroupDesc} {cgid : Nat}
    (hm : cgid ∈ nestedChildGids p) :
    ∃ (idx : Nat) (hidx : idx < p.slots.length) (preq off : Nat),
      p.slots[idx]'hidx = .nestedGroup cgid preq off := by
  unfold nestedChildGids at hm
  rw [List.mem_filterMap] at hm
  obtain ⟨sl, hsl_mem, hsome⟩ := hm
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hsl_mem
  cases hsl : p.slots[idx]'hidx with
  | free _ => rw [hsl] at hsome; nomatch hsome
  | userAlloc _ _ _ => rw [hsl] at hsome; nomatch hsome
  | nestedGroup c r o =>
    rw [hsl] at hsome; simp only [Option.some.injEq] at hsome
    exact ⟨idx, hidx, r, o, hsome ▸ hsl⟩

private theorem filterMap_nested_nodup_aux :
    ∀ (sls : List SlotStatus),
      (∀ (i1 i2 : Nat) (h1 : i1 < sls.length) (h2 : i2 < sls.length)
         (cgid r1 o1 r2 o2 : Nat),
         sls[i1]'h1 = .nestedGroup cgid r1 o1 →
         sls[i2]'h2 = .nestedGroup cgid r2 o2 → i1 = i2) →
      (sls.filterMap fun sl => match sl with | .nestedGroup cgid _ _ => some cgid | _ => none).Nodup
  | [], _ => by simp
  | sl :: rest, hinj => by
    have hinj_rest : ∀ (i1 i2 : Nat) (h1 : i1 < rest.length) (h2 : i2 < rest.length)
        (cgid r1 o1 r2 o2 : Nat),
        rest[i1]'h1 = .nestedGroup cgid r1 o1 → rest[i2]'h2 = .nestedGroup cgid r2 o2 → i1 = i2 := by
      intro i1 i2 h1 h2 cgid r1 o1 r2 o2 e1 e2
      have := hinj (i1 + 1) (i2 + 1) (by simp; omega) (by simp; omega) cgid r1 o1 r2 o2 e1 e2
      omega
    cases sl with
    | free _ => exact filterMap_nested_nodup_aux rest hinj_rest
    | userAlloc _ _ _ => exact filterMap_nested_nodup_aux rest hinj_rest
    | nestedGroup cgid r1 o1 =>
      dsimp only [List.filterMap]
      rw [List.nodup_cons]
      refine ⟨?_, filterMap_nested_nodup_aux rest hinj_rest⟩
      intro hmem
      rw [List.mem_filterMap] at hmem
      obtain ⟨sl2, hsl2_mem, hsome⟩ := hmem
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsl2_mem
      cases hsl2 : rest[j]'hj with
      | free _ => rw [hsl2] at hsome; nomatch hsome
      | userAlloc _ _ _ => rw [hsl2] at hsome; nomatch hsome
      | nestedGroup c2 r2 o2 =>
        rw [hsl2] at hsome; simp only [Option.some.injEq] at hsome; subst hsome
        have heq := hinj 0 (j + 1) (by simp) (by simp; omega) c2 r1 o1 r2 o2 rfl hsl2
        omega

private theorem nestedChildGids_parent_unique {st : MallocngState} (hinv : MallocngStateInv st)
    {p1 p2 : GroupDesc} (hp1 : p1 ∈ st.groups) (hp2 : p2 ∈ st.groups)
    {i1 i2 cgid r1 o1 r2 o2 : Nat} (h1 : i1 < p1.slots.length) (h2 : i2 < p2.slots.length)
    (e1 : p1.slots[i1]'h1 = .nestedGroup cgid r1 o1)
    (e2 : p2.slots[i2]'h2 = .nestedGroup cgid r2 o2) :
    p1.groupId = p2.groupId ∧ i1 = i2 := by
  have w1 := (inv_groups_wf hinv p1 hp1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i1 h1
  have w2 := (inv_groups_wf hinv p2 hp2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i2 h2
  rw [e1] at w1; rw [e2] at w2
  obtain ⟨_, _, _, _, cg1, hcg1_m, hcg1_id, _, _, hcg1_par, _⟩ := w1
  obtain ⟨_, _, _, _, cg2, hcg2_m, hcg2_id, _, _, hcg2_par, _⟩ := w2
  obtain ⟨k1, hk1, rfl⟩ := List.getElem_of_mem hcg1_m
  obtain ⟨k2, hk2, rfl⟩ := List.getElem_of_mem hcg2_m
  have hk_eq : k1 = k2 := nodup_getElem_inj (inv_groupId_nodup hinv)
    (by simpa using hk1) (by simpa using hk2) (by simpa using hcg1_id.trans hcg2_id.symm)
  subst hk_eq
  have hpar_eq := hcg1_par.symm.trans hcg2_par
  simp only [Option.some.injEq, Prod.mk.injEq] at hpar_eq
  exact hpar_eq

private theorem flatMap_nestedChildGids_nodup {st : MallocngState} (hinv : MallocngStateInv st) :
    ∀ {gs : List GroupDesc}, (gs.map GroupDesc.groupId).Nodup → (∀ p ∈ gs, p ∈ st.groups) →
      (gs.flatMap nestedChildGids).Nodup
  | [], _, _ => by simp
  | p :: rest, hnd, hsub => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hp_mem : p ∈ st.groups := hsub p (List.mem_cons_self ..)
    have hrest_sub : ∀ q ∈ rest, q ∈ st.groups := fun q hq => hsub q (List.mem_cons_of_mem p hq)
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨?_, flatMap_nestedChildGids_nodup hinv hnd.2 hrest_sub, ?_⟩
    · exact filterMap_nested_nodup_aux p.slots fun i1 i2 h1 h2 cgid r1 o1 r2 o2 e1 e2 =>
        (nestedChildGids_parent_unique hinv hp_mem hp_mem h1 h2 e1 e2).2
    · intro c1 hm1 c2 hm2 heq; subst heq
      obtain ⟨i1, h1, r1, o1, e1⟩ := mem_nestedChildGids_elim hm1
      rw [List.mem_flatMap] at hm2
      obtain ⟨q, hq_rest, hm2'⟩ := hm2
      obtain ⟨i2, h2, r2, o2, e2⟩ := mem_nestedChildGids_elim hm2'
      have hgid_eq := (nestedChildGids_parent_unique hinv hp_mem (hrest_sub q hq_rest) h1 h2 e1 e2).1
      exact hnd.1 (hgid_eq ▸ List.mem_map_of_mem hq_rest)

private theorem sum_add_mem_of_eq {α : Type} {xs : List α} {f g1 g2 : α → Nat}
    (h : ∀ x ∈ xs, f x = g1 x + g2 x) :
    (xs.map f).sum = (xs.map g1).sum + (xs.map g2).sum := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, h x (List.mem_cons_self ..),
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]
    omega

private theorem sum_le_mem_of_le {α : Type} {xs : List α} {f g1 : α → Nat}
    (h : ∀ x ∈ xs, f x ≤ g1 x) :
    (xs.map f).sum ≤ (xs.map g1).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    have hx := h x (List.mem_cons_self ..)
    have hr := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem length_flatMap_eq_sum {α β : Type} (xs : List α) (f : α → List β) :
    (xs.flatMap f).length = (xs.map (fun x => (f x).length)).sum := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [List.flatMap_cons, ih]

private theorem length_le_sum_of_one_le {α : Type} {xs : List α} {f : α → Nat}
    (h : ∀ x ∈ xs, 1 ≤ f x) :
    xs.length ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    have hx := h x (List.mem_cons_self ..)
    have hr := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private theorem nodup_map_filter {α β : Type} (f : α → β) (p : α → Bool) {xs : List α}
    (hnd : (xs.map f).Nodup) :
    ((xs.filter p).map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    cases hp : p x with
    | false => simpa [List.filter, hp] using ih hnd.2
    | true =>
      simp only [List.filter, hp, List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih hnd.2⟩
      rw [List.mem_map] at hm
      obtain ⟨y, hy, heq⟩ := hm
      exact hnd.1 (heq ▸ List.mem_map_of_mem (List.mem_filter.mp hy).1)

/-- Subtree-telescoping bound after `gidLo`: for any `sc < 48`, the total number of non-free
    slots across all `g ∈ st.groups` with `g.sc = sc ∧ gidLo ≤ g.groupId` is bounded by
    `slottedUserAllocCountAfter st gidLo`. -/
theorem nonFreeCount_sum_after_le {st : MallocngState}
    (hinv : MallocngStateInv st) (hp : PoolStructInv st)
    {sc : Nat} (hsc : sc < 48) (gidLo : Nat) :
    ((st.groups.filter (fun g => (g.sc == sc) && decide (gidLo ≤ g.groupId))).map
      GroupDesc.nonFreeCount).sum ≤ slottedUserAllocCountAfter st gidLo := by
  let inForest : GroupDesc → Bool := fun u =>
    match ancestorAtSc st sc 48 u with
    | some gid => decide (gidLo ≤ gid)
    | none => false
  let isTop : GroupDesc → Bool := fun u => (u.sc == sc) && decide (gidLo ≤ u.groupId)
  let isLow : GroupDesc → Bool := fun u => inForest u && decide (u.sc < sc)
  have hsplit : ∀ u ∈ st.groups,
      (if inForest u then u.nonFreeCount else 0) =
      (if isTop u then u.nonFreeCount else 0) + (if isLow u then u.nonFreeCount else 0) := by
    intro u hu
    by_cases heq : u.sc = sc
    · have hanc_self : ancestorAtSc st sc 48 u = some u.groupId := by
        change (if u.sc == sc then some u.groupId else _) = some u.groupId
        simp [heq]
      have hif_eq : inForest u = decide (gidLo ≤ u.groupId) := by
        dsimp only [inForest]; rw [hanc_self]
      have htop_eq : isTop u = decide (gidLo ≤ u.groupId) := by
        dsimp only [isTop]; simp [heq]
      have hlow_eq : isLow u = false := by
        dsimp only [isLow]; simp [heq]
      rw [hif_eq, htop_eq, hlow_eq]; simp
    · by_cases hlt : u.sc < sc
      · dsimp only [isTop, isLow]
        simp [beq_false_of_ne heq, hlt]
      · have hgt : sc < u.sc := by omega
        have hif_f : inForest u = false := by
          dsimp only [inForest]
          cases hanc : ancestorAtSc st sc 48 u with
          | none => rfl
          | some gid =>
            obtain ⟨_, _, _, _, hu_le, _⟩ := ancestorAtSc_some_props hinv hp sc 48 hu hanc
            omega
        dsimp only [isTop, isLow]
        simp [hif_f, beq_false_of_ne heq]
  have hsum_split :
      ((st.groups.filter inForest).map GroupDesc.nonFreeCount).sum =
      ((st.groups.filter isTop).map GroupDesc.nonFreeCount).sum +
      ((st.groups.filter isLow).map GroupDesc.nonFreeCount).sum := by
    rw [sum_filter_map_eq, sum_filter_map_eq, sum_filter_map_eq]
    exact sum_add_mem_of_eq hsplit
  have hsum_decomp :
      ((st.groups.filter inForest).map GroupDesc.nonFreeCount).sum =
      ((st.groups.filter inForest).map GroupDesc.userAllocCount).sum +
      ((st.groups.filter inForest).map GroupDesc.nestedSlotCount).sum :=
    sum_add_mem_of_eq fun u _ => GroupDesc.nonFreeCount_eq_add u
  have hua_le :
      ((st.groups.filter inForest).map GroupDesc.userAllocCount).sum ≤
      slottedUserAllocCountAfter st gidLo := by
    unfold slottedUserAllocCountAfter
    rw [sum_filter_map_eq, sum_filter_map_eq]
    refine sum_le_mem_of_le fun u hu => ?_
    cases hif : inForest u with
    | false => simp
    | true =>
      dsimp only [inForest] at hif
      cases hanc : ancestorAtSc st sc 48 u with
      | none => rw [hanc] at hif; nomatch hif
      | some gid =>
        rw [hanc] at hif
        have hglo : gidLo ≤ gid := of_decide_eq_true hif
        obtain ⟨topG, _, rfl, _, hu_sc, htop_le, _⟩ := ancestorAtSc_some_props hinv hp sc 48 hu hanc
        have hcond : decide (u.sc < 48 ∧ gidLo ≤ u.groupId) = true := decide_eq_true ⟨by omega, by omega⟩
        simp [hcond]
  have hnested_le_low :
      ((st.groups.filter inForest).map GroupDesc.nestedSlotCount).sum ≤
      (st.groups.filter isLow).length := by
    have hlen_eq : ((st.groups.filter inForest).map GroupDesc.nestedSlotCount).sum =
        ((st.groups.filter inForest).flatMap nestedChildGids).length := by
      rw [length_flatMap_eq_sum]
      congr 1; exact List.map_congr_left fun p _ => (nestedChildGids_length p).symm
    rw [hlen_eq, ← List.length_map (f := GroupDesc.groupId)]
    refine nodup_length_le_of_subset
      (flatMap_nestedChildGids_nodup hinv
        (nodup_map_filter GroupDesc.groupId inForest (inv_groupId_nodup hinv))
        (fun p hp_f => (List.mem_filter.mp hp_f).1)) ?_
    intro cgid hcmem
    rw [List.mem_flatMap] at hcmem
    obtain ⟨p, hp_filt, hc_in_p⟩ := hcmem
    have hp_mem : p ∈ st.groups := (List.mem_filter.mp hp_filt).1
    have hp_if : inForest p = true := (List.mem_filter.mp hp_filt).2
    have hp_sc : p.sc ≤ sc := by
      dsimp only [inForest] at hp_if
      cases hanc : ancestorAtSc st sc 48 p with
      | none => rw [hanc] at hp_if; nomatch hp_if
      | some gid =>
        obtain ⟨_, _, _, _, hp_sc_le, _⟩ := ancestorAtSc_some_props hinv hp sc 48 hp_mem hanc
        exact hp_sc_le
    obtain ⟨idx, hidx, preq, off, hsl⟩ := mem_nestedChildGids_elim hc_in_p
    obtain ⟨cg, hcg_mem, hcg_id, hcg_lt, _, hanc_eq⟩ :=
      ancestorAtSc_child_eq hinv hsc hp_mem hp_sc hidx hsl
    have hcg_if : inForest cg = true := by
      dsimp only [inForest] at hp_if ⊢
      rw [hanc_eq]
      exact hp_if
    have hcg_low : isLow cg = true := by
      dsimp only [isLow]
      simp [hcg_if, hcg_lt]
    exact hcg_id ▸ List.mem_map_of_mem (List.mem_filter.mpr ⟨hcg_mem, hcg_low⟩)
  have hlow_lb :
      (st.groups.filter isLow).length ≤ ((st.groups.filter isLow).map GroupDesc.nonFreeCount).sum := by
    refine length_le_sum_of_one_le fun u hu_f => ?_
    have hu_mem : u ∈ st.groups := (List.mem_filter.mp hu_f).1
    have hu_low : isLow u = true := (List.mem_filter.mp hu_f).2
    dsimp only [isLow] at hu_low
    rw [Bool.and_eq_true] at hu_low
    obtain ⟨hu_if, hu_lt_b⟩ := hu_low
    have hu_lt : u.sc < sc := of_decide_eq_true hu_lt_b
    have hu_mp0 : u.mapPages = 0 := by
      dsimp only [inForest] at hu_if
      cases hanc : ancestorAtSc st sc 48 u with
      | none => rw [hanc] at hu_if; nomatch hu_if
      | some gid =>
        obtain ⟨_, _, _, _, _, _, hmp⟩ := ancestorAtSc_some_props hinv hp sc 48 hu_mem hanc
        exact hmp hu_lt
    exact nonFreeCount_pos_of_not_allFree (inv_groups_wf hinv u hu_mem)
      (nested_group_not_allFree hp hu_mem hu_mp0)
  dsimp only [isTop] at hsum_split
  omega

/-- Global per-class non-free slot bound (`gidLo = 0`): for any `sc < 48`, the total number of
    non-free slots across all `g ∈ st.groups` with `g.sc = sc` is `≤ slottedUserAllocCount st`. -/
theorem nonFreeCount_sum_le {st : MallocngState}
    (hinv : MallocngStateInv st) (hp : PoolStructInv st)
    {sc : Nat} (hsc : sc < 48) :
    ((st.groups.filter (·.sc == sc)).map GroupDesc.nonFreeCount).sum ≤ slottedUserAllocCount st := by
  have h0 := nonFreeCount_sum_after_le hinv hp hsc 0
  rw [slottedUserAllocCountAfter_zero] at h0
  simpa using h0

/-! ### 4.2 Empty Active Ring: All Slots Non-Free & `inUse < 8` -/

private theorem sum_eq_length_of_all_one {α : Type} {xs : List α} {f : α → Nat}
    (h : ∀ x ∈ xs, f x = 1) :
    (xs.map f).sum = xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons,
      h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]
    omega

/-- When `st.activeRings[sc]? = some []` (`sc < 48`), every `g ∈ st.groups` with `g.sc = sc`
    has `0` free slots (`g.nonFreeCount = g.lastIdx + 1`). -/
theorem empty_ring_group_all_nonFree {st : MallocngState}
    (hinv : MallocngStateInv st) {sc : Nat} (hsc : sc < 48)
    (hring : st.activeRings[sc]? = some [])
    {g : GroupDesc} (hg : g ∈ st.groups) (hg_sc : g.sc = sc) :
    g.availMask = 0#32 ∧ g.freedMask = 0#32 ∧ g.nonFreeCount = g.lastIdx + 1 := by
  have hsc_len : sc < st.activeRings.length := by rw [inv_activeRings_len hinv]; exact hsc
  have hring_eq : st.activeRings[sc]'hsc_len = [] := by
    have hget := List.getElem?_eq_getElem hsc_len
    rw [hget] at hring
    exact Option.some.inj hring
  have hunq := inv_unqueued_wf hinv g hg (Or.inr fun hlt => by
    subst hg_sc; rw [hring_eq]; simp)
  obtain ⟨hav0, hfm0⟩ := hunq.2.2 (hg_sc ▸ hsc)
  have hgw := inv_groups_wf hinv g hg
  have hsl_len : g.slots.length = g.lastIdx + 1 := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨hav0, hfm0, ?_⟩
  unfold GroupDesc.nonFreeCount
  rw [sum_eq_length_of_all_one, hsl_len]
  intro sl hsl_mem
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hsl_mem
  have hbit_iff := GroupWf.slot_free_iff_mask_bit hgw hidx
  have hfalse : (g.freedMask ||| g.availMask).getLsbD idx = false := by
    rw [hav0, hfm0]; simp
  cases hsl : g.slots[idx]'hidx with
  | free _ =>
    rw [hsl] at hbit_iff
    have ht := hbit_iff.mpr trivial
    rw [hfalse] at ht; nomatch ht
  | userAlloc _ _ _ => rfl
  | nestedGroup _ _ _ => rfl

/-- When `st.activeRings[sc]? = some []` (`sc < 48`), total slot capacity `∑ (g.lastIdx + 1)`
    across `g ∈ st.groups` with `g.sc = sc ∧ gidLo ≤ g.groupId` is `≤ slottedUserAllocCountAfter st gidLo`. -/
theorem empty_ring_slots_after_le {st : MallocngState}
    (hinv : MallocngStateInv st) (hp : PoolStructInv st)
    {sc : Nat} (hsc : sc < 48) (hring : st.activeRings[sc]? = some []) (gidLo : Nat) :
    ((st.groups.filter (fun g => (g.sc == sc) && decide (gidLo ≤ g.groupId))).map
      (fun g => g.lastIdx + 1)).sum ≤ slottedUserAllocCountAfter st gidLo := by
  have heq :
      (st.groups.filter (fun g => (g.sc == sc) && decide (gidLo ≤ g.groupId))).map (fun g => g.lastIdx + 1) =
      (st.groups.filter (fun g => (g.sc == sc) && decide (gidLo ≤ g.groupId))).map GroupDesc.nonFreeCount := by
    refine List.map_congr_left fun g hg_f => ?_
    have hg_mem := (List.mem_filter.mp hg_f).1
    have hg_cond := (List.mem_filter.mp hg_f).2
    rw [Bool.and_eq_true] at hg_cond
    exact (empty_ring_group_all_nonFree hinv hsc hring hg_mem (beq_iff_eq.mp hg_cond.1)).2.2.symm
  rw [heq]
  exact nonFreeCount_sum_after_le hinv hp hsc gidLo

/-- When `st.activeRings[sc]? = some []` (`sc < 48`), `(st.usageByClass.getD sc 0#64).toNat ≤ slottedUserAllocCount st`. -/
theorem empty_ring_usage_le_slotted {st : MallocngState}
    (hinv : MallocngStateInv st) (hp : PoolStructInv st)
    {sc : Nat} (hsc : sc < 48) (hring : st.activeRings[sc]? = some []) :
    (st.usageByClass.getD sc 0#64).toNat ≤ slottedUserAllocCount st := by
  rw [hp.usage_sum sc hsc]
  have h0 := empty_ring_slots_after_le hinv hp hsc hring 0
  rw [slottedUserAllocCountAfter_zero] at h0
  simpa using h0

/-- Small-usage `inUse < 8` bound at empty active ring: whenever `slottedUserAllocCount st ≤ 5`
    and `st.activeRings[sc]? = some []` (`sc < 48`), `(st.usageByClass.getD sc 0#64).toNat ≤ 5 < 8`. -/
theorem empty_ring_inUse_lt_eight {st : MallocngState}
    (hinv : MallocngStateInv st) (hp : PoolStructInv st)
    {sc : Nat} (hsc : sc < 48) (hring : st.activeRings[sc]? = some [])
    (hcnt : slottedUserAllocCount st ≤ 5) :
    (st.usageByClass.getD sc 0#64).toNat ≤ 5 ∧
    (st.usageByClass.getD sc 0#64).toNat < 8 := by
  have hle := empty_ring_usage_le_slotted hinv hp hsc hring
  omega

/-! ### 4.3 Total `st.groups.length` Bound (`< 95 < 101`) & Fast `alloc_meta` Supply -/

private theorem nodup_map_of_inj_on_nodup {α β γ : Type} {xs : List α} {f : α → β} {k : α → γ}
    (hnd : (xs.map k).Nodup)
    (hinj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → k x = k y) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd ⊢
    refine ⟨fun hm => ?_, ih hnd.2 fun a ha b hb hfab =>
      hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) hfab⟩
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm
    have hkx : k x = k y := hinj x (List.mem_cons_self ..) y (List.mem_cons_of_mem x hy) hfy.symm
    exact hnd.1 (hkx ▸ List.mem_map_of_mem hy)

/-- At most `32` groups in `st.groups` can be completely free (`g.isAllFree = true`), because
    `PoolStructInv.all_free_ring` restricts `g.sc` to `[7 .. 38]` and makes `g.sc` injective. -/
theorem allFree_groups_length_le_32 {st : MallocngState}
    (hinv : MallocngStateInv st) (hp : PoolStructInv st) :
    (st.groups.filter GroupDesc.isAllFree).length ≤ 32 := by
  let af := st.groups.filter GroupDesc.isAllFree
  let scs := (List.range 39).filter (fun s => decide (7 ≤ s))
  have hscs_len : scs.length = 32 := by decide
  rw [← hscs_len, ← List.length_map (f := GroupDesc.sc)]
  refine nodup_length_le_of_subset
    (nodup_map_of_inj_on_nodup
      (nodup_map_filter GroupDesc.groupId GroupDesc.isAllFree (inv_groupId_nodup hinv))
      fun x hx y hy hsc_eq => ?_)
    fun s hs => ?_
  · have hx_mem := (List.mem_filter.mp hx).1
    have hx_af := (List.mem_filter.mp hx).2
    have hy_mem := (List.mem_filter.mp hy).1
    have hy_af := (List.mem_filter.mp hy).2
    exact (hp.all_free_ring y hy_mem hy_af).2.2.2.2.2 x hx_mem hx_af hsc_eq
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hs
    have hg_mem := (List.mem_filter.mp hg).1
    have hg_af := (List.mem_filter.mp hg).2
    obtain ⟨_, _, m3, m4, _⟩ := hp.all_free_ring g hg_mem hg_af
    exact List.mem_filter.mpr ⟨List.mem_range.mpr m4, decide_eq_true m3⟩

/-- Every non-all-free `MMAP_SC` (`sc = 63`) group contains at least `1` live `.userAlloc` slot,
    so their count is bounded by `mmap63UserAllocCount st`. -/
theorem nonAllFree_mmap63_groups_length_le {st : MallocngState}
    (hinv : MallocngStateInv st) :
    (st.groups.filter (fun g => !g.isAllFree && (g.sc == MMAP_SC))).length ≤
      mmap63UserAllocCount st := by
  have h1 :
      (st.groups.filter (fun g => !g.isAllFree && (g.sc == MMAP_SC))).length ≤
      ((st.groups.filter (fun g => !g.isAllFree && (g.sc == MMAP_SC))).map
        GroupDesc.userAllocCount).sum := by
    refine length_le_sum_of_one_le fun g hg_f => ?_
    have hg_mem := (List.mem_filter.mp hg_f).1
    have hg_cond := (List.mem_filter.mp hg_f).2
    rw [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hg_cond
    obtain ⟨hg_naf, hg_sc⟩ := hg_cond
    have hgw := inv_groups_wf hinv g hg_mem
    have hnf_pos : 1 ≤ g.nonFreeCount := nonFreeCount_pos_of_not_allFree hgw hg_naf
    have hnes_zero : g.nestedSlotCount = 0 := by
      have hall0 : ∀ sl ∈ g.slots, slotNestedCount sl = 0 := by
        intro sl hsl
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hsl
        have hsl_wf := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
        cases hslot : g.slots[idx]'hidx with
        | free _ => rfl
        | userAlloc _ _ _ => rfl
        | nestedGroup _ _ _ =>
          rw [hslot] at hsl_wf
          have hlt48 := hsl_wf.2.1
          rw [hg_sc] at hlt48; simp [MMAP_SC] at hlt48
      unfold GroupDesc.nestedSlotCount
      generalize g.slots = sls at hall0
      induction sls with
      | nil => rfl
      | cons x rest ih =>
        simp only [List.map_cons, List.sum_cons,
          hall0 x (List.mem_cons_self ..), ih (fun y hy => hall0 y (List.mem_cons_of_mem x hy))]
    have heq := GroupDesc.nonFreeCount_eq_add g
    omega
  unfold mmap63UserAllocCount
  rw [sum_filter_map_eq] at h1 ⊢
  refine Nat.le_trans h1 (sum_le_mem_of_le fun g _ => ?_)
  cases !g.isAllFree <;> cases (g.sc == MMAP_SC) <;> simp

/-- Walks up `parentSlot` links from `g`, collecting `groupId`s of `g` and its slotted ancestors. -/
def ancestorGids (st : MallocngState) : Nat → GroupDesc → List Nat
  | 0, g => [g.groupId]
  | fuel + 1, g =>
      g.groupId :: match g.parentSlot with
        | none => []
        | some (pid, _) =>
            match st.groups.find? (fun x => x.groupId == pid) with
            | none => []
            | some pg => ancestorGids st fuel pg

private theorem self_mem_ancestorGids (st : MallocngState) (fuel : Nat) (g : GroupDesc) :
    g.groupId ∈ ancestorGids st fuel g := by
  cases fuel <;> simp [ancestorGids]

private theorem nested_parent_step_props {st : MallocngState}
    (hinv : MallocngStateInv st) (hp : PoolStructInv st)
    {g : GroupDesc} (hg : g ∈ st.groups) {pid pidx : Nat}
    (hpar : g.parentSlot = some (pid, pidx)) :
    ∃ pg ∈ st.groups,
      pg.groupId = pid ∧
      st.groups.find? (fun x => x.groupId == pid) = some pg ∧
      g.mapPages = 0 ∧
      g.sc ≤ 19 ∧
      1 ≤ g.lastIdx ∧
      g.sc < pg.sc ∧
      pg.sc < 48 ∧
      (pg.mapPages = 0 →
        pg.sc ≤ 19 ∧ (g.lastIdx + 1) * sizeClassStride g.sc + 16 ≤ sizeClassStride pg.sc) := by
  obtain ⟨pg, hpg_mem, rfl, hpidx, preq, off, hpg_sl⟩ := inv_parent_ok hinv g hg pid pidx hpar
  have hfind : st.groups.find? (fun x => x.groupId == pg.groupId) = some pg :=
    find_beq_of_nodup_map GroupDesc.groupId (inv_groupId_nodup hinv) hpg_mem
  have hgw := inv_groups_wf hinv g hg
  have hg_mp0 : g.mapPages = 0 := by
    cases hmp : g.mapPages with
    | zero => rfl
    | succ k =>
      have hnone := hgw.2.2.2.2.2.2.2.2.2.2.1.mpr (by omega)
      rw [hpar] at hnone; nomatch hnone
  obtain ⟨hg_sc19, _, _, hg_li1⟩ := hp.nested_sc_bound g hg hg_mp0
  have hpg_wf := inv_groups_wf hinv pg hpg_mem
  have hsl_wf := hpg_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 pidx hpidx
  rw [hpg_sl] at hsl_wf
  obtain ⟨_, hpg_lt48, _, hpreq_fit, cg, hcg_mem, hcg_id, hcg_lt, _, _, _, _, hpreq_eq⟩ := hsl_wf
  obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem hg
  obtain ⟨i2, hi2, rfl⟩ := List.getElem_of_mem hcg_mem
  have hi_eq : i2 = i1 := nodup_getElem_inj (inv_groupId_nodup hinv)
    (by simpa using hi2) (by simpa using hi1) (by simpa using hcg_id)
  subst hi_eq
  refine ⟨pg, hpg_mem, rfl, hfind, hg_mp0, hg_sc19, hg_li1, hcg_lt, hpg_lt48, fun hpg_mp0 => ?_⟩
  have hpg_sc19 : pg.sc ≤ 19 := (hp.nested_sc_bound pg hpg_mem hpg_mp0).1
  have hg_nb : 12 + ((st.groups[i2]'hi2).lastIdx + 1) * (st.groups[i2]'hi2).stride ≤
      (st.groups[i2]'hi2).nestedBytes :=
    (hgw.2.2.2.2.2.2.2.2.2.2.2.2.1 hg_mp0).2.1
  have hg_str : (st.groups[i2]'hi2).stride = sizeClassStride (st.groups[i2]'hi2).sc :=
    groupStride_multi_slot (by omega) (Or.inr hg_mp0)
  have hpg_str : pg.stride = sizeClassStride pg.sc :=
    groupStride_multi_slot hpg_lt48 (Or.inr hpg_mp0)
  rw [hg_str] at hg_nb
  rw [hpg_str, hpreq_eq] at hpreq_fit
  exact ⟨hpg_sc19, by omega⟩

private def nestedChainRank (sc : Nat) : Nat :=
  if sc < 2 then 0
  else if sc < 6 then 1
  else if sc < 11 then 2
  else if sc < 15 then 3
  else if sc < 19 then 4
  else 5

private theorem nestedChainRank_le_five (sc : Nat) : nestedChainRank sc ≤ 5 := by
  unfold nestedChainRank
  repeat (first | omega | split)

private theorem nestedChainRank_step_fin :
    ∀ a b : Fin 20, 2 * sizeClassStride a.val + 16 ≤ sizeClassStride b.val →
      nestedChainRank a.val < nestedChainRank b.val := by
  decide

private def nestedChainRankSmall4 (sc : Nat) : Nat :=
  if sc < 4 then 0
  else if sc < 12 then 1
  else if sc < 16 then 2
  else 3

private theorem nestedChainRankSmall4_le_three (sc : Nat) : nestedChainRankSmall4 sc ≤ 3 := by
  unfold nestedChainRankSmall4
  repeat (first | omega | split)

private theorem nestedChainRankSmall4_step_fin :
    ∀ a b : Fin 20,
      (if a.val ≤ 8 then 4 else 2) * sizeClassStride a.val + 16 ≤ sizeClassStride b.val →
      nestedChainRankSmall4 a.val < nestedChainRankSmall4 b.val := by
  decide

private theorem ancestorGids_length_bound {st : MallocngState}
    (hinv : MallocngStateInv st) (hp : PoolStructInv st) :
    ∀ (fuel : Nat) {g : GroupDesc}, g ∈ st.groups →
      (ancestorGids st fuel g).length ≤
        if g.mapPages = 0 then (5 - nestedChainRank g.sc) + 2 else 1 := by
  intro fuel
  induction fuel with
  | zero => intro g _; dsimp only [ancestorGids, List.length_cons, List.length_nil]; split <;> omega
  | succ f ih =>
    intro g hg
    dsimp only [ancestorGids]
    cases hpar : g.parentSlot with
    | none => dsimp only [List.length_cons, List.length_nil]; split <;> omega
    | some pair =>
      obtain ⟨pid, pidx⟩ := pair
      obtain ⟨pg, hpg_mem, rfl, hfind, hg_mp0, hg_sc19, hg_li1, _, _, hpg_step⟩ :=
        nested_parent_step_props hinv hp hg hpar
      dsimp only
      rw [hfind, List.length_cons]
      have hrec := ih hpg_mem
      by_cases hpg0 : pg.mapPages = 0
      · obtain ⟨hpg_sc19, hfit⟩ := hpg_step hpg0
        have h2le : 2 * sizeClassStride g.sc ≤ (g.lastIdx + 1) * sizeClassStride g.sc :=
          Nat.mul_le_mul_right (sizeClassStride g.sc) (by omega)
        have hstep : 2 * sizeClassStride g.sc + 16 ≤ sizeClassStride pg.sc := by omega
        have hrk_lt : nestedChainRank g.sc < nestedChainRank pg.sc :=
          nestedChainRank_step_fin ⟨g.sc, by omega⟩ ⟨pg.sc, by omega⟩ hstep
        have hrk_le := nestedChainRank_le_five pg.sc
        simp only [hg_mp0, hpg0, ↓reduceIte] at hrec ⊢
        omega
      · simp only [hg_mp0, hpg0, ↓reduceIte] at hrec ⊢
        omega

private theorem ancestorGids_length_bound_small4 {st : MallocngState}
    (hinv : MallocngStateInv st) (hp : PoolStructInv st)
    (hsmall : ∀ g ∈ st.groups, g.mapPages = 0 → g.sc ≤ 8 → 3 ≤ g.lastIdx) :
    ∀ (fuel : Nat) {g : GroupDesc}, g ∈ st.groups →
      (ancestorGids st fuel g).length ≤
        if g.mapPages = 0 then (3 - nestedChainRankSmall4 g.sc) + 2 else 1 := by
  intro fuel
  induction fuel with
  | zero => intro g _; dsimp only [ancestorGids, List.length_cons, List.length_nil]; split <;> omega
  | succ f ih =>
    intro g hg
    dsimp only [ancestorGids]
    cases hpar : g.parentSlot with
    | none => dsimp only [List.length_cons, List.length_nil]; split <;> omega
    | some pair =>
      obtain ⟨pid, pidx⟩ := pair
      obtain ⟨pg, hpg_mem, rfl, hfind, hg_mp0, hg_sc19, hg_li1, _, _, hpg_step⟩ :=
        nested_parent_step_props hinv hp hg hpar
      dsimp only
      rw [hfind, List.length_cons]
      have hrec := ih hpg_mem
      by_cases hpg0 : pg.mapPages = 0
      · obtain ⟨hpg_sc19, hfit⟩ := hpg_step hpg0
        have hfac : (if g.sc ≤ 8 then 4 else 2) ≤ g.lastIdx + 1 := by
          by_cases h8 : g.sc ≤ 8
          · have h3 := hsmall g hg hg_mp0 h8; simp [h8]; omega
          · simp [h8]; omega
        have hkle : (if g.sc ≤ 8 then 4 else 2) * sizeClassStride g.sc ≤
            (g.lastIdx + 1) * sizeClassStride g.sc :=
          Nat.mul_le_mul_right (sizeClassStride g.sc) hfac
        have hstep : (if g.sc ≤ 8 then 4 else 2) * sizeClassStride g.sc + 16 ≤
            sizeClassStride pg.sc := by omega
        have hrk_lt : nestedChainRankSmall4 g.sc < nestedChainRankSmall4 pg.sc :=
          nestedChainRankSmall4_step_fin ⟨g.sc, by omega⟩ ⟨pg.sc, by omega⟩ hstep
        have hrk_le := nestedChainRankSmall4_le_three pg.sc
        simp only [hg_mp0, hpg0, ↓reduceIte] at hrec ⊢
        omega
      · simp only [hg_mp0, hpg0, ↓reduceIte] at hrec ⊢
        omega

private theorem mem_ancestorGids_parent {st : MallocngState}
    (hinv : MallocngStateInv st) (hp : PoolStructInv st)
    {c p : GroupDesc} (hc : c ∈ st.groups) (hp_mem : p ∈ st.groups)
    {idx : Nat} (hpar : c.parentSlot = some (p.groupId, idx)) :
    ∀ (fuel : Nat) {w : GroupDesc}, w ∈ st.groups → 48 - w.sc ≤ fuel →
      c.groupId ∈ ancestorGids st fuel w → p.groupId ∈ ancestorGids st fuel w := by
  intro fuel
  induction fuel with
  | zero =>
    intro w hw hfuel hmem
    dsimp only [ancestorGids] at hmem
    rw [List.mem_singleton] at hmem
    obtain ⟨ic, hic, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨iw, hiw, rfl⟩ := List.getElem_of_mem hw
    have hi_eq : ic = iw := nodup_getElem_inj (inv_groupId_nodup hinv)
      (by simpa using hic) (by simpa using hiw) (by simpa using hmem)
    subst hi_eq
    obtain ⟨_, _, _, _, _, hc_sc19, _⟩ := nested_parent_step_props hinv hp hc hpar
    omega
  | succ f ih =>
    intro w hw hfuel hmem
    dsimp only [ancestorGids] at hmem ⊢
    rw [List.mem_cons] at hmem ⊢
    rcases hmem with heq | htail
    · obtain ⟨ic, hic, rfl⟩ := List.getElem_of_mem hc
      obtain ⟨iw, hiw, rfl⟩ := List.getElem_of_mem hw
      have hi_eq : ic = iw := nodup_getElem_inj (inv_groupId_nodup hinv)
        (by simpa using hic) (by simpa using hiw) (by simpa using heq)
      subst hi_eq
      right
      rw [hpar]
      dsimp only
      rw [find_beq_of_nodup_map GroupDesc.groupId (inv_groupId_nodup hinv) hp_mem]
      exact self_mem_ancestorGids st f p
    · cases hw_par : w.parentSlot with
      | none => rw [hw_par] at htail; nomatch htail
      | some pair =>
        rw [hw_par] at htail
        obtain ⟨wpid, wpidx⟩ := pair
        obtain ⟨wp, hwp_mem, rfl, hfind, _, _, _, hw_lt, hwp_lt48, _⟩ :=
          nested_parent_step_props hinv hp hw hw_par
        dsimp only at htail ⊢
        rw [hfind] at htail ⊢
        right
        exact ih hwp_mem (by omega) htail

private theorem exists_live_userAlloc_in_ancestorGids {st : MallocngState}
    (hinv : MallocngStateInv st) (hp : PoolStructInv st)
    {g : GroupDesc} (hg : g ∈ st.groups) (hsc : g.sc < 48) (hnot : g.isAllFree = false) :
    ∃ u ∈ st.groups, u.sc < 48 ∧ 1 ≤ u.userAllocCount ∧ g.groupId ∈ ancestorGids st 48 u := by
  suffices ∀ (d : Nat) (x : GroupDesc),
      x ∈ st.groups → x.sc ≤ d → x.sc < 48 → x.isAllFree = false →
      ∃ u ∈ st.groups, u.sc < 48 ∧ 1 ≤ u.userAllocCount ∧ x.groupId ∈ ancestorGids st 48 u by
    exact this g.sc g hg (Nat.le_refl _) hsc hnot
  intro d
  induction d with
  | zero =>
    intro x hx hx0 _ hxnot
    have hxw := inv_groups_wf hinv x hx
    obtain ⟨sl, hsl_mem, hsl_nf⟩ := (GroupDesc.isAllFree_eq_false_iff hxw).mp hxnot
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hsl_mem
    have hsl_wf := hxw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
    cases hslot : x.slots[idx]'hidx with
    | free _ => rw [hslot] at hsl_nf; nomatch hsl_nf
    | userAlloc _ _ _ =>
      refine ⟨x, hx, by omega, one_le_sum_of_one_mem ?_, self_mem_ancestorGids st 48 x⟩
      have h1 : slotUserAllocCount (x.slots[idx]'hidx) = 1 := by simp [hslot, slotUserAllocCount]
      exact h1 ▸ List.mem_map_of_mem (List.getElem_mem hidx)
    | nestedGroup _ _ _ =>
      rw [hslot] at hsl_wf
      obtain ⟨_, _, _, _, _, _, _, hcg_lt, _⟩ := hsl_wf
      omega
  | succ m ih =>
    intro x hx hxm hx48 hxnot
    by_cases hle_m : x.sc ≤ m
    · exact ih x hx hle_m hx48 hxnot
    · have hxw := inv_groups_wf hinv x hx
      obtain ⟨sl, hsl_mem, hsl_nf⟩ := (GroupDesc.isAllFree_eq_false_iff hxw).mp hxnot
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hsl_mem
      have hsl_wf := hxw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
      cases hslot : x.slots[idx]'hidx with
      | free _ => rw [hslot] at hsl_nf; nomatch hsl_nf
      | userAlloc _ _ _ =>
        refine ⟨x, hx, hx48, one_le_sum_of_one_mem ?_, self_mem_ancestorGids st 48 x⟩
        have h1 : slotUserAllocCount (x.slots[idx]'hidx) = 1 := by simp [hslot, slotUserAllocCount]
        exact h1 ▸ List.mem_map_of_mem (List.getElem_mem hidx)
      | nestedGroup _ _ _ =>
        rw [hslot] at hsl_wf
        obtain ⟨_, _, _, _, cg, hcg_mem, _, hcg_lt, hcg_mp0, hcg_par, _⟩ := hsl_wf
        obtain ⟨u, hu_mem, hu_sc, hu_ua, hcg_anc⟩ :=
          ih cg hcg_mem (by omega) (by omega) (nested_group_not_allFree hp hcg_mem hcg_mp0)
        exact ⟨u, hu_mem, hu_sc, hu_ua,
          mem_ancestorGids_parent hinv hp hcg_mem hx hcg_par 48 hu_mem (by omega) hcg_anc⟩

private theorem sum_map_const_mul {α : Type} (K : Nat) (xs : List α) (f : α → Nat) :
    (xs.map (fun x => K * f x)).sum = K * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private theorem nonAllFree_slotted_groups_length_le_of_anc_bound {st : MallocngState}
    (hinv : MallocngStateInv st) (hp : PoolStructInv st) (K : Nat)
    (hanc_le : ∀ u ∈ st.groups, u.sc < 48 → 1 ≤ u.userAllocCount →
      (ancestorGids st 48 u).length ≤ K) :
    (st.groups.filter (fun g => !g.isAllFree && decide (g.sc < 48))).length ≤
      K * slottedUserAllocCount st := by
  let naf := st.groups.filter (fun g => !g.isAllFree && decide (g.sc < 48))
  let liveU := st.groups.filter (fun u => decide (u.sc < 48 ∧ 1 ≤ u.userAllocCount))
  have h1 : naf.length ≤ (liveU.flatMap (ancestorGids st 48)).length := by
    rw [← List.length_map (f := GroupDesc.groupId) (as := naf)]
    refine nodup_length_le_of_subset
      (nodup_map_filter GroupDesc.groupId _ (inv_groupId_nodup hinv))
      fun gid hgid => ?_
    obtain ⟨g, hg_f, rfl⟩ := List.mem_map.mp hgid
    have hg_mem := (List.mem_filter.mp hg_f).1
    have hg_cond := (List.mem_filter.mp hg_f).2
    rw [Bool.and_eq_true, Bool.not_eq_true'] at hg_cond
    obtain ⟨u, hu_mem, hu_sc, hu_ua, hg_anc⟩ :=
      exists_live_userAlloc_in_ancestorGids hinv hp hg_mem (of_decide_eq_true hg_cond.2) hg_cond.1
    exact List.mem_flatMap.mpr ⟨u, List.mem_filter.mpr ⟨hu_mem, decide_eq_true ⟨hu_sc, hu_ua⟩⟩, hg_anc⟩
  rw [length_flatMap_eq_sum] at h1
  unfold slottedUserAllocCount
  rw [← sum_map_const_mul]
  dsimp only [liveU] at h1
  rw [sum_filter_map_eq] at h1 ⊢
  refine Nat.le_trans h1 (sum_le_mem_of_le fun u hu => ?_)
  by_cases hcond : u.sc < 48 ∧ 1 ≤ u.userAllocCount
  · obtain ⟨hu_sc, hu_ua⟩ := hcond
    have hct : decide (u.sc < 48 ∧ 1 ≤ u.userAllocCount) = true := decide_eq_true ⟨hu_sc, hu_ua⟩
    have hst : decide (u.sc < 48) = true := decide_eq_true hu_sc
    rw [hct, hst]
    simp only [↓reduceIte]
    have hk1 : K ≤ K * u.userAllocCount := by simpa using Nat.mul_le_mul_left K hu_ua
    exact Nat.le_trans (hanc_le u hu hu_sc hu_ua) hk1
  · have hcf : decide (u.sc < 48 ∧ 1 ≤ u.userAllocCount) = false := decide_eq_false hcond
    rw [hcf]
    simp

/-- Unconditional bound on non-all-free slotted groups (`≤ 7 * slottedUserAllocCount st`). -/
theorem nonAllFree_slotted_groups_length_le {st : MallocngState}
    (hinv : MallocngStateInv st) (hp : PoolStructInv st) :
    (st.groups.filter (fun g => !g.isAllFree && decide (g.sc < 48))).length ≤
      7 * slottedUserAllocCount st := by
  refine nonAllFree_slotted_groups_length_le_of_anc_bound hinv hp 7 fun u hu _ _ => ?_
  have hb := ancestorGids_length_bound hinv hp 48 hu
  split at hb <;> omega

/-- Sharpened `6x` bound on non-all-free slotted groups (`≤ 6 * slottedUserAllocCount st`)
    when every nested group in `sc ≤ 8` has `3 ≤ lastIdx` (`≥ 4` slots, as created by `small_cnt_tab`). -/
theorem nonAllFree_slotted_groups_length_le_six {st : MallocngState}
    (hinv : MallocngStateInv st) (hp : PoolStructInv st)
    (hsmall : ∀ g ∈ st.groups, g.mapPages = 0 → g.sc ≤ 8 → 3 ≤ g.lastIdx) :
    (st.groups.filter (fun g => !g.isAllFree && decide (g.sc < 48))).length ≤
      6 * slottedUserAllocCount st := by
  refine nonAllFree_slotted_groups_length_le_of_anc_bound hinv hp 6 fun u hu _ _ => ?_
  have hb := ancestorGids_length_bound_small4 hinv hp hsmall 48 hu
  split at hb <;> omega

private theorem groups_length_three_way_split {st : MallocngState}
    (hinv : MallocngStateInv st) :
    st.groups.length =
      (st.groups.filter GroupDesc.isAllFree).length +
      (st.groups.filter (fun g => !g.isAllFree && decide (g.sc < 48))).length +
      (st.groups.filter (fun g => !g.isAllFree && (g.sc == MMAP_SC))).length := by
  have hl0 : st.groups.length = (st.groups.map (fun _ => 1)).sum :=
    (sum_eq_length_of_all_one fun _ _ => rfl).symm
  have hlf : ∀ p : GroupDesc → Bool,
      (st.groups.filter p).length = (st.groups.map (fun g => if p g then 1 else 0)).sum := by
    intro p
    rw [← sum_eq_length_of_all_one (xs := st.groups.filter p) (f := fun _ => 1) (fun _ _ => rfl),
      sum_filter_map_eq]
  rw [hl0, hlf, hlf, hlf, ← sum_add_mem_of_eq (fun _ _ => rfl), ← sum_add_mem_of_eq (fun _ _ => rfl)]
  refine congrArg List.sum (List.map_congr_left fun g hg => ?_)
  have hsc_or : g.sc < 48 ∨ g.sc = MMAP_SC := (inv_groups_wf hinv g hg).2.2.2.2.2.2.2.2.1
  cases haf : g.isAllFree
  · rcases hsc_or with hlt | heq
    · have hne : (g.sc == MMAP_SC) = false := beq_false_of_ne (by dsimp [MMAP_SC]; omega)
      simp [hlt, hne]
    · rw [heq]; simp [MMAP_SC]
  · simp

/-- Unconditional bound on total live groups:
    `st.groups.length ≤ 32 + 7 * slottedUserAllocCount st + mmap63UserAllocCount st`. -/
theorem total_groups_length_le {st : MallocngState}
    (hinv : MallocngStateInv st) (hp : PoolStructInv st) :
    st.groups.length ≤ 32 + 7 * slottedUserAllocCount st + mmap63UserAllocCount st := by
  have hsp := groups_length_three_way_split hinv
  have h1 := allFree_groups_length_le_32 hinv hp
  have h2 := nonAllFree_slotted_groups_length_le hinv hp
  have h3 := nonAllFree_mmap63_groups_length_le hinv
  omega

/-- Sharpened total live-group bound (`≤ 32 + 6 * slottedUserAllocCount st + mmap63UserAllocCount st`)
    when nested `sc ≤ 8` groups have `3 ≤ lastIdx`. -/
theorem total_groups_length_le_six {st : MallocngState}
    (hinv : MallocngStateInv st) (hp : PoolStructInv st)
    (hsmall : ∀ g ∈ st.groups, g.mapPages = 0 → g.sc ≤ 8 → 3 ≤ g.lastIdx) :
    st.groups.length ≤ 32 + 6 * slottedUserAllocCount st + mmap63UserAllocCount st := by
  have hsp := groups_length_three_way_split hinv
  have h1 := allFree_groups_length_le_32 hinv hp
  have h2 := nonAllFree_slotted_groups_length_le_six hinv hp hsmall
  have h3 := nonAllFree_mmap63_groups_length_le hinv
  omega

/-- When `slottedUserAllocCount st ≤ 5` and `mmap63UserAllocCount st ≤ 26`, `st.groups.length ≤ 93 < 95`
    (and `≤ 88` when nested `sc ≤ 8` groups have `3 ≤ lastIdx`), so any non-empty `metaAreas` list
    guarantees `8 ≤ st.freeMetaRing.length + st.availMetaCount` (`≥ 7`, covering up to `6` recursive
    `__malloc_alloc_meta` calls with zero new `meta_area` pages). -/
theorem groups_length_and_meta_supply_of_small_counts {st : MallocngState}
    (hinv : MallocngStateInv st) (hp : PoolStructInv st)
    (hslotted : slottedUserAllocCount st ≤ 5)
    (hmmap : mmap63UserAllocCount st ≤ 26) :
    st.groups.length ≤ 93 ∧
    st.groups.length < 95 ∧
    ((∀ g ∈ st.groups, g.mapPages = 0 → g.sc ≤ 8 → 3 ≤ g.lastIdx) → st.groups.length ≤ 88) ∧
    (1 ≤ st.metaAreas.length → 7 ≤ st.freeMetaRing.length + st.availMetaCount) := by
  have htot := total_groups_length_le hinv hp
  have hms := hp.meta_supply
  refine ⟨by omega, by omega, fun hsm => ?_, fun hma => ?_⟩
  · have htot6 := total_groups_length_le_six hinv hp hsm
    omega
  · have h101 : 101 ≤ 101 * st.metaAreas.length := by omega
    omega

/-! ### 4.4 `PoolCore` `poolSmallGids` & `HASHBROWN_POOL_OVERHEAD = 524,288` Budget Arithmetic -/

/-- Exact post-bump slot count `cnt` at `alloc_slot+0x358` (incorporating musl's
    `if (cnt == 1 && stride + 16 <= 2048) cnt = 2` bump before the `≤ 2048` / `mmap` split). -/
def allocSlotCnt (sc inUse : Nat) : Nat :=
  let base := allocSlotBaseCnt sc inUse
  if sc ≤ 8 then base
  else if base == 1 && decide (sizeClassStride sc + 16 ≤ 2048) then 2
  else base

/-- Valid root-`mmap` slot counts `cnt'` reachable at `alloc_slot+0x57c` from `cnt = allocSlotCnt sc inUse`
    (either `cnt` itself or one of the bounce/seq reduced-count overrides for `sc % 4 ∈ {0, 1, 2}`). -/
def isAllocSlotRootCntChoice (sc inUse cnt' : Nat) : Bool :=
  let cnt := allocSlotCnt sc inUse
  (cnt' == cnt) ||
  (sc % 4 == 1 && cnt' == 2) ||
  (sc % 4 == 2 && cnt' == 3) ||
  (sc % 4 == 0 && (cnt' == 3 || cnt' == 5))

private theorem swissSmallChain_lt48_fin (s : Fin 48) (u : Fin 8) :
    isSwissSmallChainSc s.val = true →
    let cnt := allocSlotCnt s.val u.val
    (cnt * sizeClassStride s.val + 16 ≤ 2048 →
      let pSc := sizeToClass (cnt * sizeClassStride s.val + 12)
      s.val ≤ 19 ∧ s.val < pSc ∧ pSc ≤ 23 ∧ isSwissSmallChainSc pSc = true ∧ 2 ≤ cnt) ∧
    (2048 < cnt * sizeClassStride s.val + 16 →
      isSwissRetainedRootSc s.val = true ∧
      (∀ c : Fin 33, isAllocSlotRootCntChoice s.val u.val c.val = true →
        2 ≤ c.val ∧
        (s.val % 4 = 0 ∨ s.val % 4 = 2 → 3 ≤ c.val) ∧
        Arm64.Process.pageAlignUp (c.val * sizeClassStride s.val + 16) ≤ maxSmallRootPhys s.val)) := by
  revert s u; decide

private theorem swissSmallChain_le23_extra_fin (s : Fin 24) (u : Fin 8) :
    isSwissSmallChainSc s.val = true →
    allocSlotCnt s.val u.val - 1 < 32 ∧
    (2048 < allocSlotCnt s.val u.val * sizeClassStride s.val + 16 →
      (s.val = 16 ∨ s.val = 20 ∨ s.val = 21 ∨ s.val = 23) ∧
      maxSmallRootPhys s.val ≤ 8192) := by
  revert s u; decide

/-- Full small-chain step & root `mmap` bound across all `16` classes of `isSwissSmallChainSc`
    (`sc < 48`) under `inUse < 8`. -/
theorem swissSmallChain_full_step_and_root {sc inUse : Nat}
    (hsc48 : sc < 48) (hchain : isSwissSmallChainSc sc = true) (hinUse : inUse < 8) :
    let cnt := allocSlotCnt sc inUse
    (cnt * sizeClassStride sc + 16 ≤ 2048 →
      let pSc := sizeToClass (cnt * sizeClassStride sc + 12)
      sc ≤ 19 ∧ sc < pSc ∧ pSc ≤ 23 ∧ isSwissSmallChainSc pSc = true ∧ 2 ≤ cnt) ∧
    (2048 < cnt * sizeClassStride sc + 16 →
      isSwissRetainedRootSc sc = true ∧
      (∀ cnt' < 33, isAllocSlotRootCntChoice sc inUse cnt' = true →
        2 ≤ cnt' ∧
        (sc % 4 = 0 ∨ sc % 4 = 2 → 3 ≤ cnt') ∧
        Arm64.Process.pageAlignUp (cnt' * sizeClassStride sc + 16) ≤ maxSmallRootPhys sc)) := by
  have hf := swissSmallChain_lt48_fin ⟨sc, hsc48⟩ ⟨inUse, hinUse⟩ hchain
  exact ⟨hf.1, fun hgt =>
    let ⟨h1, h2⟩ := hf.2 hgt
    ⟨h1, fun cnt' hc33 hch => h2 ⟨cnt', hc33⟩ hch⟩⟩

/-- Sharpened small-chain step & root `mmap` bound for `sc ≤ 23` (`isSwissSmallChainSc sc = true`)
    under `inUse < 8`:
    - in the nested branch (`cnt * stride + 16 ≤ 2048`), parent class `pSc` satisfies
      `sc < pSc ≤ 23` and `isSwissSmallChainSc pSc = true`;
    - in the root `mmap` branch (`2048 < cnt * stride + 16`), `sc ∈ {16, 20, 21, 23}`
      (`isSwissRetainedRootSc sc = true`), `maxSmallRootPhys sc ≤ 8192 ≤ 16384`, and every valid
      root slot count `cnt'` (`cnt' < 33`) satisfies `pageAlignUp (cnt' * stride + 16) ≤ maxSmallRootPhys sc`. -/
theorem swissSmallChain_step_and_root {sc inUse : Nat}
    (hsc23 : sc ≤ 23) (hchain : isSwissSmallChainSc sc = true) (hinUse : inUse < 8) :
    let cnt := allocSlotCnt sc inUse
    (cnt * sizeClassStride sc + 16 ≤ 2048 →
      let pSc := sizeToClass (cnt * sizeClassStride sc + 12)
      sc < pSc ∧ pSc ≤ 23 ∧ isSwissSmallChainSc pSc = true ∧ 2 ≤ cnt ∧ cnt - 1 < 32) ∧
    (2048 < cnt * sizeClassStride sc + 16 →
      (sc = 16 ∨ sc = 20 ∨ sc = 21 ∨ sc = 23) ∧
      isSwissRetainedRootSc sc = true ∧
      maxSmallRootPhys sc ≤ 8192 ∧
      maxSmallRootPhys sc ≤ 16384 ∧
      (∀ cnt' < 33, isAllocSlotRootCntChoice sc inUse cnt' = true →
        2 ≤ cnt' ∧
        (sc % 4 = 0 ∨ sc % 4 = 2 → 3 ≤ cnt') ∧
        Arm64.Process.pageAlignUp (cnt' * sizeClassStride sc + 16) ≤ maxSmallRootPhys sc)) := by
  have hfull := swissSmallChain_full_step_and_root (by omega) hchain hinUse
  have hex := swissSmallChain_le23_extra_fin ⟨sc, by omega⟩ ⟨inUse, hinUse⟩ hchain
  refine ⟨fun hle => ?_, fun hgt => ?_⟩
  · obtain ⟨_, h1, h2, h3, h4⟩ := hfull.1 hle
    exact ⟨h1, h2, h3, h4, hex.1⟩
  · obtain ⟨hr1, hr2⟩ := hfull.2 hgt
    obtain ⟨he1, he2⟩ : (sc = 16 ∨ sc = 20 ∨ sc = 21 ∨ sc = 23) ∧ maxSmallRootPhys sc ≤ 8192 :=
      hex.2 hgt
    exact ⟨he1, hr1, he2, by omega, hr2⟩

/-- When `st.activeRings[r]? = some []` (`r < 48`) and `slottedUserAllocCountAfter st gidLo ≤ 2`,
    no group in `st.groups` can have `g.sc = r`, `gidLo ≤ g.groupId`, and `2 ≤ g.lastIdx` (`≥ 3` slots). -/
theorem empty_ring_no_group_of_two_le_lastIdx {st : MallocngState}
    (hinv : MallocngStateInv st) (hp : PoolStructInv st)
    {r gidLo : Nat} (hr : r < 48) (hring : st.activeRings[r]? = some [])
    (hcnt : slottedUserAllocCountAfter st gidLo ≤ 2)
    {g : GroupDesc} (hg : g ∈ st.groups) (hg_sc : g.sc = r)
    (hg_gid : gidLo ≤ g.groupId) (hg_li : 2 ≤ g.lastIdx) : False := by
  have hsum_le := empty_ring_slots_after_le hinv hp hr hring gidLo
  have hg_f : g ∈ st.groups.filter (fun x => (x.sc == r) && decide (gidLo ≤ x.groupId)) :=
    List.mem_filter.mpr ⟨hg, by simp [hg_sc, hg_gid]⟩
  have hmem_le : ∀ {xs : List Nat} {v : Nat}, v ∈ xs → v ≤ xs.sum := by
    intro xs v hv
    induction xs with
    | nil => nomatch hv
    | cons x rest ih =>
      rw [List.mem_cons] at hv
      simp only [List.sum_cons]
      rcases hv with rfl | hrest
      · omega
      · have := ih hrest; omega
  have hle_sum : g.lastIdx + 1 ≤
      ((st.groups.filter (fun x => (x.sc == r) && decide (gidLo ≤ x.groupId))).map
        (fun x => x.lastIdx + 1)).sum :=
    hmem_le (List.mem_map_of_mem hg_f)
  omega

/-- Per-class `poolSmallGids` zero-group bound at an empty active ring when every `r`-group in
    `poolSmallGids` has `gidLo ≤ g.groupId` and `2 ≤ g.lastIdx` (`≥ 3` slots). -/
theorem poolSmallGids_empty_ring_zero {st : MallocngState}
    (hinv : MallocngStateInv st) (hp : PoolStructInv st)
    {r gidLo : Nat} (hr : r < 48) (hring : st.activeRings[r]? = some [])
    (hcnt : slottedUserAllocCountAfter st gidLo ≤ 2)
    (poolSmallGids : List Nat)
    (hpool : ∀ g ∈ st.groups, g.groupId ∈ poolSmallGids → g.sc = r →
      gidLo ≤ g.groupId ∧ 2 ≤ g.lastIdx) :
    st.groups.filter (fun g => decide (g.groupId ∈ poolSmallGids) && (g.sc == r)) = [] := by
  cases hf : st.groups.filter (fun g => decide (g.groupId ∈ poolSmallGids) && (g.sc == r)) with
  | nil => rfl
  | cons g rest =>
    have hg_in : g ∈ st.groups.filter (fun x => decide (x.groupId ∈ poolSmallGids) && (x.sc == r)) := by
      rw [hf]; exact List.mem_cons_self ..
    have hg_mem := (List.mem_filter.mp hg_in).1
    have hg_cond := (List.mem_filter.mp hg_in).2
    rw [Bool.and_eq_true, beq_iff_eq] at hg_cond
    obtain ⟨hg_gid, hg_li⟩ := hpool g hg_mem (of_decide_eq_true hg_cond.1) hg_cond.2
    exact False.elim (empty_ring_no_group_of_two_le_lastIdx hinv hp hr hring hcnt hg_mem hg_cond.2 hg_gid hg_li)

/-- Per-class `poolSmallGids` `≤ 1`-group (and `≤ cap` bytes) bound at an empty active ring when
    every `r`-group in `poolSmallGids` has `gidLo ≤ g.groupId` and `1 ≤ g.lastIdx` (`≥ 2` slots). -/
theorem poolSmallGids_empty_ring_le_one {st : MallocngState}
    (hinv : MallocngStateInv st) (hp : PoolStructInv st)
    {r gidLo cap : Nat} (hr : r < 48) (hring : st.activeRings[r]? = some [])
    (hcnt : slottedUserAllocCountAfter st gidLo ≤ 2)
    (poolSmallGids : List Nat)
    (hpool : ∀ g ∈ st.groups, g.groupId ∈ poolSmallGids → g.sc = r →
      gidLo ≤ g.groupId ∧ 1 ≤ g.lastIdx ∧ g.physBytes ≤ cap) :
    let gs := st.groups.filter (fun g => decide (g.groupId ∈ poolSmallGids) && (g.sc == r))
    gs.length ≤ 1 ∧ (gs.map GroupDesc.physBytes).sum ≤ cap := by
  intro gs
  have hsum_le := empty_ring_slots_after_le hinv hp hr hring gidLo
  have h2len : 2 * gs.length ≤ (gs.map (fun g => g.lastIdx + 1)).sum := by
    rw [← sum_eq_length_of_all_one (xs := gs) (f := fun _ => 1) (fun _ _ => rfl), ← sum_map_const_mul]
    refine sum_le_mem_of_le fun g hg_f => ?_
    have hg_mem := (List.mem_filter.mp hg_f).1
    have hg_cond := (List.mem_filter.mp hg_f).2
    rw [Bool.and_eq_true, beq_iff_eq] at hg_cond
    obtain ⟨_, hg_li, _⟩ := hpool g hg_mem (of_decide_eq_true hg_cond.1) hg_cond.2
    omega
  have hsub_sum :
      (gs.map (fun g => g.lastIdx + 1)).sum ≤
      ((st.groups.filter (fun x => (x.sc == r) && decide (gidLo ≤ x.groupId))).map
        (fun x => x.lastIdx + 1)).sum := by
    dsimp only [gs]
    rw [sum_filter_map_eq, sum_filter_map_eq]
    refine sum_le_mem_of_le fun g hg_mem => ?_
    cases hp1 : decide (g.groupId ∈ poolSmallGids) && (g.sc == r) with
    | false => simp
    | true =>
      rw [Bool.and_eq_true, beq_iff_eq] at hp1
      obtain ⟨hg_gid, _⟩ := hpool g hg_mem (of_decide_eq_true hp1.1) hp1.2
      simp [hp1.2, hg_gid]
  have hlen1 : gs.length ≤ 1 := by omega
  refine ⟨hlen1, ?_⟩
  cases hgs : gs with
  | nil => simp
  | cons g rest =>
    cases rest with
    | nil =>
      have hg_in : g ∈ gs := by rw [hgs]; exact List.mem_cons_self ..
      have hg_mem := (List.mem_filter.mp hg_in).1
      have hg_cond := (List.mem_filter.mp hg_in).2
      rw [Bool.and_eq_true, beq_iff_eq] at hg_cond
      obtain ⟨_, _, hg_cap⟩ := hpool g hg_mem (of_decide_eq_true hg_cond.1) hg_cond.2
      simpa using hg_cap
    | cons g2 rest2 =>
      rw [hgs] at hlen1
      simp at hlen1

/-- Exact byte sum (`290,816` B) of `maxSmallRootPhys` across the `10` retained small/medium root
    `mmap` size classes `isSwissRetainedRootSc` (`{16, 20, 21, 23, 24, 25, 28, 29, 32, 36}`). -/
theorem sum_swissRetainedRootSc_eq :
    (((List.range 39).filter isSwissRetainedRootSc).map maxSmallRootPhys).sum = 290816 := by
  decide

/-- Exact `mallocPhysCost 1024 = 180,224` B (`Stdout` `LineWriter` buffer allocation cost). -/
theorem mallocPhysCost_1024_eq :
    mallocPhysCost 1024 = 180224 := by
  decide

/-- Individual `maxSmallRootPhys` values on all `10` classes where `isSwissRetainedRootSc` holds. -/
theorem maxSmallRootPhys_retained_values :
    maxSmallRootPhys 16 = 4096 ∧
    maxSmallRootPhys 20 = 8192 ∧
    maxSmallRootPhys 21 = 4096 ∧
    maxSmallRootPhys 23 = 4096 ∧
    maxSmallRootPhys 24 = 16384 ∧
    maxSmallRootPhys 25 = 8192 ∧
    maxSmallRootPhys 28 = 32768 ∧
    maxSmallRootPhys 29 = 16384 ∧
    maxSmallRootPhys 32 = 65536 ∧
    maxSmallRootPhys 36 = 131072 := by
  decide

/-- `HASHBROWN_POOL_OVERHEAD = 524,288` B budget arithmetic:
    1. `sum_swissRetainedRootSc + 4096 (r = 23) + 4096 (1 meta_area) + 16384 (slack) + mallocPhysCost 1024 = 495,616 ≤ 524,288`;
    2. Even including up to `1` unqueued `2`-slot group in each `sc % 4 = 1` retained class
       `{21, 25, 29}` alongside `r = 23` (`4096 + 4096 + 8192 + 16384 = 32,768` B), the total is
       **identically** `524,288 = HASHBROWN_POOL_OVERHEAD`. -/
theorem hashbrown_pool_overhead_budget :
    (((List.range 39).filter isSwissRetainedRootSc).map maxSmallRootPhys).sum +
      4096 + 4096 + 16384 + mallocPhysCost 1024 ≤ HASHBROWN_POOL_OVERHEAD ∧
    (((List.range 39).filter isSwissRetainedRootSc).map maxSmallRootPhys).sum +
      (maxSmallRootPhys 21 + maxSmallRootPhys 23 + maxSmallRootPhys 25 + maxSmallRootPhys 29) +
      4096 + 16384 + mallocPhysCost 1024 = HASHBROWN_POOL_OVERHEAD := by
  decide

end VerifiedLibraries.Mallocng.Pure

end
