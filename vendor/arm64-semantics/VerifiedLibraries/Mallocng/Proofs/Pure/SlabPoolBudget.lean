/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPool

/-!
# Pure Budget, `sc = 63` Conservation, & Slab-Weight Primitives (`VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolBudget`)

Pure helper definitions and lemmas backing amortized `mallocng` slab pools:
1. `PureBlockKind` and `PurePoolBudget` (`MAX_TEMP_USED = 140`, `TEMP_SLACK = 172`) plus
   `.BudgetBounds` preservation across all allocation, growth-`realloc`, and `free` transitions.
2. `groupUserAllocReqs`, `liveMmapCapSum`, `liveMmapCount`, `liveUserAllocByteSum`, polymorphic
   duplicate-free group subset monotonicity `nodup_sub_filter_sum_le`, and exact `sc = 63` `mmap`
   bounds (`mmap63_phys_and_count_le_live` and `liveMmap_le_byteSum_and_totalCount`).
3. `smallB0Cnt`, small-class nesting parent tables (`Fin 9 × Fin 3`), and single-slot root-`mmap`
   (`28 ≤ sc < 48`) physical/weight bounds.

Imports **only** `ProofLib.Pure` and `VerifiedLibraries.Mallocng.Proofs.Pure.*`
(`pure-import-boundary`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng.Pure

/-! ## 1. Pure Block Classification & `PurePoolBudget` -/

/-- Maximum concurrent recycled (`.temp` / live-pool) allocations (`140` slots). -/
@[expose] def MAX_TEMP_USED : Nat := 140

/-- Per-class usage slack `32 + MAX_TEMP_USED = 172` (`32` new slab slots + `140` live recycled slots). -/
@[expose] def TEMP_SLACK : Nat := 172

/-- Pure classification of heap allocations (`.perm`, `.struct`, `.temp`). -/
inductive PureBlockKind where
  | perm
  | struct
  | temp
  deriving DecidableEq, Repr

/-- Exact worst-case `sizeClassStride sc` across `SlottedChoice req sc` (`0` when `req = 0` or
    `MMAP_THRESHOLD ≤ req`). -/
@[expose] def pureMaxSlottedStride (req : Nat) : Nat :=
  if req = 0 ∨ MMAP_THRESHOLD ≤ req then 0
  else
    let sc0 := sizeToClass req
    if sc0 < 32 ∧ sc0 % 2 = 0 ∧ sc0 ≠ 6 then
      Nat.max (sizeClassStride sc0) (sizeClassStride (sc0 + 1))
    else
      sizeClassStride sc0

/-- Exact worst-case `steadyRootSlotWeight sc` across `SlottedChoice req sc` (`0` when `req = 0`
    or `MMAP_THRESHOLD ≤ req`). -/
@[expose] def pureMaxSlottedWeight (req : Nat) : Nat :=
  if req = 0 ∨ MMAP_THRESHOLD ≤ req then 0
  else
    let sc0 := sizeToClass req
    if sc0 < 32 ∧ sc0 % 2 = 0 ∧ sc0 ≠ 6 then
      Nat.max (steadyRootSlotWeight sc0) (steadyRootSlotWeight (sc0 + 1))
    else
      steadyRootSlotWeight sc0

/-- Upper bound `pageAlignUp (req + 20) + 4096` on `g.physBytes` for an `sc = 63` `mmap`
    allocation (`0` when `req < MMAP_THRESHOLD`). -/
@[expose] def pureMmapPhysCap (req : Nat) : Nat :=
  if MMAP_THRESHOLD ≤ req then Arm64.Process.pageAlignUp (req + 20) + 4096 else 0

/-- `1` if `MMAP_THRESHOLD ≤ req` (`sc = 63`), else `0`. -/
@[expose] def pureMmapCountCost (req : Nat) : Nat :=
  if MMAP_THRESHOLD ≤ req then 1 else 0

/-- `1` if `1 ≤ req < MMAP_THRESHOLD` (`sc < 48`), else `0`. -/
@[expose] def pureSlottedCountCost (req : Nat) : Nat :=
  if 1 ≤ req ∧ req < MMAP_THRESHOLD then 1 else 0

theorem pureMmapPhysCap_le_linear (req : Nat) :
    pureMmapPhysCap req ≤ req + 8212 := by
  unfold pureMmapPhysCap Arm64.Process.pageAlignUp Arm64.Obj.pageSize
  split <;> omega

theorem pureMmapCountCost_le_one (req : Nat) :
    pureMmapCountCost req ≤ 1 := by
  unfold pureMmapCountCost; split <;> omega

theorem pureMaxSlottedWeight_le_bound (req : Nat) :
    pureMaxSlottedWeight req ≤ 524271 := by
  unfold pureMaxSlottedWeight
  by_cases hcond : req = 0 ∨ MMAP_THRESHOLD ≤ req
  · simp [hcond]
  · simp only [hcond, ↓reduceIte]
    have hlt : req < MMAP_THRESHOLD := by omega
    have hsc : sizeToClass req < 48 := sizeToClass_lt_48 hlt
    have hfin := (by decide : ∀ s : Fin 48,
      steadyRootSlotWeight s.val ≤ 524271 ∧
      (s.val < 32 → steadyRootSlotWeight (s.val + 1) ≤ 524271)) ⟨sizeToClass req, hsc⟩
    dsimp only [] at hfin
    split
    · next hb => exact Nat.max_le.mpr ⟨hfin.1, hfin.2 hb.1⟩
    · exact hfin.1

theorem pureMaxSlottedStride_le_bound (req : Nat) :
    pureMaxSlottedStride req ≤ 131056 := by
  unfold pureMaxSlottedStride
  by_cases hcond : req = 0 ∨ MMAP_THRESHOLD ≤ req
  · simp [hcond]
  · simp only [hcond, ↓reduceIte]
    have hlt : req < MMAP_THRESHOLD := by omega
    have hsc : sizeToClass req < 48 := sizeToClass_lt_48 hlt
    have hfin := (by decide : ∀ s : Fin 48,
      sizeClassStride s.val ≤ 131056 ∧
      (s.val < 32 → sizeClassStride (s.val + 1) ≤ 131056)) ⟨sizeToClass req, hsc⟩
    dsimp only [] at hfin
    split
    · next hb => exact Nat.max_le.mpr ⟨hfin.1, hfin.2 hb.1⟩
    · exact hfin.1

theorem slottedChoice_le_pureMax {req sc : Nat}
    (hpos : 1 ≤ req) (hlt : req < MMAP_THRESHOLD)
    (hch : SlottedChoice req sc) :
    sizeClassStride sc ≤ pureMaxSlottedStride req ∧
    slottedRootPhysWeight sc ≤ steadyRootSlotWeight sc ∧
    steadyRootSlotWeight sc ≤ pureMaxSlottedWeight req ∧
    pureSlottedCountCost req = 1 ∧
    pureMmapPhysCap req = 0 ∧
    pureMmapCountCost req = 0 := by
  have hle_wt : slottedRootPhysWeight sc ≤ steadyRootSlotWeight sc := by
    unfold steadyRootSlotWeight slottedRootPhysWeight
    by_cases e9 : sc = 9
    · subst e9; decide
    · by_cases e10 : sc = 10
      · subst e10; decide
      · by_cases e16 : sc = 16
        · subst e16; decide
        · simp [beq_false_of_ne e9, beq_false_of_ne e10, beq_false_of_ne e16]
  have hcond : ¬ (req = 0 ∨ MMAP_THRESHOLD ≤ req) := by omega
  have hsc_cost : pureSlottedCountCost req = 1 := by
    unfold pureSlottedCountCost; simp [hpos, hlt]
  have hmm_cap : pureMmapPhysCap req = 0 := by
    unfold pureMmapPhysCap; simp [show ¬ MMAP_THRESHOLD ≤ req by omega]
  have hmm_cnt : pureMmapCountCost req = 0 := by
    unfold pureMmapCountCost; simp [show ¬ MMAP_THRESHOLD ≤ req by omega]
  unfold pureMaxSlottedStride pureMaxSlottedWeight
  simp only [hcond, ↓reduceIte]
  unfold SlottedChoice at hch
  rcases hch with rfl | ⟨h32, hev, hne6, rfl⟩
  · split
    · exact ⟨Nat.le_max_left _ _, hle_wt, Nat.le_max_left _ _, hsc_cost, hmm_cap, hmm_cnt⟩
    · exact ⟨Nat.le_refl _, hle_wt, Nat.le_refl _, hsc_cost, hmm_cap, hmm_cnt⟩
  · split
    · exact ⟨Nat.le_max_right _ _, hle_wt, Nat.le_max_right _ _, hsc_cost, hmm_cap, hmm_cnt⟩
    · next hnot => exact False.elim (hnot ⟨h32, hev, hne6⟩)

/-- Pure 8-counter amortized pool budget tracking cumulative slotted allocations (`.perm` /
    `.struct`), live `sc = 63` `mmap` capacity/count, and live `.temp` block count. -/
structure PurePoolBudget where
  permSlottedCount    : Nat
  permSlottedStride   : Nat
  permSlottedWeight   : Nat
  structSlottedCount  : Nat
  structSlottedWeight : Nat
  mmapPhysCapSum      : Nat
  mmapCount           : Nat
  tempUsed            : Nat
  deriving DecidableEq, Repr

namespace PurePoolBudget

@[expose] def init : PurePoolBudget :=
  { permSlottedCount := 0
    permSlottedStride := 0
    permSlottedWeight := 0
    structSlottedCount := 0
    structSlottedWeight := 0
    mmapPhysCapSum := 0
    mmapCount := 0
    tempUsed := 0 }

@[expose] def PermValid (b : PurePoolBudget) : Prop :=
  b.permSlottedCount ≤ 2097152 ∧
  b.permSlottedStride ≤ 184549376 ∧
  b.permSlottedWeight ≤ 120000000

@[expose] def StructValid (b : PurePoolBudget) : Prop :=
  b.structSlottedCount ≤ 1024 ∧
  b.structSlottedWeight ≤ 68000000

/-- Whole-run cumulative and live `mmap` bounds maintained inside `SlabPoolStateInv`. -/
@[expose] def BudgetBounds (b : PurePoolBudget) : Prop :=
  b.PermValid ∧
  b.StructValid ∧
  b.tempUsed ≤ MAX_TEMP_USED ∧
  b.mmapPhysCapSum ≤ 680000000 ∧
  b.mmapCount ≤ 245

@[expose] def recordPerm (b : PurePoolBudget) (req : Nat) : PurePoolBudget :=
  { b with
    permSlottedCount := b.permSlottedCount + pureSlottedCountCost req
    permSlottedStride := b.permSlottedStride + pureMaxSlottedStride req
    permSlottedWeight := b.permSlottedWeight + pureMaxSlottedWeight req
    mmapPhysCapSum := b.mmapPhysCapSum + pureMmapPhysCap req
    mmapCount := b.mmapCount + pureMmapCountCost req }

@[expose] def recordStructAlloc (b : PurePoolBudget) (req : Nat) : PurePoolBudget :=
  { b with
    structSlottedCount := b.structSlottedCount + pureSlottedCountCost req
    structSlottedWeight := b.structSlottedWeight + pureMaxSlottedWeight req
    mmapPhysCapSum := b.mmapPhysCapSum + pureMmapPhysCap req
    mmapCount := b.mmapCount + pureMmapCountCost req }

@[expose] def recordStructRealloc (b : PurePoolBudget) (oldReq newReq : Nat) : PurePoolBudget :=
  { b with
    structSlottedCount := b.structSlottedCount + pureSlottedCountCost newReq
    structSlottedWeight := b.structSlottedWeight + pureMaxSlottedWeight newReq
    mmapPhysCapSum := b.mmapPhysCapSum + pureMmapPhysCap newReq - pureMmapPhysCap oldReq
    mmapCount := b.mmapCount + pureMmapCountCost newReq - pureMmapCountCost oldReq }

@[expose] def recordTempAlloc (b : PurePoolBudget) (req : Nat) : PurePoolBudget :=
  { b with
    mmapPhysCapSum := b.mmapPhysCapSum + pureMmapPhysCap req
    mmapCount := b.mmapCount + pureMmapCountCost req
    tempUsed := b.tempUsed + 1 }

@[expose] def recordFree (b : PurePoolBudget) (k : PureBlockKind) (req : Nat) : PurePoolBudget :=
  { b with
    mmapPhysCapSum := b.mmapPhysCapSum - pureMmapPhysCap req
    mmapCount := b.mmapCount - pureMmapCountCost req
    tempUsed := b.tempUsed - (if k == .temp then 1 else 0) }

@[simp] theorem recordStructAlloc_recordFree_eq_recordStructRealloc
    (b : PurePoolBudget) (oldReq newReq : Nat) :
    (b.recordStructAlloc newReq).recordFree .struct oldReq =
      b.recordStructRealloc oldReq newReq := rfl

theorem BudgetBounds_init : PurePoolBudget.init.BudgetBounds := by
  unfold BudgetBounds PermValid StructValid init MAX_TEMP_USED
  decide

theorem BudgetBounds_recordPerm {b : PurePoolBudget} {req : Nat}
    (hb : b.BudgetBounds)
    (hperm' : (b.recordPerm req).PermValid)
    (hbound :
      (req ≤ SLAB_REGIME1_MAX_REQ ∧ b.mmapPhysCapSum ≤ 280000000 ∧ b.mmapCount ≤ 120) ∨
      (req ≤ 100 * 2 ^ 20 ∧ b.mmapPhysCapSum ≤ 570000000 ∧ b.mmapCount ≤ 240)) :
    (b.recordPerm req).BudgetBounds := by
  rcases hb with ⟨_, hstr, htmp, _, _⟩
  refine ⟨hperm', hstr, htmp, ?_, ?_⟩
  · rcases hbound with ⟨hr, hc, _⟩ | ⟨hr, hc, _⟩ <;>
    (try unfold SLAB_REGIME1_MAX_REQ at hr
     unfold recordPerm pureMmapPhysCap Arm64.Process.pageAlignUp Arm64.Obj.pageSize at *;
     dsimp only []; split <;> omega)
  · rcases hbound with ⟨_, _, hmc⟩ | ⟨_, _, hmc⟩ <;>
    (unfold recordPerm pureMmapCountCost; dsimp only []; split <;> omega)

theorem BudgetBounds_recordStructAlloc {b : PurePoolBudget} {req : Nat}
    (hb : b.BudgetBounds)
    (hstr' : (b.recordStructAlloc req).StructValid)
    (hbound :
      (req ≤ SLAB_REGIME1_MAX_REQ ∧ b.mmapPhysCapSum ≤ 280000000 ∧ b.mmapCount ≤ 120) ∨
      (req ≤ 100 * 2 ^ 20 ∧ b.mmapPhysCapSum ≤ 570000000 ∧ b.mmapCount ≤ 240)) :
    (b.recordStructAlloc req).BudgetBounds := by
  rcases hb with ⟨hperm, _, htmp, _, _⟩
  refine ⟨hperm, hstr', htmp, ?_, ?_⟩
  · rcases hbound with ⟨hr, hc, _⟩ | ⟨hr, hc, _⟩ <;>
    (try unfold SLAB_REGIME1_MAX_REQ at hr
     unfold recordStructAlloc pureMmapPhysCap Arm64.Process.pageAlignUp Arm64.Obj.pageSize at *;
     dsimp only []; split <;> omega)
  · rcases hbound with ⟨_, _, hmc⟩ | ⟨_, _, hmc⟩ <;>
    (unfold recordStructAlloc pureMmapCountCost; dsimp only []; split <;> omega)

theorem BudgetBounds_recordTempAlloc {b : PurePoolBudget} {req : Nat}
    (hb : b.BudgetBounds)
    (htmp' : b.tempUsed + 1 ≤ MAX_TEMP_USED)
    (hbound :
      (req ≤ SLAB_REGIME1_MAX_REQ ∧ b.mmapPhysCapSum ≤ 280000000 ∧ b.mmapCount ≤ 120) ∨
      (req ≤ 100 * 2 ^ 20 ∧ b.mmapPhysCapSum ≤ 570000000 ∧ b.mmapCount ≤ 240)) :
    (b.recordTempAlloc req).BudgetBounds := by
  rcases hb with ⟨hperm, hstr, _, _, _⟩
  refine ⟨hperm, hstr, htmp', ?_, ?_⟩
  · rcases hbound with ⟨hr, hc, _⟩ | ⟨hr, hc, _⟩ <;>
    (try unfold SLAB_REGIME1_MAX_REQ at hr
     unfold recordTempAlloc pureMmapPhysCap Arm64.Process.pageAlignUp Arm64.Obj.pageSize at *;
     dsimp only []; split <;> omega)
  · rcases hbound with ⟨_, _, hmc⟩ | ⟨_, _, hmc⟩ <;>
    (unfold recordTempAlloc pureMmapCountCost; dsimp only []; split <;> omega)

theorem BudgetBounds_recordFree {b : PurePoolBudget} (k : PureBlockKind) (req : Nat)
    (hb : b.BudgetBounds) :
    (b.recordFree k req).BudgetBounds := by
  rcases hb with ⟨hperm, hstr, htmp, hcap, hcnt⟩
  refine ⟨hperm, hstr, ?_, ?_, ?_⟩
  · unfold recordFree; dsimp only []; split <;> omega
  · unfold recordFree; dsimp only []; omega
  · unfold recordFree; dsimp only []; omega

theorem BudgetBounds_recordStructRealloc {b : PurePoolBudget} {oldReq newReq : Nat}
    (hb : b.BudgetBounds)
    (hstr' : (b.recordStructRealloc oldReq newReq).StructValid)
    (hbound :
      (newReq ≤ SLAB_REGIME1_MAX_REQ ∧ b.mmapPhysCapSum ≤ 280000000 ∧ b.mmapCount ≤ 120) ∨
      (newReq ≤ 100 * 2 ^ 20 ∧ b.mmapPhysCapSum ≤ 570000000 ∧ b.mmapCount ≤ 240)) :
    (b.recordStructAlloc newReq).BudgetBounds ∧
    (b.recordStructRealloc oldReq newReq).BudgetBounds := by
  have hmid : (b.recordStructAlloc newReq).BudgetBounds :=
    BudgetBounds_recordStructAlloc hb hstr' hbound
  exact ⟨hmid, recordStructAlloc_recordFree_eq_recordStructRealloc b oldReq newReq ▸
    BudgetBounds_recordFree .struct oldReq hmid⟩

end PurePoolBudget

/-! ## 2. Live `sc = 63` `mmap` & Total Byte Accounting -/

/-- Extracts `some req` on `.userAlloc _ req _`, `none` otherwise. -/
@[expose] def slotUserAllocReq (sl : SlotStatus) : Option Nat :=
  match sl with
  | .userAlloc _ req _ => some req
  | _ => none

/-- Request byte sizes of all live `.userAlloc` slots in `g`. -/
@[expose] def groupUserAllocReqs (g : GroupDesc) : List Nat :=
  g.slots.filterMap slotUserAllocReq

theorem userAllocCount_eq_reqs_length (g : GroupDesc) :
    g.userAllocCount = (groupUserAllocReqs g).length := by
  unfold GroupDesc.userAllocCount groupUserAllocReqs
  induction g.slots with
  | nil => rfl
  | cons sl tl ih =>
    cases sl <;>
      simp only [List.map_cons, List.sum_cons, List.filterMap_cons, slotUserAllocCount,
        slotUserAllocReq, List.length_cons, ih] <;>
      omega

/-- Sum of `pureMmapPhysCap req` across all live `.userAlloc` slots in `sc = 63` groups. -/
@[expose] def liveMmapCapSum (st : MallocngState) : Nat :=
  ((st.groups.filter (fun g => g.sc == MMAP_SC)).map
    (fun g => ((groupUserAllocReqs g).map pureMmapPhysCap).sum)).sum

/-- Total live `.userAlloc` count in `sc = 63` groups. -/
@[expose] def liveMmapCount (st : MallocngState) : Nat :=
  ((st.groups.filter (fun g => g.sc == MMAP_SC)).map
    (fun g => (groupUserAllocReqs g).length)).sum

/-- Sum of request byte sizes across ALL live `.userAlloc` slots in `st`. -/
@[expose] def liveUserAllocByteSum (st : MallocngState) : Nat :=
  (st.groups.map (fun g => (groupUserAllocReqs g).sum)).sum

theorem mmap63UserAllocCount_eq_liveMmapCount (st : MallocngState) :
    mmap63UserAllocCount st = liveMmapCount st := by
  unfold mmap63UserAllocCount liveMmapCount
  congr 1
  apply List.map_congr_left
  intro g _; exact userAllocCount_eq_reqs_length g

theorem liveMmap_le_byteSum_and_totalCount (st : MallocngState) :
    liveMmapCapSum st ≤
      liveUserAllocByteSum st + 8212 * (st.groups.map (fun g => (groupUserAllocReqs g).length)).sum ∧
    liveMmapCount st ≤ (st.groups.map (fun g => (groupUserAllocReqs g).length)).sum := by
  have hgrp : ∀ rs : List Nat,
      (rs.map pureMmapPhysCap).sum ≤ rs.sum + 8212 * rs.length := by
    intro rs; induction rs with
    | nil => simp
    | cons r tl ih =>
      have hl := pureMmapPhysCap_le_linear r
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega
  unfold liveMmapCapSum liveUserAllocByteSum liveMmapCount
  suffices h : ∀ gs : List GroupDesc,
      (((gs.filter (fun g => g.sc == MMAP_SC)).map
        (fun g => ((groupUserAllocReqs g).map pureMmapPhysCap).sum)).sum ≤
        (gs.map (fun g => (groupUserAllocReqs g).sum)).sum +
          8212 * (gs.map (fun g => (groupUserAllocReqs g).length)).sum) ∧
      (((gs.filter (fun g => g.sc == MMAP_SC)).map
        (fun g => (groupUserAllocReqs g).length)).sum ≤
        (gs.map (fun g => (groupUserAllocReqs g).length)).sum) from h st.groups
  intro gs; induction gs with
  | nil => simp
  | cons g tl ih =>
    have hg := hgrp (groupUserAllocReqs g)
    by_cases hb : (g.sc == MMAP_SC) = true
    · simp only [List.filter_cons, hb, ↓reduceIte, List.map_cons, List.sum_cons, Nat.mul_add]
      omega
    · simp only [List.filter_cons, Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.sum_cons, Nat.mul_add]
      omega

private theorem nodup_remove_elem {α : Type} (f : α → Nat) (l1 : List α) (g : α) (l2 : List α)
    (hnd : ((l1 ++ g :: l2).map f).Nodup) :
    ((l1 ++ l2).map f).Nodup ∧ ∀ x ∈ l1 ++ l2, f x ≠ f g := by
  induction l1 with
  | nil =>
    simp only [List.nil_append, List.map_cons, List.nodup_cons] at hnd ⊢
    exact ⟨hnd.2, fun x hx heq => hnd.1 (heq ▸ List.mem_map_of_mem hx)⟩
  | cons a tl ih =>
    simp only [List.cons_append, List.map_cons, List.nodup_cons] at hnd ⊢
    obtain ⟨hnd_rem, hne_rem⟩ := ih hnd.2
    refine ⟨⟨fun hm => hnd.1 ?_, hnd_rem⟩, fun x hx => ?_⟩
    · rw [List.map_append, List.mem_append] at hm
      rw [List.map_append, List.map_cons, List.mem_append]
      exact hm.elim Or.inl fun h => Or.inr (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.mp hx with rfl | htl
      · intro heq; apply hnd.1
        rw [heq, List.map_append, List.map_cons, List.mem_append]
        exact Or.inr (List.mem_cons_self ..)
      · exact hne_rem x htl

/-- Polymorphic sum monotonicity across any duplicate-free group-ID injection. -/
theorem nodup_sub_filter_sum_le {gs' gs : List GroupDesc}
    (hnd' : (gs'.map GroupDesc.groupId).Nodup)
    (hnd : (gs.map GroupDesc.groupId).Nodup)
    (p : GroupDesc → Bool) (f : GroupDesc → Nat)
    (hsub : ∀ g' ∈ gs', ∃ g ∈ gs, g'.groupId = g.groupId ∧
      (p g' = true → p g = true ∧ f g' ≤ f g)) :
    ((gs'.filter p).map f).sum ≤ ((gs.filter p).map f).sum := by
  induction gs' generalizing gs with
  | nil => simp
  | cons g' tl' ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd'
    obtain ⟨hg'_notin, hnd_tl'⟩ := hnd'
    obtain ⟨g, hg_mem, hg_id, hpf⟩ := hsub g' (List.mem_cons_self ..)
    obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hg_mem
    obtain ⟨hnd_rem, _⟩ := nodup_remove_elem GroupDesc.groupId l1 g l2 hnd
    have hsub_rem : ∀ x' ∈ tl', ∃ x ∈ l1 ++ l2, x'.groupId = x.groupId ∧
        (p x' = true → p x = true ∧ f x' ≤ f x) := fun x' hx' => by
      obtain ⟨x, hx_mem, hx_id, hx_pf⟩ := hsub x' (List.mem_cons_of_mem _ hx')
      rw [List.mem_append] at hx_mem
      rcases hx_mem with h1 | hcons
      · exact ⟨x, List.mem_append_left l2 h1, hx_id, hx_pf⟩
      · rcases List.mem_cons.mp hcons with rfl | h2
        · exfalso; apply hg'_notin
          rw [hg_id, ← hx_id]; exact List.mem_map_of_mem hx'
        · exact ⟨x, List.mem_append_right l1 h2, hx_id, hx_pf⟩
    have hih := ih hnd_tl' hnd_rem hsub_rem
    have hsplit : (((l1 ++ g :: l2).filter p).map f).sum =
        (((l1 ++ l2).filter p).map f).sum + (if p g then f g else 0) := by
      simp only [List.filter_append, List.filter_cons, List.map_append, List.sum_append]
      cases p g <;> simp <;> omega
    rw [hsplit]
    by_cases hp' : p g' = true
    · obtain ⟨hpg, hfg⟩ := hpf hp'
      simp only [List.filter_cons, hp', hpg, ↓reduceIte, List.map_cons, List.sum_cons]
      omega
    · have hp'f : p g' = false := Bool.eq_false_iff.mpr hp'
      simp only [List.filter_cons, hp'f, Bool.false_eq_true, ↓reduceIte]
      omega

theorem nodup_sub_filter_len_le {gs' gs : List GroupDesc}
    (hnd' : (gs'.map GroupDesc.groupId).Nodup)
    (hnd : (gs.map GroupDesc.groupId).Nodup)
    (p : GroupDesc → Bool)
    (hsub : ∀ g' ∈ gs', ∃ g ∈ gs, g'.groupId = g.groupId ∧ (p g' = true → p g = true)) :
    (gs'.filter p).length ≤ (gs.filter p).length := by
  have hsum := nodup_sub_filter_sum_le hnd' hnd p (fun _ => 1)
    (fun g' hg' => let ⟨g, hm, hid, hp⟩ := hsub g' hg'
      ⟨g, hm, hid, fun ht => ⟨hp ht, Nat.le_refl 1⟩⟩)
  have h1 : ∀ xs : List GroupDesc, ((xs.filter p).map (fun _ => 1)).sum = (xs.filter p).length := by
    intro xs; induction (xs.filter p) with
    | nil => rfl
    | cons _ _ ih => simp [ih]; omega
  rw [h1, h1] at hsum
  exact hsum

/-- Under `MallocngStateInv`, `PoolStructInv`, and `MMAP_THRESHOLD ≤ req` on `sc = 63` user
    allocations, every `sc = 63` group holds a single live `.userAlloc` whose `pureMmapPhysCap`
    upper-bounds `g.physBytes`. -/
theorem mmap63_phys_and_count_le_live {st : MallocngState}
    (hinv : MallocngStateInv st)
    (hpool : PoolStructInv st)
    (hmmap_ge : ∀ g ∈ st.groups, g.sc = MMAP_SC → ∀ req ∈ groupUserAllocReqs g, MMAP_THRESHOLD ≤ req) :
    mmap63PhysUsed st ≤ liveMmapCapSum st ∧
    (st.groups.filter (fun g => g.sc == MMAP_SC)).length = liveMmapCount st := by
  have hgwf : ∀ g ∈ st.groups, GroupWf st g :=
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hper_group : ∀ g ∈ st.groups, g.sc = MMAP_SC →
      g.physBytes ≤ ((groupUserAllocReqs g).map pureMmapPhysCap).sum ∧
      (groupUserAllocReqs g).length = 1 := by
    intro g hg h63
    have hgw := hgwf g hg
    have hli0 : g.lastIdx = 0 := (hgw.2.2.2.2.2.2.2.2.2.1 h63).1
    have hlen1 : g.slots.length = 1 := by
      have := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
    have hnfree : g.isAllFree = false := by
      cases haf : g.isAllFree with
      | false => rfl
      | true =>
        have hlt39 := (hpool.all_free_ring g hg haf).2.2.2.1
        unfold MMAP_SC at h63; omega
    have h0 : 0 < g.slots.length := by omega
    have hslot_wf := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 0 h0
    dsimp only [] at hslot_wf
    obtain ⟨sl0, hsl_eq⟩ : ∃ sl0, g.slots = [sl0] := by
      cases hs : g.slots with
      | nil => simp [hs] at hlen1
      | cons a tl =>
        cases tl with
        | nil => exact ⟨a, rfl⟩
        | cons _ _ => simp [hs] at hlen1
    have hget0 : g.slots[0]'h0 = sl0 := by simp [hsl_eq]
    rw [hget0] at hslot_wf
    cases sl0 with
    | free o =>
      exfalso
      have haf : g.isAllFree = true := (GroupDesc.isAllFree_eq_true_iff hgw).mpr fun sl hsl => by
        rw [hsl_eq] at hsl
        rcases List.mem_singleton.mp hsl with rfl
        trivial
      rw [haf] at hnfree; cases hnfree
    | nestedGroup c r o =>
      exfalso
      have hlt48 := hslot_wf.2.1
      unfold MMAP_SC at h63; omega
    | userAlloc aid req off =>
      obtain ⟨_, _, hoff255, hfit, _, hslack⟩ := hslot_wf
      have hslack4096 := hslack h63
      have hreq_mem : req ∈ groupUserAllocReqs g := by
        simp [groupUserAllocReqs, hsl_eq, slotUserAllocReq]
      have hge_th : MMAP_THRESHOLD ≤ req := hmmap_ge g hg h63 req hreq_mem
      have hreqs_eq : groupUserAllocReqs g = [req] := by
        simp [groupUserAllocReqs, hsl_eq, slotUserAllocReq]
      rw [hreqs_eq]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_singleton,
        and_true]
      unfold GroupDesc.physBytes pureMmapPhysCap Arm64.Process.pageAlignUp Arm64.Obj.pageSize
      simp only [hge_th, ↓reduceIte]
      omega
  unfold mmap63PhysUsed liveMmapCapSum liveMmapCount
  have haux : ∀ gs : List GroupDesc, (∀ g ∈ gs, g ∈ st.groups) →
      (((gs.filter (fun g => g.sc == MMAP_SC)).map GroupDesc.physBytes).sum ≤
        ((gs.filter (fun g => g.sc == MMAP_SC)).map
          (fun g => ((groupUserAllocReqs g).map pureMmapPhysCap).sum)).sum ∧
       (gs.filter (fun g => g.sc == MMAP_SC)).length =
        ((gs.filter (fun g => g.sc == MMAP_SC)).map
          (fun g => (groupUserAllocReqs g).length)).sum) := by
    intro gs hsub
    induction gs with
    | nil => simp
    | cons g tl ih =>
      obtain ⟨ih1, ih2⟩ := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
      by_cases hb : (g.sc == MMAP_SC) = true
      · obtain ⟨hp_le, hl_eq⟩ := hper_group g (hsub g (List.mem_cons_self ..)) (beq_iff_eq.mp hb)
        simp only [List.filter_cons, hb, ↓reduceIte, List.map_cons, List.sum_cons,
          List.length_cons, hl_eq]
        omega
      · have hbf : (g.sc == MMAP_SC) = false := Bool.eq_false_iff.mpr hb
        simp [hbf, ih1, ih2]
  exact haux st.groups (fun _ h => h)

/-! ## 3. Small-Class Nesting Tables & Single-Slot `28 ≤ sc` Root-`mmap` Bounds -/

/-- Steady-state (`4 * b0 ≤ inUse`) slot count `small_cnt_tab[sc][0]` for `sc ≤ 8`. -/
@[expose] def smallB0Cnt (sc : Nat) : Nat :=
  (smallCntTabBytes.getD (3 * sc) 0#8).toNat

private theorem small_nested_table_fin (s : Fin 9) (j : Fin 3) :
    let cnt := (smallCntTabBytes.getD (3 * s.val + j.val) 0#8).toNat
    4 ≤ cnt ∧ cnt ≤ 31 ∧
    992 ≤ cnt * steadyRootSlotWeight s.val ∧
    (cnt * sizeClassStride s.val + 16 ≤ 2048 →
      let p := sizeToClass (cnt * sizeClassStride s.val + 12)
      (p = 15 ∨ p = 19 ∨ p = 23) ∧
      (s.val ≤ 6 → cnt = smallB0Cnt s.val →
        p = (if s.val = 0 then 15 else if s.val ≤ 2 then 19 else 23)) ∧
      (steadyRootSlotWeight p / cnt ≤ steadyRootSlotWeight s.val ∨
        (cnt ≠ smallB0Cnt s.val ∧ s.val ≤ 6 ∧ p = 19))) := by
  revert s j; decide

/-- Exact slot-count, weight, and parent-class (`{15, 19, 23}`) bounds for every `small_cnt_tab`
    entry `(sc ≤ 8, j < 3)`. -/
theorem small_nested_table_bounds {sc j : Nat} (hsc : sc ≤ 8) (hj : j < 3) :
    let cnt := (smallCntTabBytes.getD (3 * sc + j) 0#8).toNat
    4 ≤ cnt ∧ cnt ≤ 31 ∧
    992 ≤ cnt * steadyRootSlotWeight sc ∧
    (cnt * sizeClassStride sc + 16 ≤ 2048 →
      let p := sizeToClass (cnt * sizeClassStride sc + 12)
      (p = 15 ∨ p = 19 ∨ p = 23) ∧
      (sc ≤ 6 → cnt = smallB0Cnt sc →
        p = (if sc = 0 then 15 else if sc ≤ 2 then 19 else 23))) := by
  obtain ⟨h4, h31, h992, hfit_imp⟩ := small_nested_table_fin ⟨sc, by omega⟩ ⟨j, hj⟩
  dsimp only [] at h4 h31 h992 hfit_imp ⊢
  exact ⟨h4, h31, h992, fun hfit => ⟨(hfit_imp hfit).1, (hfit_imp hfit).2.1⟩⟩

/-- Single-slot (`cnt' = 1`) root `mmap` at `28 ≤ sc < 48` (`req + 4 ≤ sizeClassStride sc`) has
    `pageAlignUp (req + 20) ≤ steadyRootSlotWeight sc` and `8192 ≤ steadyRootSlotWeight sc`. -/
theorem single_slot_root_ge28_bounds {sc req : Nat}
    (h28 : 28 ≤ sc) (h48 : sc < 48) (hfit : req + 4 ≤ sizeClassStride sc) :
    Arm64.Process.pageAlignUp (req + 20) ≤ steadyRootSlotWeight sc ∧
    8192 ≤ steadyRootSlotWeight sc := by
  have hfin : 4672 ≤ sizeClassStride sc ∧ steadyRootSlotWeight sc = 2 * sizeClassStride sc :=
    (by decide : ∀ s : Fin 48, 28 ≤ s.val →
      4672 ≤ sizeClassStride s.val ∧ steadyRootSlotWeight s.val = 2 * sizeClassStride s.val)
      ⟨sc, h48⟩ h28
  rw [hfin.2]
  unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize
  omega

end VerifiedLibraries.Mallocng.Pure

end
