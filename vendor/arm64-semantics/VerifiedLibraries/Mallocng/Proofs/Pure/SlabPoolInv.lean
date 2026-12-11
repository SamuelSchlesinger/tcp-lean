/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolPaid

/-!
# Pure Amortized `SlabPoolStateInv`, Headroom, & Slotted Allocation (`VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolInv`)

Defines the `SlabPoolBounds`-parametric amortized allocator state invariant `SlabPoolStateInv`
(`.perm` / `.struct` / `.temp` ghost-map `tempTable` pool with `MAX_TEMP_USED = 140`), proves
initial witness, headroom (`pre_call_headroom`, `final_rebudget`), shared list/group transition
helpers, and the slotted (`sc < 48`) allocation transition `SlabPoolStateInv_alloc_slotted`.

Imports **only** `ProofLib.Pure` and `VerifiedLibraries.Mallocng.Proofs.Pure.*`
(`pure-import-boundary`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng.Pure

/-! ## 1. `SlabPoolStateInv`, Initial Witness, & Budget Sufficiency -/

theorem inv_group_nodup {st : MallocngState} (hinv : MallocngStateInv st) :
    (st.groups.map GroupDesc.groupId).Nodup :=
  hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem inv_group_wf {st : MallocngState} (hinv : MallocngStateInv st) :
    ∀ g ∈ st.groups, GroupWf st g :=
  hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem inv_allUserAllocIds_nodup {st : MallocngState} (hinv : MallocngStateInv st) :
    (allUserAllocIds st).Nodup :=
  hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1

@[expose] def PurePoolBudget.recordAlloc (b : PurePoolBudget) (k : PureBlockKind) (req : Nat) : PurePoolBudget :=
  match k with
  | .perm => b.recordPerm req
  | .struct => b.recordStructAlloc req
  | .temp => b.recordTempAlloc req

@[simp] theorem PurePoolBudget.recordAlloc_perm (b : PurePoolBudget) (req : Nat) :
    b.recordAlloc .perm req = b.recordPerm req := rfl
@[simp] theorem PurePoolBudget.recordAlloc_struct (b : PurePoolBudget) (req : Nat) :
    b.recordAlloc .struct req = b.recordStructAlloc req := rfl
@[simp] theorem PurePoolBudget.recordAlloc_temp (b : PurePoolBudget) (req : Nat) :
    b.recordAlloc .temp req = b.recordTempAlloc req := rfl

@[expose] def tempTableAlloc (tempTable : Nat → Option (List (BitVec 8))) (k : PureBlockKind) (allocId : Nat) :
    Nat → Option (List (BitVec 8)) :=
  match k with
  | .temp => fun k' => if k' = allocId then some [1#8] else tempTable k'
  | .perm | .struct => tempTable

@[simp] theorem tempTableAlloc_perm (t : Nat → Option (List (BitVec 8))) (aid : Nat) :
    tempTableAlloc t .perm aid = t := rfl
@[simp] theorem tempTableAlloc_struct (t : Nat → Option (List (BitVec 8))) (aid : Nat) :
    tempTableAlloc t .struct aid = t := rfl
@[simp] theorem tempTableAlloc_temp (t : Nat → Option (List (BitVec 8))) (aid : Nat) :
    tempTableAlloc t .temp aid = (fun k' => if k' = aid then some [1#8] else t k') := rfl

@[expose] def tempTableRetire (tempTable : Nat → Option (List (BitVec 8))) (allocId : Nat) :
    Nat → Option (List (BitVec 8)) :=
  fun k' => if k' = allocId then some [] else tempTable k'

/-- Inductive amortized allocator state invariant parameterized by `cfg : SlabPoolBounds`, pairing
    `PurePoolBudget` and ghost `tempTable` with `MallocngState` and open
    `(physAvail, physExtra, slotsAvail, slotsExtra)`. -/
structure SlabPoolStateInv (cfg : SlabPoolBounds) (b : PurePoolBudget)
    (tempTable : Nat → Option (List (BitVec 8))) (st : MallocngState)
    (physAvail physExtra slotsAvail slotsExtra : Nat) : Prop where
  budget_bounds : b.BudgetBounds
  state_inv : MallocngStateInv st
  pool_inv : PoolStructInv st
  phys_conserved : cfg.physInit ≤ physAvail + physExtra + heapPhysUsed st
  slots_conserved : cfg.slotsInit ≤ slotsAvail + slotsExtra + heapSlotsUsed st
  meta_areas_le : st.metaAreas.length ≤ 2200
  root_valid : ∀ g ∈ st.groups, RootGroupValid g
  small_nested_valid : ∀ g ∈ st.groups, SmallNestedChildValid st g
  med_nested_le : ∀ c, 9 ≤ c → c ≤ 19 → nestedSlotsAtSc st c ≤ 159
  cold_root_le : ∀ c < 48, coldRootSlotsAt st c ≤ if 9 ≤ c ∧ c ≤ 27 then 159 else 0
  cold_small_le : ∀ c ≤ 8, coldSmallNestedSlotsAt st c ≤ if 1 ≤ c then 154 else 0
  slotted_req_lt : ∀ g ∈ st.groups, g.sc < 48 → ∀ req ∈ groupUserAllocReqs g, req < MMAP_THRESHOLD
  mmap63_req_ge : ∀ g ∈ st.groups, g.sc = MMAP_SC → ∀ req ∈ groupUserAllocReqs g, MMAP_THRESHOLD ≤ req
  live_mmap_cap : liveMmapCapSum st ≤ b.mmapPhysCapSum
  live_mmap_cnt : liveMmapCount st ≤ b.mmapCount
  temp_dom : ∀ aid, (tempTable aid).isSome = true → aid < st.nextAllocId
  temp_live_subset : ∀ aid ∈ allUserAllocIds st, (tempTable aid).isSome = true → tempTable aid = some [1#8]
  temp_witness : ∃ tempIds : List Nat,
    tempIds.Nodup ∧ tempIds.length = b.tempUsed ∧
    (∀ aid, tempTable aid = some [1#8] ↔ aid ∈ tempIds)
  paid_witness : ∃ paid : List Nat,
    paid.length = 48 ∧
    paid.sum ≤ b.permSlottedCount + b.structSlottedCount ∧
    paidWeightSum paid ≤ b.permSlottedWeight + b.structSlottedWeight ∧
    (∀ c < 48, nonTempUserAllocSlotsAt st tempTable c ≤ paid.getD c 0) ∧
    (∀ c < 48, usageAtSc st c ≤ paid.getD c 0 + nestedParentCap paid c + 172)

/-- @[inv_witness SlabPoolStateInv reachable]
    Initial `.bss` `MallocngState.empty` satisfies `SlabPoolStateInv cfg` at `PurePoolBudget.init`. -/
theorem SlabPoolStateInv_init (cfg : SlabPoolBounds) {brk0 : BitVec 64}
    {physAvail physExtra slotsAvail slotsExtra : Nat}
    (hmin : PURE_MMAP_MIN_ADDR ≤ brk0.toNat)
    (hlim : brk0.toNat + 2 ^ 40 ≤ PURE_USER_VA_LIMIT)
    (hphys : cfg.physInit ≤ physAvail + physExtra)
    (hslots : cfg.slotsInit ≤ slotsAvail + slotsExtra) :
    SlabPoolStateInv cfg PurePoolBudget.init (fun _ => none) (.empty brk0)
      physAvail physExtra slotsAvail slotsExtra where
  budget_bounds := PurePoolBudget.BudgetBounds_init
  state_inv := MallocngStateInv_init hmin hlim
  pool_inv := PoolStructInv_empty brk0
  phys_conserved := by simp [heapUsed_empty]; omega
  slots_conserved := by simp [heapUsed_empty]; omega
  meta_areas_le := by simp [MallocngState.empty]
  root_valid := by intro _ hg; simp [MallocngState.empty] at hg
  small_nested_valid := by intro _ hg; simp [MallocngState.empty] at hg
  med_nested_le := by intro _ _ _; simp [nestedSlotsAtSc, MallocngState.empty]
  cold_root_le := by intro _ _; simp [coldRootSlotsAt, MallocngState.empty]
  cold_small_le := by intro _ _; simp [coldSmallNestedSlotsAt, MallocngState.empty]
  slotted_req_lt := by intro _ hg; simp [MallocngState.empty] at hg
  mmap63_req_ge := by intro _ hg; simp [MallocngState.empty] at hg
  live_mmap_cap := by simp [liveMmapCapSum, MallocngState.empty, PurePoolBudget.init]
  live_mmap_cnt := by simp [liveMmapCount, MallocngState.empty, PurePoolBudget.init]
  temp_dom := by intro _ hs; simp at hs
  temp_live_subset := by intro _ hm; simp [allUserAllocIds, MallocngState.empty] at hm
  temp_witness := ⟨[], List.nodup_nil, rfl, fun _ => by simp⟩
  paid_witness := ⟨List.replicate 48 0, by simp, by simp [PurePoolBudget.init],
    by rw [paidWeightSum_replicate_zero]; exact Nat.le_refl 0,
    fun _ _ => by simp [nonTempUserAllocSlotsAt, userAllocIdsAt, MallocngState.empty],
    fun _ _ => by simp [usageAtSc, MallocngState.empty]⟩

theorem SlabPoolStateInv.shiftMono (cfg : SlabPoolBounds) (b : PurePoolBudget)
    (tempTable : Nat → Option (List (BitVec 8))) :
    ∀ (st : MallocngState) (pa1 pa2 pe sa1 sa2 se : Nat),
      pa2 ≤ pa1 → sa2 ≤ sa1 →
      SlabPoolStateInv cfg b tempTable st pa1 pe sa1 se →
      SlabPoolStateInv cfg b tempTable st pa2 (pa1 - pa2 + pe) sa2 (sa1 - sa2 + se) := by
  intro st pa1 pa2 pe sa1 sa2 se _ _ h
  exact { h with
    phys_conserved := by have := h.phys_conserved; omega
    slots_conserved := by have := h.slots_conserved; omega }

theorem SlabPoolStateInv.of_budget_sum_le {cfg : SlabPoolBounds} {b : PurePoolBudget}
    {tempTable : Nat → Option (List (BitVec 8))} {st : MallocngState}
    {pa1 pe1 sa1 se1 pa2 pe2 sa2 se2 : Nat}
    (h : SlabPoolStateInv cfg b tempTable st pa1 pe1 sa1 se1)
    (hpa : pa1 + pe1 ≤ pa2 + pe2) (hsa : sa1 + se1 ≤ sa2 + se2) :
    SlabPoolStateInv cfg b tempTable st pa2 pe2 sa2 se2 :=
  { h with
    phys_conserved := Nat.le_trans h.phys_conserved (by omega)
    slots_conserved := Nat.le_trans h.slots_conserved (by omega) }

theorem SlabPoolStateInv.rebudget_zero {cfg : SlabPoolBounds} {b : PurePoolBudget}
    {tempTable : Nat → Option (List (BitVec 8))} {st : MallocngState} {pa pe sa se : Nat}
    (h : SlabPoolStateInv cfg b tempTable st pa pe sa se) :
    SlabPoolStateInv cfg b tempTable st 0 (pa + pe) 0 (sa + se) :=
  h.of_budget_sum_le (by omega) (by omega)

theorem SlabPoolStateInv.tempTable_none_of_ge_nextAllocId {cfg : SlabPoolBounds} {b : PurePoolBudget}
    {tempTable : Nat → Option (List (BitVec 8))} {st : MallocngState}
    {pa pe sa se allocId : Nat}
    (h : SlabPoolStateInv cfg b tempTable st pa pe sa se)
    (hge : st.nextAllocId ≤ allocId) :
    tempTable allocId = none := by
  cases ht : tempTable allocId with
  | none => rfl
  | some _ => have := h.temp_dom allocId (by simp [ht]); omega

theorem SlabPoolStateInv.liveTempCount_le {cfg : SlabPoolBounds} {b : PurePoolBudget}
    {tempTable : Nat → Option (List (BitVec 8))} {st : MallocngState} {pa pe sa se : Nat}
    (h : SlabPoolStateInv cfg b tempTable st pa pe sa se) :
    liveTempCount st tempTable ≤ b.tempUsed := by
  obtain ⟨tempIds, _, hlen_t, hiff_t⟩ := h.temp_witness
  rw [← hlen_t]
  refine nodup_len_le_of_sub
    (nodup_filter_of_nodup _ (inv_allUserAllocIds_nodup h.state_inv)) fun aid hm => ?_
  obtain ⟨hmem, hsome⟩ := List.mem_filter.mp hm
  exact (hiff_t aid).mp (h.temp_live_subset aid hmem hsome)

theorem SlabPoolStateInv.mmap63_bounds {cfg : SlabPoolBounds} {b : PurePoolBudget}
    {tempTable : Nat → Option (List (BitVec 8))} {st : MallocngState} {pa pe sa se : Nat}
    (h : SlabPoolStateInv cfg b tempTable st pa pe sa se) :
    mmap63PhysUsed st ≤ b.mmapPhysCapSum ∧
    (st.groups.filter (fun g => g.sc == MMAP_SC)).length ≤ b.mmapCount := by
  obtain ⟨h1, h2⟩ := mmap63_phys_and_count_le_live h.state_inv h.pool_inv h.mmap63_req_ge
  exact ⟨Nat.le_trans h1 h.live_mmap_cap, h2 ▸ h.live_mmap_cnt⟩

theorem SlabPoolStateInv.slabBounds {cfg : SlabPoolBounds} {b : PurePoolBudget}
    {tempTable : Nat → Option (List (BitVec 8))} {st : MallocngState} {pa pe sa se : Nat}
    (h : SlabPoolStateInv cfg b tempTable st pa pe sa se) :
    slottedRootPhysUsed st ≤ 515000000 ∧
    slottedMappedGroupCount st ≤ 52000 ∧
    st.groups.length ≤ 180000 := by
  obtain ⟨paid, _, hp_sum, hp_wt, _, hu⟩ := h.paid_witness
  obtain ⟨⟨hp_c, _, hp_w⟩, ⟨hs_c, hs_w⟩, _, _, hm_c⟩ := h.budget_bounds
  obtain ⟨_, hm_len⟩ := h.mmap63_bounds
  exact slabBounds_of_paidUserSlots h.state_inv h.pool_inv h.root_valid h.small_nested_valid
    h.med_nested_le h.cold_root_le h.cold_small_le hu (by omega) (by omega) (by omega)

theorem SlabPoolStateInv.to_slabPoolInv_of_caps {cfg : SlabPoolBounds} {b : PurePoolBudget}
    {tempTable : Nat → Option (List (BitVec 8))} {st : MallocngState} {pa pe sa se : Nat}
    (h : SlabPoolStateInv cfg b tempTable st pa pe sa se)
    (hcap_ma : 2200 ≤ cfg.maxMetaAreas)
    (hcap_phys : 515000000 ≤ cfg.maxSlottedPhys)
    (hcap_map : 52000 ≤ cfg.maxSlottedMappedGroups)
    (hcap_comb : 54200 ≤ cfg.maxMetaPlusSlottedMapped) :
    SlabPoolInv cfg st (pa + pe) (sa + se) := by
  obtain ⟨paid, _, hp_sum, hp_wt, _, hu⟩ := h.paid_witness
  obtain ⟨⟨hp_c, _, hp_w⟩, ⟨hs_c, hs_w⟩, _, _, hm_c⟩ := h.budget_bounds
  obtain ⟨_, hm_len⟩ := h.mmap63_bounds
  exact slabPoolInv_of_paidUserSlots_of_caps h.state_inv h.pool_inv h.phys_conserved h.slots_conserved
    h.meta_areas_le hcap_ma hcap_phys hcap_map hcap_comb h.root_valid h.small_nested_valid
    h.med_nested_le h.cold_root_le h.cold_small_le hu (by omega) (by omega) (by omega)

theorem SlabPoolStateInv.to_slabPoolInv {b : PurePoolBudget}
    {tempTable : Nat → Option (List (BitVec 8))} {st : MallocngState} {pa pe sa se : Nat}
    (h : SlabPoolStateInv DEFAULT_SLAB_BOUNDS b tempTable st pa pe sa se) :
    SlabPoolInv DEFAULT_SLAB_BOUNDS st (pa + pe) (sa + se) :=
  h.to_slabPoolInv_of_caps (by decide) (by decide) (by decide) (by decide)

/-- Pre-call `.gib2` request-size and open `(pa + pe, sa + se)` headroom across both whole-run
    regimes (`req ≤ 256 MiB` under `mmapPhysCapSum ≤ 280,000,000`, or `req ≤ 200 MiB` under
    `mmapPhysCapSum ≤ 570,000,000`), plus `metaAllocShift ≤ 17` whenever `st.availMetaAreas = 0`. -/
theorem SlabPoolStateInv.pre_call_headroom {b : PurePoolBudget}
    {tempTable : Nat → Option (List (BitVec 8))} {st : MallocngState} {pa pe sa se : Nat}
    (h : SlabPoolStateInv DEFAULT_SLAB_BOUNDS b tempTable st pa pe sa se) :
    (∀ req,
      ((req ≤ SLAB_REGIME1_MAX_REQ ∧ b.mmapPhysCapSum ≤ 280000000 ∧ b.mmapCount ≤ 120) ∨
       (req ≤ SLAB_REGIME2_MAX_REQ ∧ b.mmapPhysCapSum ≤ 570000000 ∧ b.mmapCount ≤ 240)) →
        req ≤ 2 ^ 30 ∧ req ≤ MAX_MALLOC_REQ ∧
        mmapAllocPageBytes req 4080 ≤ GIB2_SLOT_BYTES ∧
        mallocPhysCost req ≤ reallocPhysCost req ∧
        mallocSlotsCost req ≤ reallocSlotsCost req ∧
        reallocPhysCost req ≤ pa + pe ∧ reallocSlotsCost req ≤ sa + se) ∧
    (st.availMetaAreas = 0 →
      st.metaAllocShift ≤ 17 ∧
      4096 * 2 ^ (st.metaAllocShift + 1) ≤ 2 ^ 30 ∧
      4096 * 2 ^ (st.metaAllocShift + 1) < GIB2_SLOT_BYTES) := by
  obtain ⟨h1, h2, h3⟩ := default_slabPool_budget_sufficient h.to_slabPoolInv
  obtain ⟨hm_phys, hm_cnt⟩ := h.mmap63_bounds
  refine ⟨fun req hreg => ?_, h3⟩
  have hreq_268 : req ≤ 268435456 := by
    rcases hreg with ⟨hr, _, _⟩ | ⟨hr, _, _⟩ <;>
      (unfold SLAB_REGIME1_MAX_REQ SLAB_REGIME2_MAX_REQ at *; omega)
  have hmax : MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
  have hslot : mmapAllocPageBytes req 4080 ≤ GIB2_SLOT_BYTES := by
    unfold mmapAllocPageBytes GIB2_SLOT_BYTES Arm64.Process.pageAlignUp Arm64.Obj.pageSize
    exact Nat.le_trans (Nat.div_mul_le_self _ 4096) (by omega)
  rcases hreg with ⟨hr, _, _⟩ | ⟨hr, _, _⟩
  · obtain ⟨m1, m2, m3, m4⟩ := h1 req hr (by omega) (by omega)
    exact ⟨by omega, by omega, hslot, m1, m2, by omega, by omega⟩
  · obtain ⟨m1, m2, m3, m4⟩ := h2 req hr (by omega) (by omega)
    exact ⟨by omega, by omega, hslot, m1, m2, by omega, by omega⟩

/-- Parametric post-run / arbitrary-state rebudget headroom for any `cfg : SlabPoolBounds`. -/
theorem SlabPoolStateInv.final_rebudget_of_cfg {cfg : SlabPoolBounds} {b : PurePoolBudget}
    {tempTable : Nat → Option (List (BitVec 8))} {st : MallocngState}
    {pa pe sa se physNeed slotsNeed : Nat}
    (h : SlabPoolStateInv cfg b tempTable st pa pe sa se)
    (hphys_fit : 1204011200 + physNeed ≤ cfg.physInit)
    (hslots_fit : 108890 + slotsNeed ≤ cfg.slotsInit) :
    physNeed ≤ pa + pe ∧ slotsNeed ≤ sa + se ∧
    ∃ pe2 se2, physNeed + pe2 = pa + pe ∧ slotsNeed + se2 = sa + se := by
  obtain ⟨hp_part, hs_part⟩ := heapUsed_partition_of_inv h.state_inv
  have hs_part' : heapSlotsUsed st = 2 * st.metaAreas.length +
      2 * slottedMappedGroupCount st +
      2 * (st.groups.filter (fun g => g.sc == MMAP_SC)).length := hs_part
  have ⟨hsl_phys, hsl_map, _⟩ := h.slabBounds
  have ⟨hm_phys, hm_cnt⟩ := h.mmap63_bounds
  have ⟨_, _, _, hb_cap, hb_cnt⟩ := h.budget_bounds
  have hma := h.meta_areas_le
  have hpc := h.phys_conserved
  have hsc := h.slots_conserved
  exact ⟨by omega, by omega, pa + pe - physNeed, sa + se - slotsNeed, by omega, by omega⟩

/-- Post-run / arbitrary-state `64 MiB` (`67,108,864` B) and `64` `.gib2` `vaSlots` headroom
    under `DEFAULT_SLAB_BOUNDS`. -/
theorem SlabPoolStateInv_final_rebudget {b : PurePoolBudget}
    {tempTable : Nat → Option (List (BitVec 8))} {st : MallocngState} {pa pe sa se : Nat}
    (h : SlabPoolStateInv DEFAULT_SLAB_BOUNDS b tempTable st pa pe sa se) :
    67108864 ≤ pa + pe ∧ 64 ≤ sa + se ∧
    ∃ pe2 se2, 67108864 + pe2 = pa + pe ∧ 64 + se2 = sa + se :=
  h.final_rebudget_of_cfg (by decide) (by decide)

abbrev SlabPoolStateInv.final_rebudget := @SlabPoolStateInv_final_rebudget

/-! ## 2. Shared Structural, Filter, & `tempTable` Transition Helpers -/

theorem filter_set_false {α : Type} (p : α → Bool) :
    ∀ (xs : List α) {i : Nat} (hi : i < xs.length) (y : α),
      p (xs[i]'hi) = false → p y = false → (xs.set i y).filter p = xs.filter p
  | [], _, hi, _, _, _ => nomatch hi
  | _ :: tl, 0, _, _, hx, hy => by dsimp only [List.getElem_cons_zero] at hx; simp [List.set, List.filter, hx, hy]
  | x :: tl, i + 1, hi, y, hx, hy => by
    dsimp only [List.set, List.filter, List.getElem_cons_succ] at hx ⊢
    rw [filter_set_false p tl (Nat.lt_of_succ_lt_succ hi) y hx hy]

theorem filter_set_true_sum {α : Type} (p : α → Bool) (f : α → Nat) :
    ∀ (xs : List α) {i : Nat} (hi : i < xs.length) (y : α),
      p (xs[i]'hi) = true → p y = true →
      (((xs.set i y).filter p).map f).sum + f (xs[i]'hi) = ((xs.filter p).map f).sum + f y
  | [], _, hi, _, _, _ => nomatch hi
  | _ :: tl, 0, _, _, hx, hy => by
    dsimp only [List.getElem_cons_zero] at hx ⊢
    simp only [List.set, List.filter, hx, hy, List.map_cons, List.sum_cons]; omega
  | x :: tl, i + 1, hi, y, hx, hy => by
    have hih := filter_set_true_sum p f tl (Nat.lt_of_succ_lt_succ hi) y hx hy
    dsimp only [List.set, List.filter, List.getElem_cons_succ] at hih ⊢
    cases p x <;> simp only [List.map_cons, List.sum_cons] <;> omega

theorem filterMap_set_split {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) {idx : Nat} (hidx : idx < xs.length) (xNew : α),
      ∃ pre post,
        xs.filterMap f = pre ++ (f (xs[idx]'hidx)).toList ++ post ∧
        (xs.set idx xNew).filterMap f = pre ++ (f xNew).toList ++ post
  | [], _, hidx, _ => nomatch hidx
  | a :: tl, 0, _, xNew =>
    ⟨[], tl.filterMap f,
      by dsimp only [List.getElem_cons_zero, List.filterMap]; cases f a <;> rfl,
      by dsimp only [List.set, List.filterMap]; cases f xNew <;> rfl⟩
  | a :: tl, i + 1, hidx, xNew => by
    obtain ⟨pre, post, h1, h2⟩ := filterMap_set_split f tl (Nat.lt_of_succ_lt_succ hidx) xNew
    dsimp only [List.getElem_cons_succ, List.set, List.filterMap]
    cases ha : f a with
    | none => exact ⟨pre, post, h1, h2⟩
    | some b => exact ⟨b :: pre, post, by simp [h1], by simp [h2]⟩

theorem slots_filterMap_replicate_free :
    ∀ n (hdr : Option (BitVec 8 × BitVec 16)),
      (List.replicate n (SlotStatus.free hdr)).filterMap slotUserAllocReq = []
  | 0, _ => rfl
  | m + 1, hdr => slots_filterMap_replicate_free m hdr

theorem root_and_small_nested_of_sub {st stOut : MallocngState}
    (hrv : ∀ g ∈ st.groups, RootGroupValid g)
    (hsnc : ∀ g ∈ st.groups, SmallNestedChildValid st g)
    (hsub : ∀ gOut ∈ stOut.groups, ∃ g ∈ st.groups,
      gOut.groupId = g.groupId ∧ gOut.sc = g.sc ∧
      ((gOut.sc < 48 ∨ gOut.mapPages = 0) →
        gOut.lastIdx = g.lastIdx ∧ gOut.mapPages = g.mapPages ∧ gOut.parentSlot = g.parentSlot)) :
    (∀ g ∈ stOut.groups, RootGroupValid g) ∧
    (∀ g ∈ stOut.groups, SmallNestedChildValid stOut g) := by
  refine ⟨fun gOut hgOut h48 => ?_, fun cgOut hcgOut hmp0 hle8 => ?_⟩
  · obtain ⟨g, hm, _, esc, h48_eq⟩ := hsub gOut hgOut
    obtain ⟨eli, emp, _⟩ := h48_eq (Or.inl h48)
    have h0 := hrv g hm (esc ▸ h48)
    unfold GroupDesc.physBytes at h0 ⊢
    rw [esc, eli, emp]; exact h0
  · obtain ⟨cg, hcg, _, esc, h48_eq⟩ := hsub cgOut hcgOut
    obtain ⟨eli, emp, eps⟩ := h48_eq (Or.inr hmp0)
    obtain ⟨c1, c2, c3, c4⟩ := hsnc cg hcg (emp ▸ hmp0) (esc ▸ hle8)
    refine ⟨eli ▸ c1, by rw [eli, esc]; exact c2, fun h0 => by rw [eli]; exact c3 (esc.symm.trans h0), ?_⟩
    intro h6 hb0 pgOut hpgOut pIdx hpsOut
    obtain ⟨pg, hpg, epid, ep_sc, _⟩ := hsub pgOut hpgOut
    rw [ep_sc]
    exact esc ▸ c4 (esc ▸ h6) (by rw [← eli, ← esc]; exact hb0) pg hpg pIdx
      (eps.symm.trans (hpsOut.trans (by rw [epid])))

theorem alloc_temp_step (k : PureBlockKind) {cfg : SlabPoolBounds} {b : PurePoolBudget}
    {tempTable : Nat → Option (List (BitVec 8))} {st stOut : MallocngState}
    {pa pe sa se aid req : Nat}
    (h : SlabPoolStateInv cfg b tempTable st pa pe sa se)
    (haid_ge : st.nextAllocId ≤ aid)
    (hna_out : stOut.nextAllocId = aid + 1)
    (hall_sub : ∀ x ∈ allUserAllocIds stOut, x = aid ∨ x ∈ allUserAllocIds st) :
    tempTable aid = none ∧
    (∀ x, (tempTableAlloc tempTable k aid x).isSome = true → x < stOut.nextAllocId) ∧
    (∀ x ∈ allUserAllocIds stOut, (tempTableAlloc tempTable k aid x).isSome = true →
      tempTableAlloc tempTable k aid x = some [1#8]) ∧
    (∃ tempIds : List Nat,
      tempIds.Nodup ∧ tempIds.length = (b.recordAlloc k req).tempUsed ∧
      (∀ x, tempTableAlloc tempTable k aid x = some [1#8] ↔ x ∈ tempIds)) := by
  have hnone : tempTable aid = none := h.tempTable_none_of_ge_nextAllocId haid_ge
  refine ⟨hnone, fun x hs => ?_, fun x hm hs => ?_, ?_⟩
  · rw [hna_out]
    cases k with
    | perm | struct => have := h.temp_dom x hs; omega
    | temp =>
      simp only [tempTableAlloc_temp] at hs
      by_cases he : x = aid
      · omega
      · simp only [he, ↓reduceIte] at hs; have := h.temp_dom x hs; omega
  · cases k with
    | perm | struct =>
      rcases hall_sub x hm with rfl | hin
      · simp [hnone] at hs
      · exact h.temp_live_subset x hin hs
    | temp =>
      simp only [tempTableAlloc_temp] at hs ⊢
      by_cases he : x = aid
      · simp [he]
      · simp only [he, ↓reduceIte] at hs ⊢
        rcases hall_sub x hm with rfl | hin
        · exact absurd rfl he
        · exact h.temp_live_subset x hin hs
  · obtain ⟨tempIds, hnd_t, hlen_t, hiff_t⟩ := h.temp_witness
    cases k with
    | perm | struct => exact ⟨tempIds, hnd_t, hlen_t, hiff_t⟩
    | temp =>
      have hnot_in : aid ∉ tempIds := fun hm => by
        have := (hiff_t aid).mpr hm; rw [hnone] at this; cases this
      refine ⟨aid :: tempIds, List.nodup_cons.mpr ⟨hnot_in, hnd_t⟩,
        by simp [hlen_t, PurePoolBudget.recordTempAlloc], fun x => ?_⟩
      simp only [tempTableAlloc_temp, List.mem_cons]
      by_cases he : x = aid
      · subst he; simp
      · simp [he, hiff_t x]

/-! ## 3. Slotted (`sc < 48`) `malloc` Helpers & Transition -/

theorem GroupsSlotRel_reqs_preserve {gs0 gs1 : List GroupDesc} (h : GroupsSlotRel gs0 gs1) :
    (∀ g1 ∈ gs1, ∃ g0 ∈ gs0, g1.sc = g0.sc ∧ groupUserAllocReqs g1 = groupUserAllocReqs g0) ∧
    (gs1.filter (·.sc == MMAP_SC)).map groupUserAllocReqs =
      (gs0.filter (·.sc == MMAP_SC)).map groupUserAllocReqs ∧
    (gs1.map (fun g => (groupUserAllocReqs g).sum)).sum =
      (gs0.map (fun g => (groupUserAllocReqs g).sum)).sum := by
  have htrue : ∀ xs : List GroupDesc, xs.filter (fun _ => true) = xs := fun xs => by
    induction xs with | nil => rfl | cons _ _ ih => simp [ih]
  have hbyte : ((gs1.filter (fun _ => true)).map (fun g => (groupUserAllocReqs g).sum)).sum =
      ((gs0.filter (fun _ => true)).map (fun g => (groupUserAllocReqs g).sum)).sum :=
    congrArg List.sum (h.filter_map_eq _ _ fun _ _ _ _ _ _ _ e6 =>
      ⟨rfl, by unfold groupUserAllocReqs; rw [e6]⟩)
  rw [htrue, htrue] at hbyte
  refine ⟨fun g1 hg1 => ?_,
    h.filter_map_eq _ _ fun _ _ _ e2 _ _ _ e6 => ⟨by rw [e2], by unfold groupUserAllocReqs; rw [e6]⟩,
    hbyte⟩
  obtain ⟨i, hi1, rfl⟩ := List.getElem_of_mem hg1
  have hi0 : i < gs0.length := h.1 ▸ hi1
  obtain ⟨_, e2, _, _, _, e6⟩ := h.2 i hi1 hi0
  exact ⟨gs0[i]'hi0, List.getElem_mem hi0, e2, by unfold groupUserAllocReqs; rw [e6]⟩

theorem AllocSlotStepTrace_reqs_preserve {sc req : Nat} {st0 st1 : MallocngState}
    (hsc48 : sc < 48) (htr : AllocSlotStepTrace sc req st0 st1) :
    (∀ g1 ∈ st1.groups,
      groupUserAllocReqs g1 = [] ∨
      ∃ g0 ∈ st0.groups, g1.sc = g0.sc ∧ groupUserAllocReqs g1 = groupUserAllocReqs g0) ∧
    (st1.groups.filter (·.sc == MMAP_SC)).map groupUserAllocReqs =
      (st0.groups.filter (·.sc == MMAP_SC)).map groupUserAllocReqs ∧
    liveUserAllocByteSum st1 = liveUserAllocByteSum st0 := by
  induction htr with
  | reuse hgrps _ _ =>
    obtain ⟨h1, h2, h3⟩ := GroupsSlotRel_reqs_preserve hgrps
    exact ⟨fun g1 hg1 => Or.inr (h1 g1 hg1), h2, h3⟩
  | @rootMmap sc0 _ _ _ _ _ _ newG hsc _ _ _ hng hprev hgrps' _ _ _ _ =>
    obtain ⟨h1, h2, h3⟩ := GroupsSlotRel_reqs_preserve hprev
    have hnew_reqs : groupUserAllocReqs newG = [] := by
      unfold groupUserAllocReqs; rw [hng.2.2]; exact slots_filterMap_replicate_free _ _
    refine ⟨fun g1 hg1 => ?_, ?_, ?_⟩
    · rw [hgrps', List.mem_append, List.mem_singleton] at hg1
      exact hg1.elim (fun hp => Or.inr (h1 g1 hp)) (fun he => Or.inl (he ▸ hnew_reqs))
    · rw [hgrps', List.filter_append, List.filter_cons,
        beq_false_of_ne (by rw [hng.1]; unfold MMAP_SC; omega)]
      simpa using h2
    · unfold liveUserAllocByteSum
      rw [hgrps', List.map_append, List.sum_append, List.map_singleton, hnew_reqs]; simpa using h3
  | @nested sc0 _ _ pSc _ pPos pIdx _ _ st3 _ pHdr3 pg' childG hsc_b _ _ _ _ _ hrel2 _ _ _ hcom ih =>
    obtain ⟨h2_sub, h2_eq, h2_bs⟩ := GroupsSlotRel_reqs_preserve hrel2.1
    obtain ⟨h3_sub, h3_eq, h3_bs⟩ := ih (by omega)
    obtain ⟨hpPos, hp_sc, hpIdx, hpFree, _, pg_sc, _, _, _, pg_sl, ch_sc, _, _, ch_sl, hgrps', _, _⟩ := hcom
    have hp_fe := Option.some.inj ((List.getElem?_eq_getElem hpIdx).symm.trans hpFree)
    have hpg_reqs : groupUserAllocReqs pg' = groupUserAllocReqs (st3.groups[pPos]'hpPos) := by
      unfold groupUserAllocReqs; rw [pg_sl]
      obtain ⟨pre, post, h1, h2⟩ := filterMap_set_split slotUserAllocReq _ hpIdx
        (.nestedGroup st3.nextGroupId ((st3.groups[pPos]'hpPos).stride - 4) 0)
      rw [hp_fe] at h1; exact h2.trans h1.symm
    have hch_reqs : groupUserAllocReqs childG = [] := by
      unfold groupUserAllocReqs; rw [ch_sl]; exact slots_filterMap_replicate_free _ _
    refine ⟨fun g1 hg1 => ?_, ?_, ?_⟩
    · rw [hgrps', List.mem_append, List.mem_singleton] at hg1
      rcases hg1 with hset | rfl
      · rcases List.mem_or_eq_of_mem_set hset with hm3 | rfl
        · rcases h3_sub g1 hm3 with he | ⟨g2, hg2, esc, er⟩
          · exact Or.inl he
          · obtain ⟨g0, hg0, esc0, er0⟩ := h2_sub g2 hg2
            exact Or.inr ⟨g0, hg0, esc.trans esc0, er.trans er0⟩
        · rcases h3_sub _ (List.getElem_mem hpPos) with he | ⟨g2, hg2, esc, er⟩
          · exact Or.inl (hpg_reqs.trans he)
          · obtain ⟨g0, hg0, esc0, er0⟩ := h2_sub g2 hg2
            exact Or.inr ⟨g0, hg0, pg_sc.trans (esc.trans esc0), hpg_reqs.trans (er.trans er0)⟩
      · exact Or.inl hch_reqs
    · have hch_ne63 : (childG.sc == MMAP_SC) = false := beq_false_of_ne (by rw [ch_sc]; unfold MMAP_SC; omega)
      rw [hgrps', List.filter_append, List.filter_cons, hch_ne63]
      simp only [Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil]
      rw [filter_set_map_eq _ hpPos _ (·.sc == MMAP_SC) groupUserAllocReqs (by rw [pg_sc]) hpg_reqs]
      exact h3_eq.trans h2_eq
    · unfold liveUserAllocByteSum at h3_bs ⊢
      have hset_eq : ((st3.groups.set pPos pg').map (fun g => (groupUserAllocReqs g).sum)).sum =
          (st3.groups.map (fun g => (groupUserAllocReqs g).sum)).sum := by
        rw [map_set_eq_of_eq (fun g => (groupUserAllocReqs g).sum) st3.groups _ hpPos pg'
          (by rw [hpg_reqs])]
      rw [hgrps', List.map_append, List.sum_append, List.map_singleton, hch_reqs, hset_eq]
      simpa using h3_bs.trans h2_bs

theorem allocSlotPostOk_free_slot {sc req gPos : Nat} {stMid : MallocngState}
    (hgPos : gPos < stMid.groups.length) (hok : AllocSlotPostOk sc req stMid gPos) :
    let g := stMid.groups[gPos]'hgPos
    g.sc = sc ∧
    ∃ (hidx : ctz32Pure g.availMask < g.slots.length) (hdr3 : Option (BitVec 8 × BitVec 16)),
      g.slots[ctz32Pure g.availMask]'hidx = .free hdr3 := by
  rcases hok with ⟨hinvM, _, hsc_eq, hmask_ne, _⟩ | ⟨st1, m, ga, mp, hdr3, _, rfl, rfl⟩
  · refine ⟨hsc_eq, ?_⟩
    let g := stMid.groups[gPos]'hgPos
    obtain ⟨_, _, _, _, _, w6, w7, _, _, _, _, _, _, _, _, _, w17, w18, w19, _, _, _, _, w24⟩ :=
      inv_group_wf hinvM g (List.getElem_mem hgPos)
    have hp_bits := popLowestBit32_props hmask_ne w7 w6 w19 w18
    have hidx : ctz32Pure g.availMask < g.slots.length := by rw [w17]; exact Nat.lt_succ_of_le hp_bits.2.1
    have hw_idx := w24 (ctz32Pure g.availMask) hidx
    have hbt : (((g.availMask ||| g.freedMask).getLsbD (ctz32Pure g.availMask)) ||
        decide (g.activeIdx < ctz32Pure g.availMask)) = true := by
      rw [BitVec.getLsbD_or, hp_bits.2.2.2.1]; rfl
    refine ⟨hidx, ?_⟩; dsimp only [] at hw_idx
    cases hs : g.slots[ctz32Pure g.availMask]'hidx with
    | free hdr => exact ⟨hdr, rfl⟩
    | userAlloc _ _ _ | nestedGroup _ _ _ => rw [hs, hbt] at hw_idx; exact absurd hw_idx.1 Bool.noConfusion
  · have hget : (insertRootMmapGroupState st1 sc
        (mkRootMmapGroup st1 m ga sc 0 0 mp hdr3)).groups[st1.groups.length]'hgPos =
        mkRootMmapGroup st1 m ga sc 0 0 mp hdr3 := by simp [insertRootMmapGroupState]
    have hnp := newGroupMask_props (activeIdx := 0) (lastIdx := 0) (Nat.le_refl 0) (by decide)
    have hidx0 : ctz32Pure (mkRootMmapGroup st1 m ga sc 0 0 mp hdr3).availMask <
        (mkRootMmapGroup st1 m ga sc 0 0 mp hdr3).slots.length := by
      change ctz32Pure (fullSlotMask32 0) < 1; rw [hnp.2.2.1]; decide
    refine ⟨by rw [hget]; rfl, by rw [hget]; exact hidx0, hdr3, ?_⟩
    simp only [hget]
    change ([SlotStatus.free hdr3] : List SlotStatus)[ctz32Pure (fullSlotMask32 0)]'hidx0 = .free hdr3
    simp [hnp.2.2.1]

private theorem slots_nestedCount_set_free_to_user :
    ∀ (slots : List SlotStatus) {idx : Nat} (hidx : idx < slots.length)
      {hdr : Option (BitVec 8 × BitVec 16)} (aid req off : Nat),
      slots[idx]'hidx = .free hdr →
      ((slots.set idx (.userAlloc aid req off)).map slotNestedCount).sum =
        (slots.map slotNestedCount).sum
  | [], _, hidx, _, _, _, _, _ => nomatch hidx
  | _ :: _, 0, _, _, _, _, _, hfree => by dsimp only [List.getElem_cons_zero] at hfree; subst hfree; rfl
  | _ :: tl, i + 1, hidx, _, aid, req, off, hfree => by
    dsimp only [List.set, List.map, List.sum_cons]
    rw [slots_nestedCount_set_free_to_user tl (Nat.lt_of_succ_lt_succ hidx) aid req off hfree]

theorem commitUserAlloc_slab_preserve {stMid : MallocngState}
    {gPos idx allocId req off : Nat} {hdr3 : Option (BitVec 8 × BitVec 16)} {gOut : GroupDesc}
    (hgPos : gPos < stMid.groups.length)
    (hidx : idx < (stMid.groups[gPos]'hgPos).slots.length)
    (hfree : (stMid.groups[gPos]'hgPos).slots[idx]'hidx = .free hdr3)
    (hgOut : gOut = { (stMid.groups[gPos]'hgPos) with
      availMask := popLowestBit32 (stMid.groups[gPos]'hgPos).availMask
      slots := (stMid.groups[gPos]'hgPos).slots.set idx (.userAlloc allocId req off) }) :
    let stOut := commitUserAllocState stMid gPos gOut
    PrefixNestedRel stMid.groups stOut.groups ∧
    (∀ c, usageAtSc stOut c = usageAtSc stMid c) ∧
    (∀ c, nestedSlotsAtSc stOut c = nestedSlotsAtSc stMid c) ∧
    (∀ c, coldRootSlotsAt stOut c = coldRootSlotsAt stMid c) ∧
    (∀ c, coldSmallNestedSlotsAt stOut c = coldSmallNestedSlotsAt stMid c) ∧
    (∀ T, parentSlotsGt stOut T = parentSlotsGt stMid T) ∧
    (∀ T, childGroupsGe stOut T = childGroupsGe stMid T) ∧
    ((∀ g ∈ stMid.groups, RootGroupValid g) → ∀ g ∈ stOut.groups, RootGroupValid g) ∧
    heapPhysUsed stOut = heapPhysUsed stMid ∧
    heapSlotsUsed stOut = heapSlotsUsed stMid ∧
    liveUserAllocByteSum stOut = liveUserAllocByteSum stMid + req := by
  intro stOut
  have hgrps : stOut.groups = stMid.groups.set gPos gOut := by simp [stOut, commitUserAllocState]
  have hma : stOut.metaAreas = stMid.metaAreas := by simp [stOut, commitUserAllocState]
  have hpref0 : PrefixNestedRel stMid.groups (stMid.groups.set gPos gOut) := by
    refine ⟨by simp, fun i h0 _ => ?_⟩
    by_cases hip : i = gPos
    · subst hip; simp only [List.getElem_set_self]
      refine ⟨by simp [hgOut], by simp [hgOut], by simp [hgOut], by simp [hgOut],
        by simp [hgOut, GroupDesc.stride], by simp [hgOut], fun k hk0 hk1 cgid preq0 off0 hsl => ?_⟩
      have hne : k ≠ idx := fun he => by subst he; rw [hfree] at hsl; cases hsl
      simp [hgOut, List.getElem_set_ne hne.symm, hsl]
    · rw [List.getElem_set_ne (Ne.symm hip)]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ _ _ h => h⟩
  have hsum_eq : ∀ (p : GroupDesc → Bool) (f : GroupDesc → Nat),
      p gOut = p (stMid.groups[gPos]'hgPos) → f gOut = f (stMid.groups[gPos]'hgPos) →
      ((stOut.groups.filter p).map f).sum = ((stMid.groups.filter p).map f).sum :=
    fun p f hp hf => by rw [hgrps]; exact filter_set_map_sum_eq stMid.groups hgPos gOut p f hp hf
  have hnsc : gOut.nestedSlotCount = (stMid.groups[gPos]'hgPos).nestedSlotCount := by
    unfold GroupDesc.nestedSlotCount; rw [hgOut]; dsimp only []
    exact slots_nestedCount_set_free_to_user _ hidx allocId req off hfree
  have hbyte_out : liveUserAllocByteSum stOut = liveUserAllocByteSum stMid + req := by
    obtain ⟨pre, post, h0, h1⟩ := filterMap_set_split slotUserAllocReq _ hidx (.userAlloc allocId req off)
    rw [hfree] at h0; dsimp only [slotUserAllocReq, Option.toList] at h0 h1
    have hgOut_sum : (groupUserAllocReqs gOut).sum =
        (groupUserAllocReqs (stMid.groups[gPos]'hgPos)).sum + req := by
      unfold groupUserAllocReqs; rw [hgOut]; dsimp only []
      rw [h1, h0]; simp only [List.append_assoc, List.singleton_append, List.nil_append,
        List.sum_append, List.sum_cons]; omega
    have htr : ∀ xs : List GroupDesc, xs.filter (fun _ => true) = xs := fun xs => by
      induction xs with | nil => rfl | cons _ _ ih => simp [ih]
    have hs := filter_set_true_sum (fun _ => true) (fun g => (groupUserAllocReqs g).sum)
      stMid.groups hgPos gOut rfl rfl
    rw [htr, htr, ← hgrps, hgOut_sum] at hs
    unfold liveUserAllocByteSum; omega
  refine ⟨hgrps ▸ hpref0,
    fun c => hsum_eq _ _ (by simp [hgOut]) (by simp [hgOut]),
    fun c => hsum_eq _ _ (by simp [hgOut]) (by simp [hgOut]),
    fun c => hsum_eq _ _ (by unfold isColdRootGroup; simp [hgOut]) (by simp [hgOut]),
    fun c => hsum_eq _ _ (by unfold isColdSmallNested; simp [hgOut]) (by simp [hgOut]),
    fun T => hsum_eq _ _ (by simp [hgOut]) hnsc,
    fun T => by
      unfold childGroupsGe; rw [hgrps]
      simpa using congrArg List.length
        (filter_set_map_eq stMid.groups hgPos gOut (fun g => (g.mapPages == 0) && decide (T ≤ g.sc))
          (fun _ => ()) (by simp [hgOut]) rfl),
    fun hrv g hg_m => by
      rw [hgrps] at hg_m
      rcases List.mem_or_eq_of_mem_set hg_m with hm | rfl
      · exact hrv g hm
      · have h0 := hrv _ (List.getElem_mem hgPos)
        unfold RootGroupValid GroupDesc.physBytes at h0 ⊢; simp [hgOut] at *; exact h0,
    by
      unfold heapPhysUsed; rw [hma, hgrps, List.map_set]
      have hpb : gOut.physBytes = (stMid.groups.map GroupDesc.physBytes)[gPos]'(by simp [hgPos]) := by
        simp [hgOut, GroupDesc.physBytes]
      rw [hpb, List.set_getElem_self],
    by
      unfold heapSlotsUsed mappedGroupCount; rw [hma, hgrps]
      have h1 := filter_set_map_eq stMid.groups hgPos gOut (fun g => decide (0 < g.mapPages))
        (fun _ => ()) (by simp [hgOut]) rfl
      rw [show ((stMid.groups.set gPos gOut).filter (fun g => decide (0 < g.mapPages))).length =
          (stMid.groups.filter (fun g => decide (0 < g.mapPages))).length from
        by simpa using congrArg List.length h1],
    hbyte_out⟩

/-- Pure slotted (`1 ≤ req < MMAP_THRESHOLD`, `sc < 48`) allocation transition for `.perm`,
    `.struct`, and `.temp` blocks, polymorphic in `cfg : SlabPoolBounds`. -/
theorem SlabPoolStateInv_alloc_slotted (k : PureBlockKind)
    {cfg : SlabPoolBounds} {b : PurePoolBudget} {tempTable : Nat → Option (List (BitVec 8))}
    {st stMid stOut : MallocngState}
    {req sc gPos off allocId pa pe sa se physRem slotsRem : Nat}
    (h : SlabPoolStateInv cfg b tempTable st pa pe sa se)
    (hbOut : (b.recordAlloc k req).BudgetBounds)
    (hpos : 1 ≤ req) (hlt_thr : req < MMAP_THRESHOLD)
    (hsc48 : sc < 48) (hchoice : SlottedChoice req sc)
    (hinvOut : MallocngStateInv stOut)
    (haid_ge : st.nextAllocId ≤ allocId) (hna_out : stOut.nextAllocId = allocId + 1)
    (haid_mid : allocId = stMid.nextAllocId)
    (hgPos : gPos < stMid.groups.length)
    (hok : AllocSlotPostOk sc req stMid gPos)
    (hex : ∀ inf, PoolStructInvWithInFlight st inf → PoolStructInvExceptAt stMid gPos inf)
    (hot : AllocSlotOpenTrace sc req st stMid pa sa physRem slotsRem)
    (hstOut : stOut = commitUserAllocState stMid gPos
      { (stMid.groups[gPos]'hgPos) with
        availMask := popLowestBit32 (stMid.groups[gPos]'hgPos).availMask
        slots := (stMid.groups[gPos]'hgPos).slots.set
          (ctz32Pure (stMid.groups[gPos]'hgPos).availMask) (.userAlloc stMid.nextAllocId req off) }) :
    SlabPoolStateInv cfg (b.recordAlloc k req) (tempTableAlloc tempTable k allocId) stOut
      physRem pe slotsRem se := by
  obtain ⟨hg_sc, hidx, hdr3, hfree⟩ := allocSlotPostOk_free_slot hgPos hok
  obtain ⟨hgPos_ok, _, hpoolOut0, _, _, _, _⟩ :=
    PoolStructInv_commitUserAlloc_of_postOk (off := off) hsc48 hok (hex 0 (h.pool_inv.toInFlight 0))
  have hpoolOut : PoolStructInv stOut := by
    have : hgPos_ok = hgPos := Subsingleton.elim _ _; subst this; exact hstOut ▸ hpoolOut0
  obtain ⟨hphys_mid, hslots_mid, htr⟩ := hot
  obtain ⟨_, _, _, _, _, hma_step, hmed_step, _⟩ := htr.derived hsc48
  obtain ⟨hrv_mid, hpref_mid, hnew_mid, hcross_mid, hu_step, hcr_step, hcs_step⟩ :=
    AllocSlotStepTrace_slab_step hsc48 htr
  let gOut : GroupDesc := { (stMid.groups[gPos]'hgPos) with
    availMask := popLowestBit32 (stMid.groups[gPos]'hgPos).availMask
    slots := (stMid.groups[gPos]'hgPos).slots.set
      (ctz32Pure (stMid.groups[gPos]'hgPos).availMask) (.userAlloc stMid.nextAllocId req off) }
  have hstOut_eq : stOut = commitUserAllocState stMid gPos gOut := hstOut
  obtain ⟨hpref_com, hu_com, hn_com, hcr_com, hcs_com, hps_com, hcg_com, hrv_com, hp_com, hs_com, _⟩ :=
    commitUserAlloc_slab_preserve hgPos hidx hfree (rfl : gOut = _)
  rw [← hstOut_eq] at hpref_com hu_com hn_com hcr_com hcs_com hps_com hcg_com hrv_com hp_com hs_com
  have hrv_out : ∀ g ∈ stOut.groups, RootGroupValid g := hrv_com (hrv_mid h.root_valid)
  have hsnc_out : ∀ g ∈ stOut.groups, SmallNestedChildValid stOut g := by
    refine SmallNestedChildValid_step_of_prefix
      (sc := sc) (inUse := (st.usageByClass.getD sc 0#64).toNat)
      h.state_inv hinvOut h.small_nested_valid
      (hpref_mid.trans hpref_com) (fun j hj hle => ?_) (fun T hT => ?_)
    · have hjM : j < stMid.groups.length := by simp [hstOut_eq, commitUserAllocState] at hj; exact hj
      obtain ⟨h1, h2⟩ := hnew_mid j hjM hle
      obtain ⟨_, e2, e3, e4, _, _, _⟩ := hpref_com.2 j hjM hj
      exact ⟨e2.symm ▸ h1, fun hm0 hs8 => h2 (e4 ▸ hm0) (e2 ▸ hs8) |>.imp (e2.trans ·) (e3 ▸ ·)⟩
    · rw [hps_com T, hcg_com T]; exact hcross_mid T hT
  have hmed_out : ∀ c, 9 ≤ c → c ≤ 19 → nestedSlotsAtSc stOut c ≤ 159 := fun c h9 h19 => by
    rw [hn_com c]; exact hmed_step 0 (h.pool_inv.toInFlight 0) h.med_nested_le c h9 h19
  have hcr_out : ∀ c < 48, coldRootSlotsAt stOut c ≤ if 9 ≤ c ∧ c ≤ 27 then 159 else 0 := fun c hc => by
    rw [hcr_com c]
    rcases hcr_step c hc with heq | ⟨h9, h27, hlt128, _⟩
    · rw [heq]; exact h.cold_root_le c hc
    · have hus : (st.usageByClass.getD c 0#64).toNat = usageAtSc st c := h.pool_inv.usage_sum c hc
      rw [hus] at hlt128; simp only [show 9 ≤ c ∧ c ≤ 27 from ⟨h9, h27⟩, and_self, ↓reduceIte]; omega
  have hcs_out : ∀ c ≤ 8, coldSmallNestedSlotsAt stOut c ≤ if 1 ≤ c then 154 else 0 := fun c hc => by
    rw [hcs_com c]
    rcases (hcs_step c).2 hc with heq | ⟨h1, hlt124, _⟩
    · rw [heq]; exact h.cold_small_le c hc
    · have hus : (st.usageByClass.getD c 0#64).toNat = usageAtSc st c := h.pool_inv.usage_sum c (by omega)
      rw [hus] at hlt124; simp only [h1, ↓reduceIte]; omega
  obtain ⟨hreqs_mid, hm63_reqs_mid, _⟩ := AllocSlotStepTrace_reqs_preserve hsc48 htr
  have hgrps_out : stOut.groups = stMid.groups.set gPos gOut := by simp [hstOut_eq, commitUserAllocState]
  have hm63_reqs_out : (stOut.groups.filter (·.sc == MMAP_SC)).map groupUserAllocReqs =
      (st.groups.filter (·.sc == MMAP_SC)).map groupUserAllocReqs := by
    have hg_ne63 : ((stMid.groups[gPos]'hgPos).sc == MMAP_SC) = false :=
      beq_false_of_ne (by rw [hg_sc]; unfold MMAP_SC; omega)
    have hflt : (stMid.groups.set gPos gOut).filter (·.sc == MMAP_SC) =
        stMid.groups.filter (·.sc == MMAP_SC) :=
      filter_set_false (·.sc == MMAP_SC) stMid.groups hgPos gOut hg_ne63 hg_ne63
    rw [hgrps_out, hflt, hm63_reqs_mid]
  have hsl_req_out : ∀ g ∈ stOut.groups, g.sc < 48 → ∀ r ∈ groupUserAllocReqs g, r < MMAP_THRESHOLD := by
    intro g hg hlt48 r hr; rw [hgrps_out] at hg
    rcases List.mem_or_eq_of_mem_set hg with hmM | rfl
    · rcases hreqs_mid g hmM with he | ⟨g0, hg0, esc, er⟩
      · rw [he] at hr; cases hr
      · exact h.slotted_req_lt g0 hg0 (esc ▸ hlt48) r (er ▸ hr)
    · obtain ⟨pre, post, h0, h1⟩ := filterMap_set_split slotUserAllocReq _ hidx
        (.userAlloc stMid.nextAllocId req off)
      rw [hfree] at h0; dsimp only [slotUserAllocReq, Option.toList] at h0 h1
      rw [List.append_nil] at h0; rw [List.append_assoc, List.singleton_append] at h1
      unfold groupUserAllocReqs at hr; dsimp only [gOut] at hr
      rw [h1, List.mem_append, List.mem_cons] at hr
      rcases hr with hp | (rfl | hpo)
      · rcases hreqs_mid _ (List.getElem_mem hgPos) with he | ⟨g0, hg0, esc, er⟩
        · unfold groupUserAllocReqs at he; rw [h0] at he
          exact absurd (List.mem_append_left post hp) (by rw [he]; simp)
        · exact h.slotted_req_lt g0 hg0 (esc ▸ hg_sc ▸ hsc48) r
            (er ▸ by unfold groupUserAllocReqs; rw [h0]; exact List.mem_append_left post hp)
      · exact hlt_thr
      · rcases hreqs_mid _ (List.getElem_mem hgPos) with he | ⟨g0, hg0, esc, er⟩
        · unfold groupUserAllocReqs at he; rw [h0] at he
          exact absurd (List.mem_append_right pre hpo) (by rw [he]; simp)
        · exact h.slotted_req_lt g0 hg0 (esc ▸ hg_sc ▸ hsc48) r
            (er ▸ by unfold groupUserAllocReqs; rw [h0]; exact List.mem_append_right pre hpo)
  have hm63_req_out : ∀ g ∈ stOut.groups, g.sc = MMAP_SC → ∀ r ∈ groupUserAllocReqs g, MMAP_THRESHOLD ≤ r := by
    intro g hg h63 r hr
    have hm : groupUserAllocReqs g ∈ (stOut.groups.filter (·.sc == MMAP_SC)).map groupUserAllocReqs :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨hg, beq_iff_eq.mpr h63⟩)
    rw [hm63_reqs_out] at hm; obtain ⟨g0, hg0_f, hreq_eq⟩ := List.mem_map.mp hm
    obtain ⟨hg0_m, hg0_63⟩ := List.mem_filter.mp hg0_f
    exact h.mmap63_req_ge g0 hg0_m (eq_of_beq hg0_63) r (hreq_eq ▸ hr)
  obtain ⟨_, _, hwt_le, hsc_cost, hmm_cap0, hmm_cnt0⟩ := slottedChoice_le_pureMax hpos hlt_thr hchoice
  have hlive_cap_out : liveMmapCapSum stOut ≤ (b.recordAlloc k req).mmapPhysCapSum := by
    have heq : liveMmapCapSum stOut = liveMmapCapSum st := by
      have hm := congrArg (List.map (fun rs => (rs.map pureMmapPhysCap).sum)) hm63_reqs_out
      rw [List.map_map, List.map_map] at hm; exact congrArg List.sum hm
    rw [heq]; cases k <;> simp [PurePoolBudget.recordAlloc, PurePoolBudget.recordPerm,
      PurePoolBudget.recordStructAlloc, PurePoolBudget.recordTempAlloc, hmm_cap0, h.live_mmap_cap]
  have hlive_cnt_out : liveMmapCount stOut ≤ (b.recordAlloc k req).mmapCount := by
    have heq : liveMmapCount stOut = liveMmapCount st := by
      have hm := congrArg (List.map List.length) hm63_reqs_out
      rw [List.map_map, List.map_map] at hm; exact congrArg List.sum hm
    rw [heq]; cases k <;> simp [PurePoolBudget.recordAlloc, PurePoolBudget.recordPerm,
      PurePoolBudget.recordStructAlloc, PurePoolBudget.recordTempAlloc, hmm_cnt0, h.live_mmap_cnt]
  obtain ⟨hall_tr, hc_tr⟩ := AllocSlotStepTrace_userAllocIds_eq htr
  have hnd_st : (allUserAllocIds st).Nodup := inv_allUserAllocIds_nodup h.state_inv
  have hnd_out : (allUserAllocIds stOut).Nodup := inv_allUserAllocIds_nodup hinvOut
  obtain ⟨hfresh_mid, hall_iff, hc_iff⟩ := commitUserAlloc_ids_iff hgPos hidx
    (allocId := allocId) (req := req) (off := off) hfree
    (by simp [gOut]) (by simp [gOut, haid_mid]) hgrps_out hnd_out
  rw [hg_sc] at hc_iff
  have hfresh_st : allocId ∉ allUserAllocIds st := hall_tr ▸ hfresh_mid
  obtain ⟨hnone_aid, htemp_dom_out, htemp_sub_out, htemp_wit_out⟩ :=
    alloc_temp_step k (req := req) h haid_ge hna_out
      (fun x hx => by rw [← hall_tr]; exact (hall_iff x).mp hx)
  obtain ⟨paid, hp_len, hp_sum, hp_wt, hp_nt, hp_u⟩ := h.paid_witness
  have hltc : liveTempCount st tempTable ≤ 140 := by
    have h1 := h.liveTempCount_le
    have h2 := h.budget_bounds.2.2.1
    unfold MAX_TEMP_USED at h2; omega
  have hnpc_le : ∀ r, nestedParentSlotsAt st r ≤ nestedParentCap paid r :=
    (nestedParentSlotsAt_le_cap h.state_inv h.pool_inv h.root_valid h.med_nested_le
      h.small_nested_valid h.cold_small_le fun s hs => by
        have := hp_u s (by omega); unfold nestedParentCap at this
        simpa [show ¬(14 ≤ s ∧ s ≤ 23) by omega] using this).1
  have hu_bound_paid : ∀ c < 48, usageAtSc stOut c ≤ paid.getD c 0 + nestedParentCap paid c + 172 := by
    intro c hc; rw [hu_com c]
    rcases hu_step c hc with heq | ⟨hfull, _⟩
    · rw [heq]; exact hp_u c hc
    · have := full_class_usage_eq h.state_inv hfull
      have := userAllocSlotsAt_le_nonTemp_add_temp tempTable c hnd_st
      have := hp_nt c hc; have := hnpc_le c; omega
  have hpaid_out : ∃ paidOut : List Nat,
      paidOut.length = 48 ∧
      paidOut.sum ≤ (b.recordAlloc k req).permSlottedCount + (b.recordAlloc k req).structSlottedCount ∧
      paidWeightSum paidOut ≤ (b.recordAlloc k req).permSlottedWeight + (b.recordAlloc k req).structSlottedWeight ∧
      (∀ c < 48, nonTempUserAllocSlotsAt stOut (tempTableAlloc tempTable k allocId) c ≤ paidOut.getD c 0) ∧
      (∀ c < 48, usageAtSc stOut c ≤ paidOut.getD c 0 + nestedParentCap paidOut c + 172) := by
    by_cases hkt : k = .temp
    · subst hkt
      refine ⟨paid, hp_len, hp_sum, hp_wt, fun c hc => ?_, hu_bound_paid⟩
      have hnt_eq : nonTempUserAllocSlotsAt stOut (tempTableAlloc tempTable .temp allocId) c =
          nonTempUserAllocSlotsAt st tempTable c :=
        nodup_filter_len_eq _ _ (userAllocIdsAt_nodup c hnd_out) (userAllocIdsAt_nodup c hnd_st) fun x => by
          rw [hc_iff c x, hc_tr c]
          by_cases hx : x = allocId
          · subst hx; simp [tempTableAlloc_temp]; exact fun h1 => absurd (userAllocIdsAt_mem_all h1) hfresh_st
          · simp [tempTableAlloc_temp, hx]
      rw [hnt_eq]; exact hp_nt c hc
    · have hk_ps : k = .perm ∨ k = .struct := by cases k <;> simp at hkt ⊢
      have htab_eq : tempTableAlloc tempTable k allocId = tempTable := by rcases hk_ps with rfl | rfl <;> rfl
      let paidOut := paid.set sc (paid.getD sc 0 + 1)
      refine ⟨paidOut, by simp [paidOut, hp_len], ?_, ?_, fun c hc => ?_, fun c hc => ?_⟩
      · rw [paid_set_incr_sum hp_len hsc48]
        rcases hk_ps with rfl | rfl <;>
          simp only [PurePoolBudget.recordAlloc, PurePoolBudget.recordPerm,
            PurePoolBudget.recordStructAlloc, hsc_cost] <;> omega
      · rw [paidWeightSum_set_incr hp_len hsc48]
        rcases hk_ps with rfl | rfl <;>
          simp only [PurePoolBudget.recordAlloc, PurePoolBudget.recordPerm,
            PurePoolBudget.recordStructAlloc] <;> omega
      · rw [htab_eq]
        by_cases hcs : c = sc
        · subst hcs
          have hins := nodup_filter_len_insert (fun aid => !(tempTable aid).isSome)
            (fun aid => !(tempTable aid).isSome) (userAllocIdsAt_nodup c hnd_st)
            (userAllocIdsAt_nodup c hnd_out) (fun hm => hfresh_st (userAllocIdsAt_mem_all hm))
            (fun x => by rw [hc_iff c x, hc_tr c]; simp) (fun _ _ => rfl)
          have hnt_c := hp_nt c hsc48
          have h1 : (if (!(tempTable allocId).isSome) = true then 1 else 0) = 1 := by rw [hnone_aid]; rfl
          unfold nonTempUserAllocSlotsAt at hnt_c ⊢
          change _ ≤ (paid.set c (paid.getD c 0 + 1)).getD c 0
          rw [hins, h1, paid_set_incr_getD hp_len hsc48 c]; simp only [↓reduceIte]; omega
        · have heq := nodup_filter_len_eq (fun aid => !(tempTable aid).isSome)
            (fun aid => !(tempTable aid).isSome) (userAllocIdsAt_nodup c hnd_out)
            (userAllocIdsAt_nodup c hnd_st) fun x => by rw [hc_iff c x, hc_tr c]; simp [hcs]
          have hnt_c := hp_nt c hc
          unfold nonTempUserAllocSlotsAt at hnt_c ⊢
          change _ ≤ (paid.set sc (paid.getD sc 0 + 1)).getD c 0
          rw [heq, paid_set_incr_getD hp_len hsc48 c]; omega
      · have hub := hu_bound_paid c hc
        have hge : paid.getD c 0 ≤ paidOut.getD c 0 := by
          dsimp only [paidOut]; rw [paid_set_incr_getD hp_len hsc48 c]; split <;> omega
        have hnpc := nestedParentCap_mono (paid1 := paid) (paid2 := paidOut) (fun s _ => by
          change paid.getD s 0 ≤ (paid.set sc (paid.getD sc 0 + 1)).getD s 0
          rw [paid_set_incr_getD hp_len hsc48 s]; split <;> omega) c
        omega
  obtain ⟨paidOut, hpO_len, hpO_sum, hpO_wt, hpO_nt, hpO_u⟩ := hpaid_out
  have ⟨⟨hpB_c, _, hpB_w⟩, ⟨hsB_c, hsB_w⟩, _, _, hmB_c⟩ := hbOut
  have hm63_eq := (mmap63_phys_and_count_le_live hinvOut hpoolOut hm63_req_out).2
  obtain ⟨_, _, hgrps_len_out⟩ := slabBounds_of_paidUserSlots hinvOut hpoolOut hrv_out hsnc_out
    hmed_out hcr_out hcs_out hpO_u (by omega) (by omega) (by omega)
  have hma_out : stOut.metaAreas.length ≤ 2200 := by
    have hma_eq : stOut.metaAreas.length = stMid.metaAreas.length := by simp [hstOut_eq, commitUserAllocState]
    have hgl_eq : stOut.groups.length = stMid.groups.length := by simp [hstOut_eq, commitUserAllocState]
    rw [hma_eq]
    rcases hma_step 0 (h.pool_inv.toInFlight 0) with heq | ⟨_, _⟩
    · rw [heq]; exact h.meta_areas_le
    · omega
  exact {
    budget_bounds := hbOut, state_inv := hinvOut, pool_inv := hpoolOut
    phys_conserved := by rw [hp_com]; have := h.phys_conserved; omega
    slots_conserved := by rw [hs_com]; have := h.slots_conserved; omega
    meta_areas_le := hma_out, root_valid := hrv_out, small_nested_valid := hsnc_out
    med_nested_le := hmed_out, cold_root_le := hcr_out, cold_small_le := hcs_out
    slotted_req_lt := hsl_req_out, mmap63_req_ge := hm63_req_out
    live_mmap_cap := hlive_cap_out, live_mmap_cnt := hlive_cnt_out
    temp_dom := htemp_dom_out, temp_live_subset := htemp_sub_out, temp_witness := htemp_wit_out
    paid_witness := ⟨paidOut, hpO_len, hpO_sum, hpO_wt, hpO_nt, hpO_u⟩ }

private theorem elem_le_list_sum : ∀ {xs : List Nat} {x : Nat}, x ∈ xs → x ≤ xs.sum
  | _ :: tl, x, hm => by
    rcases List.mem_cons.mp hm with rfl | htl
    · simp
    · have := elem_le_list_sum htl; simp; omega

theorem SlabPoolStateInv_live_block_mmap_le {cfg : SlabPoolBounds} {b : PurePoolBudget}
    {tempTable : Nat → Option (List (BitVec 8))} {st : MallocngState}
    {gPos idx allocId req off pa pe sa se : Nat}
    (h : SlabPoolStateInv cfg b tempTable st pa pe sa se)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off) :
    pureMmapPhysCap req ≤ b.mmapPhysCapSum ∧
    pureMmapCountCost req ≤ b.mmapCount := by
  let g0 := st.groups[gPos]'hgPos
  have hreq_mem : req ∈ groupUserAllocReqs g0 := by
    unfold groupUserAllocReqs
    obtain ⟨pre, post, heq, _⟩ := filterMap_set_split slotUserAllocReq g0.slots hidx (.free none)
    rw [hsl] at heq; dsimp only [slotUserAllocReq, Option.toList] at heq
    rw [heq]; simp
  have hgw0 := inv_group_wf h.state_inv g0 (List.getElem_mem hgPos)
  rcases hgw0.2.2.2.2.2.2.2.2.1 with hlt48 | h63
  · have hr_lt : req < MMAP_THRESHOLD := h.slotted_req_lt g0 (List.getElem_mem hgPos) hlt48 req hreq_mem
    unfold pureMmapPhysCap pureMmapCountCost
    simp [show ¬ MMAP_THRESHOLD ≤ req by omega]
  · have hr_ge : MMAP_THRESHOLD ≤ req := h.mmap63_req_ge g0 (List.getElem_mem hgPos) h63 req hreq_mem
    have hg0_flt : g0 ∈ st.groups.filter (fun g => g.sc == MMAP_SC) :=
      List.mem_filter.mpr ⟨List.getElem_mem hgPos, beq_iff_eq.mpr h63⟩
    have hcap_le_g0 : pureMmapPhysCap req ≤ ((groupUserAllocReqs g0).map pureMmapPhysCap).sum :=
      elem_le_list_sum (List.mem_map_of_mem hreq_mem)
    have hg0_le_all : ((groupUserAllocReqs g0).map pureMmapPhysCap).sum ≤ liveMmapCapSum st :=
      elem_le_list_sum (List.mem_map_of_mem hg0_flt)
    have hcnt_pos : 1 ≤ (groupUserAllocReqs g0).length :=
      List.length_pos_of_mem hreq_mem
    have hg0_cnt_le : (groupUserAllocReqs g0).length ≤ liveMmapCount st :=
      elem_le_list_sum (List.mem_map_of_mem hg0_flt)
    have hn1 : pureMmapCountCost req = 1 := by unfold pureMmapCountCost; simp [hr_ge]
    have := h.live_mmap_cap; have := h.live_mmap_cnt; omega

end VerifiedLibraries.Mallocng.Pure

end
