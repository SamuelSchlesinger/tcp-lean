/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolInv

/-!
# Pure Zero-Ghost `(liveBytes, liveBlocks)` Pool Invariant (`VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolLiveInv`)

Defines the `SlabPoolBounds`-parametric zero-`γTemp` `(liveBytes, liveBlocks)` amortized slab-pool
invariant `LiveSlabPoolStateInv` (`baseBlocks ≤ 106`, `liveBlocks ≤ 34`, `baseBytes ≤ 280,000,000`,
`liveBytes ≤ 280,000,000`), proves initial witness, headroom (`pre_call_headroom`,
`final_rebudget`), entry conversion `SlabPoolStateInv.toLiveSlabPoolStateInv`, and the slotted
(`sc < 48`) allocation transition `LiveSlabPoolStateInv_alloc_slotted`.

Imports **only** `ProofLib.Pure` and `VerifiedLibraries.Mallocng.Proofs.Pure.*`
(`pure-import-boundary`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng.Pure

/-! ## 1. `LiveSlabPoolStateInv`, Initial Witness, & Headroom -/

/-- Zero-`γTemp` `(liveBytes, liveBlocks)` amortized slab-pool invariant parameterized by
    `cfg : SlabPoolBounds` (`baseBlocks ≤ 106`, `liveBlocks ≤ 34`, `baseBytes ≤ 280,000,000`,
    `liveBytes ≤ 280,000,000`). -/
structure LiveSlabPoolStateInv (cfg : SlabPoolBounds) (baseBytes baseBlocks liveBytes liveBlocks : Nat)
    (st : MallocngState) (physAvail physExtra slotsAvail slotsExtra : Nat) : Prop where
  base_bounds : baseBlocks ≤ 106 ∧ baseBytes ≤ 280000000
  live_bounds : liveBlocks ≤ 34 ∧ liveBytes ≤ 280000000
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
  total_count_le : (allUserAllocIds st).length ≤ baseBlocks + liveBlocks
  byte_sum_le : liveUserAllocByteSum st ≤ baseBytes + liveBytes
  paid_witness : ∃ paid : List Nat,
    paid.length = 48 ∧
    paid.sum ≤ 1024 ∧
    paidWeightSum paid ≤ 68000000 ∧
    (∀ c < 48, usageAtSc st c ≤ paid.getD c 0 + nestedParentCap paid c + 172)

/-- @[inv_witness LiveSlabPoolStateInv reachable]
    Initial `.bss` `MallocngState.empty` satisfies `LiveSlabPoolStateInv cfg` at `(0, 0, 0, 0)`. -/
theorem LiveSlabPoolStateInv_init (cfg : SlabPoolBounds) {brk0 : BitVec 64}
    {physAvail physExtra slotsAvail slotsExtra : Nat}
    (hmin : PURE_MMAP_MIN_ADDR ≤ brk0.toNat)
    (hlim : brk0.toNat + 2 ^ 40 ≤ PURE_USER_VA_LIMIT)
    (hphys : cfg.physInit ≤ physAvail + physExtra)
    (hslots : cfg.slotsInit ≤ slotsAvail + slotsExtra) :
    LiveSlabPoolStateInv cfg 0 0 0 0 (.empty brk0) physAvail physExtra slotsAvail slotsExtra where
  base_bounds := ⟨by decide, by decide⟩
  live_bounds := ⟨by decide, by decide⟩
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
  total_count_le := by simp [allUserAllocIds, MallocngState.empty]
  byte_sum_le := by simp [liveUserAllocByteSum, MallocngState.empty]
  paid_witness := ⟨List.replicate 48 0, by simp, by simp,
    by rw [paidWeightSum_replicate_zero]; exact Nat.zero_le _,
    fun _ _ => by simp [usageAtSc, MallocngState.empty]⟩

theorem LiveSlabPoolStateInv.shiftMono (cfg : SlabPoolBounds) (bb bk lb lk : Nat) :
    ∀ (st : MallocngState) (pa1 pa2 pe sa1 sa2 se : Nat),
      pa2 ≤ pa1 → sa2 ≤ sa1 →
      LiveSlabPoolStateInv cfg bb bk lb lk st pa1 pe sa1 se →
      LiveSlabPoolStateInv cfg bb bk lb lk st pa2 (pa1 - pa2 + pe) sa2 (sa1 - sa2 + se) := by
  intro st pa1 pa2 pe sa1 sa2 se _ _ h
  exact { h with
    phys_conserved := by have := h.phys_conserved; omega
    slots_conserved := by have := h.slots_conserved; omega }

theorem LiveSlabPoolStateInv.rebudget_zero {cfg : SlabPoolBounds} {bb bk lb lk : Nat}
    {st : MallocngState} {pa pe sa se : Nat}
    (h : LiveSlabPoolStateInv cfg bb bk lb lk st pa pe sa se) :
    LiveSlabPoolStateInv cfg bb bk lb lk st 0 (pa + pe) 0 (sa + se) :=
  { h with
    phys_conserved := Nat.le_trans h.phys_conserved (by omega)
    slots_conserved := Nat.le_trans h.slots_conserved (by omega) }

theorem LiveSlabPoolStateInv.mmap63_bounds {cfg : SlabPoolBounds} {bb bk lb lk : Nat}
    {st : MallocngState} {pa pe sa se : Nat}
    (h : LiveSlabPoolStateInv cfg bb bk lb lk st pa pe sa se) :
    mmap63PhysUsed st ≤ 570000000 ∧
    (st.groups.filter (fun g => g.sc == MMAP_SC)).length ≤ 140 := by
  obtain ⟨h1, h2⟩ := mmap63_phys_and_count_le_live h.state_inv h.pool_inv h.mmap63_req_ge
  obtain ⟨hc_le, hn_le⟩ := liveMmap_le_byteSum_and_totalCount st
  rw [← allUserAllocIds_length_eq_reqs] at hc_le hn_le
  have := h.base_bounds; have := h.live_bounds; have := h.total_count_le; have := h.byte_sum_le
  exact ⟨by omega, by omega⟩

theorem LiveSlabPoolStateInv.slabBounds {cfg : SlabPoolBounds} {bb bk lb lk : Nat}
    {st : MallocngState} {pa pe sa se : Nat}
    (h : LiveSlabPoolStateInv cfg bb bk lb lk st pa pe sa se) :
    slottedRootPhysUsed st ≤ 515000000 ∧
    slottedMappedGroupCount st ≤ 52000 ∧
    st.groups.length ≤ 180000 := by
  obtain ⟨paid, _, hp_sum, hp_wt, hu⟩ := h.paid_witness
  obtain ⟨_, hm_len⟩ := h.mmap63_bounds
  exact slabBounds_of_paidUserSlots h.state_inv h.pool_inv h.root_valid h.small_nested_valid
    h.med_nested_le h.cold_root_le h.cold_small_le hu (by omega) (by omega) (by omega)

theorem LiveSlabPoolStateInv.to_slabPoolInv_of_caps {cfg : SlabPoolBounds} {bb bk lb lk : Nat}
    {st : MallocngState} {pa pe sa se : Nat}
    (h : LiveSlabPoolStateInv cfg bb bk lb lk st pa pe sa se)
    (hcap_ma : 2200 ≤ cfg.maxMetaAreas)
    (hcap_phys : 515000000 ≤ cfg.maxSlottedPhys)
    (hcap_map : 52000 ≤ cfg.maxSlottedMappedGroups)
    (hcap_comb : 54200 ≤ cfg.maxMetaPlusSlottedMapped) :
    SlabPoolInv cfg st (pa + pe) (sa + se) := by
  obtain ⟨paid, _, hp_sum, hp_wt, hu⟩ := h.paid_witness
  obtain ⟨_, hm_len⟩ := h.mmap63_bounds
  exact slabPoolInv_of_paidUserSlots_of_caps h.state_inv h.pool_inv h.phys_conserved h.slots_conserved
    h.meta_areas_le hcap_ma hcap_phys hcap_map hcap_comb h.root_valid h.small_nested_valid
    h.med_nested_le h.cold_root_le h.cold_small_le hu (by omega) (by omega) (by omega)

theorem LiveSlabPoolStateInv.to_slabPoolInv {bb bk lb lk : Nat} {st : MallocngState}
    {pa pe sa se : Nat} (h : LiveSlabPoolStateInv DEFAULT_SLAB_BOUNDS bb bk lb lk st pa pe sa se) :
    SlabPoolInv DEFAULT_SLAB_BOUNDS st (pa + pe) (sa + se) :=
  h.to_slabPoolInv_of_caps (by decide) (by decide) (by decide) (by decide)

theorem LiveSlabPoolStateInv.pre_call_headroom {bb bk lb lk : Nat} {st : MallocngState}
    {pa pe sa se : Nat} (h : LiveSlabPoolStateInv DEFAULT_SLAB_BOUNDS bb bk lb lk st pa pe sa se) :
    (∀ req, req ≤ SLAB_REGIME2_MAX_REQ →
      req ≤ 2 ^ 30 ∧ req ≤ MAX_MALLOC_REQ ∧
      mmapAllocPageBytes req 4080 ≤ GIB2_SLOT_BYTES ∧
      mallocPhysCost req ≤ reallocPhysCost req ∧
      mallocSlotsCost req ≤ reallocSlotsCost req ∧
      reallocPhysCost req ≤ pa + pe ∧ reallocSlotsCost req ≤ sa + se) ∧
    (st.availMetaAreas = 0 →
      st.metaAllocShift ≤ 17 ∧
      4096 * 2 ^ (st.metaAllocShift + 1) ≤ 2 ^ 30 ∧
      4096 * 2 ^ (st.metaAllocShift + 1) < GIB2_SLOT_BYTES) := by
  obtain ⟨_, h2, h3⟩ := default_slabPool_budget_sufficient h.to_slabPoolInv
  obtain ⟨hm_phys, hm_cnt⟩ := h.mmap63_bounds
  refine ⟨fun req hr => ?_, h3⟩
  have hr200 : req ≤ 209715200 := by unfold SLAB_REGIME2_MAX_REQ at hr; exact hr
  have hmax : MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
  have hslot : mmapAllocPageBytes req 4080 ≤ GIB2_SLOT_BYTES := by
    unfold mmapAllocPageBytes GIB2_SLOT_BYTES Arm64.Process.pageAlignUp Arm64.Obj.pageSize
    exact Nat.le_trans (Nat.div_mul_le_self _ 4096) (by omega)
  obtain ⟨m1, m2, m3, m4⟩ := h2 req hr hm_phys (by omega)
  exact ⟨by omega, by omega, hslot, m1, m2, by omega, by omega⟩

theorem LiveSlabPoolStateInv.final_rebudget_of_cfg {cfg : SlabPoolBounds} {bb bk lb lk : Nat}
    {st : MallocngState} {pa pe sa se physNeed slotsNeed : Nat}
    (h : LiveSlabPoolStateInv cfg bb bk lb lk st pa pe sa se)
    (hphys_fit : 1094011200 + physNeed ≤ cfg.physInit)
    (hslots_fit : 108680 + slotsNeed ≤ cfg.slotsInit) :
    physNeed ≤ pa + pe ∧ slotsNeed ≤ sa + se ∧
    ∃ pe2 se2, physNeed + pe2 = pa + pe ∧ slotsNeed + se2 = sa + se := by
  obtain ⟨hp_part, hs_part⟩ := heapUsed_partition_of_inv h.state_inv
  have hs_part' : heapSlotsUsed st = 2 * st.metaAreas.length +
      2 * slottedMappedGroupCount st +
      2 * (st.groups.filter (fun g => g.sc == MMAP_SC)).length := hs_part
  have ⟨hsl_phys, hsl_map, _⟩ := h.slabBounds
  have ⟨hm_phys, hm_cnt⟩ := h.mmap63_bounds
  have hma := h.meta_areas_le
  have hpc := h.phys_conserved
  have hsc := h.slots_conserved
  exact ⟨by omega, by omega, pa + pe - physNeed, sa + se - slotsNeed, by omega, by omega⟩

theorem LiveSlabPoolStateInv_final_rebudget {bb bk lb lk : Nat} {st : MallocngState}
    {pa pe sa se : Nat} (h : LiveSlabPoolStateInv DEFAULT_SLAB_BOUNDS bb bk lb lk st pa pe sa se) :
    67108864 ≤ pa + pe ∧ 64 ≤ sa + se ∧
    ∃ pe2 se2, 67108864 + pe2 = pa + pe ∧ 64 + se2 = sa + se :=
  h.final_rebudget_of_cfg (by decide) (by decide)

abbrev LiveSlabPoolStateInv.final_rebudget := @LiveSlabPoolStateInv_final_rebudget

/-! ## 2. Entry Bridge from `SlabPoolStateInv` & Slotted Allocation -/

private theorem range'_getD_sum_le :
    ∀ (xs : List Nat) (lo : Nat),
      ((List.range' lo xs.length).map (fun i => xs.getD (i - lo) 0)).sum = xs.sum
  | [], _ => rfl
  | x :: tl, lo => by
    have ih := range'_getD_sum_le tl (lo + 1)
    simp only [List.length_cons, List.range'_succ, List.map_cons, List.sum_cons, Nat.sub_self]
    have hcongr : List.map (fun i => (x :: tl).getD (i - lo) 0) (List.range' (lo + 1) tl.length) =
        List.map (fun i => tl.getD (i - (lo + 1)) 0) (List.range' (lo + 1) tl.length) :=
      List.map_congr_left fun i hi => by
        obtain ⟨j, _, rfl⟩ := List.mem_range'.mp hi
        have h1 : lo + 1 + 1 * j - lo = j + 1 := by omega
        have h2 : lo + 1 + 1 * j - (lo + 1) = j := by omega
        rw [h1, h2]; simp [List.getD]
    rw [hcongr, ih]; simp [List.getD]

/-- Convert a pre-phase `SlabPoolStateInv cfg` (`tempUsed = 0`, `permSlottedCount = 0`) into
    `LiveSlabPoolStateInv cfg` at `liveBytes = 0, liveBlocks = 0`. -/
theorem SlabPoolStateInv.toLiveSlabPoolStateInv {cfg : SlabPoolBounds} {b : PurePoolBudget}
    {tempTable : Nat → Option (List (BitVec 8))} {st : MallocngState} {pa pe sa se : Nat}
    (h : SlabPoolStateInv cfg b tempTable st pa pe sa se)
    (htemp0 : b.tempUsed = 0)
    (hperm0 : b.permSlottedCount = 0 ∧ b.permSlottedWeight = 0)
    (hcnt_le : b.structSlottedCount + b.mmapCount ≤ 106)
    (hcap_le : b.mmapPhysCapSum ≤ 260000000) :
    LiveSlabPoolStateInv cfg 280000000 (b.structSlottedCount + b.mmapCount) 0 0 st pa pe sa se := by
  obtain ⟨paid, hp_len, hp_sum, hp_wt, hp_nt, hp_u⟩ := h.paid_witness
  have hgw := inv_group_wf h.state_inv
  have hnd := inv_allUserAllocIds_nodup h.state_inv
  have hltc0 : liveTempCount st tempTable = 0 := by have := h.liveTempCount_le; omega
  have hsplit : ∀ (f : GroupDesc → Nat),
      (st.groups.map f).sum =
        ((st.groups.filter (fun g => decide (g.sc < 48))).map f).sum +
        ((st.groups.filter (fun g => g.sc == MMAP_SC)).map f).sum := by
    intro f
    suffices hs : ∀ gs : List GroupDesc, (∀ g ∈ gs, g.sc < 48 ∨ g.sc = MMAP_SC) →
        (gs.map f).sum = ((gs.filter (fun g => decide (g.sc < 48))).map f).sum +
          ((gs.filter (fun g => g.sc == MMAP_SC)).map f).sum from
      hs st.groups fun g hg => (hgw g hg).2.2.2.2.2.2.2.2.1
    intro gs hgs; induction gs with
    | nil => rfl
    | cons g tl ih =>
      have htl := ih fun x hx => hgs x (List.mem_cons_of_mem _ hx)
      rcases hgs g List.mem_cons_self with h48 | h63
      · simp [h48, beq_false_of_ne (by unfold MMAP_SC; omega : g.sc ≠ MMAP_SC), htl]; omega
      · simp [h63, show ¬ MMAP_SC < 48 by decide, htl]; omega
  have hsl_cnt : ((st.groups.filter (fun g => decide (g.sc < 48))).map
      (fun g => (groupUserAllocReqs g).length)).sum ≤ b.structSlottedCount := by
    have h1 : ((st.groups.filter (fun g => decide (g.sc < 48))).map
        (fun g => (groupUserAllocReqs g).length)).sum =
        ((st.groups.filter (fun g => decide (g.sc < 48))).map GroupDesc.userAllocCount).sum := by
      congr 1; exact List.map_congr_left fun g _ => (userAllocCount_eq_reqs_length g).symm
    have h2 := filter_sum_by_sc (fun g => decide (g.sc < 48)) GroupDesc.userAllocCount 0 48 st.groups
      fun g _ hb => ⟨Nat.zero_le _, of_decide_eq_true hb⟩
    have h3 : ((List.range' 0 48).map (fun c =>
        ((st.groups.filter (fun g => (g.sc == c) && decide (g.sc < 48))).map
          GroupDesc.userAllocCount).sum)).sum ≤
        ((List.range' 0 48).map (fun c => paid.getD c 0)).sum :=
      list_map_sum_le _ _ _ fun c hc => by
        have hc48 : c < 48 := by obtain ⟨j, hj, rfl⟩ := List.mem_range'.mp hc; omega
        have hflt : st.groups.filter (fun g => (g.sc == c) && decide (g.sc < 48)) =
            st.groups.filter (·.sc == c) := by
          congr 1; funext g
          by_cases he : g.sc = c
          · simp [he, hc48]
          · simp [beq_false_of_ne he]
        rw [hflt]
        have hu_c := userAllocSlotsAt_le_nonTemp_add_temp tempTable c hnd
        have hnt_c := hp_nt c hc48
        unfold userAllocSlotsAt at hu_c; omega
    have h4 := range'_getD_sum_le paid 0
    simp only [hp_len, Nat.sub_zero] at h4
    omega
  have htot_cnt : (allUserAllocIds st).length ≤ b.structSlottedCount + b.mmapCount := by
    rw [allUserAllocIds_length_eq_reqs, hsplit (fun g => (groupUserAllocReqs g).length)]
    have := h.live_mmap_cnt; unfold liveMmapCount at this; omega
  have hsl_bytes : ((st.groups.filter (fun g => decide (g.sc < 48))).map
      (fun g => (groupUserAllocReqs g).sum)).sum ≤ 131052 * b.structSlottedCount := by
    have hper : ∀ g ∈ st.groups.filter (fun g => decide (g.sc < 48)),
        (groupUserAllocReqs g).sum ≤ 131052 * (groupUserAllocReqs g).length := fun g hg => by
      obtain ⟨hgm, hgb⟩ := List.mem_filter.mp hg
      have hlt := h.slotted_req_lt g hgm (of_decide_eq_true hgb)
      have hm : MMAP_THRESHOLD = 131052 := rfl
      suffices hs : ∀ rs : List Nat, (∀ r ∈ rs, r < MMAP_THRESHOLD) → rs.sum ≤ 131052 * rs.length from
        hs _ hlt
      intro rs hrs; induction rs with
      | nil => simp
      | cons r tl ih =>
        have hr := hrs r List.mem_cons_self
        have htl := ih fun x hx => hrs x (List.mem_cons_of_mem _ hx)
        simp only [List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]; omega
    have hle := list_map_sum_le (fun g => (groupUserAllocReqs g).sum)
      (fun g => 131052 * (groupUserAllocReqs g).length) _ hper
    have hmul : ∀ xs : List GroupDesc,
        (xs.map (fun g => 131052 * (groupUserAllocReqs g).length)).sum =
          131052 * (xs.map (fun g => (groupUserAllocReqs g).length)).sum := by
      intro xs; induction xs with
      | nil => simp
      | cons _ _ ih => simp [ih, Nat.mul_add]
    rw [hmul] at hle
    exact Nat.le_trans hle (Nat.mul_le_mul_left 131052 hsl_cnt)
  have hm63_bytes : ((st.groups.filter (fun g => g.sc == MMAP_SC)).map
      (fun g => (groupUserAllocReqs g).sum)).sum ≤ liveMmapCapSum st := by
    unfold liveMmapCapSum
    refine list_map_sum_le _ _ _ fun g hg => ?_
    obtain ⟨hgm, hgb⟩ := List.mem_filter.mp hg
    have hge := h.mmap63_req_ge g hgm (eq_of_beq hgb)
    suffices hs : ∀ rs : List Nat, (∀ r ∈ rs, MMAP_THRESHOLD ≤ r) →
        rs.sum ≤ (rs.map pureMmapPhysCap).sum from
      hs _ hge
    intro rs hrs; induction rs with
    | nil => simp
    | cons r tl ih =>
      have hr := hrs r List.mem_cons_self
      have htl := ih fun x hx => hrs x (List.mem_cons_of_mem _ hx)
      have hcap : r ≤ pureMmapPhysCap r := by
        unfold pureMmapPhysCap Arm64.Process.pageAlignUp Arm64.Obj.pageSize
        simp only [hr, ↓reduceIte]; omega
      simp only [List.sum_cons, List.map_cons]; omega
  exact {
    base_bounds := ⟨hcnt_le, by decide⟩
    live_bounds := ⟨by decide, by decide⟩
    state_inv := h.state_inv, pool_inv := h.pool_inv
    phys_conserved := h.phys_conserved, slots_conserved := h.slots_conserved
    meta_areas_le := h.meta_areas_le
    root_valid := h.root_valid, small_nested_valid := h.small_nested_valid
    med_nested_le := h.med_nested_le, cold_root_le := h.cold_root_le, cold_small_le := h.cold_small_le
    slotted_req_lt := h.slotted_req_lt, mmap63_req_ge := h.mmap63_req_ge
    total_count_le := by omega
    byte_sum_le := by
      unfold liveUserAllocByteSum
      rw [hsplit (fun g => (groupUserAllocReqs g).sum)]
      have := h.live_mmap_cap; omega
    paid_witness := ⟨paid, hp_len, by have := h.budget_bounds.2.1.1; omega,
      by have := h.budget_bounds.2.1.2; omega, hp_u⟩ }

/-- Pure slotted (`1 ≤ req < MMAP_THRESHOLD`, `sc < 48`) allocation transition for
    `LiveSlabPoolStateInv cfg`. -/
theorem LiveSlabPoolStateInv_alloc_slotted
    {cfg : SlabPoolBounds} {bb bk lb lk : Nat} {st stMid stOut : MallocngState}
    {req sc gPos off allocId pa pe sa se physRem slotsRem : Nat}
    (h : LiveSlabPoolStateInv cfg bb bk lb lk st pa pe sa se)
    (hlb' : lb + req ≤ 280000000) (hlk' : lk + 1 ≤ 34)
    (hlt_thr : req < MMAP_THRESHOLD)
    (hsc48 : sc < 48)
    (hinvOut : MallocngStateInv stOut)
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
    LiveSlabPoolStateInv cfg bb bk (lb + req) (lk + 1) stOut physRem pe slotsRem se := by
  obtain ⟨hg_sc, hidx, hdr3, hfree⟩ := allocSlotPostOk_free_slot hgPos hok
  obtain ⟨hgPos_ok, _, hpoolOut0, _, _, _, _⟩ :=
    PoolStructInv_commitUserAlloc_of_postOk (off := off) hsc48 hok (hex 0 (h.pool_inv.toInFlight 0))
  have hpoolOut : PoolStructInv stOut := by
    have : hgPos_ok = hgPos := Subsingleton.elim _ _; subst this; exact hstOut ▸ hpoolOut0
  obtain ⟨_, _, htr⟩ := hot
  obtain ⟨_, _, _, _, _, hma_step, hmed_step, _⟩ := htr.derived hsc48
  obtain ⟨hrv_mid, hpref_mid, hnew_mid, hcross_mid, hu_step, hcr_step, hcs_step⟩ :=
    AllocSlotStepTrace_slab_step hsc48 htr
  let gOut : GroupDesc := { (stMid.groups[gPos]'hgPos) with
    availMask := popLowestBit32 (stMid.groups[gPos]'hgPos).availMask
    slots := (stMid.groups[gPos]'hgPos).slots.set
      (ctz32Pure (stMid.groups[gPos]'hgPos).availMask) (.userAlloc stMid.nextAllocId req off) }
  have hstOut_eq : stOut = commitUserAllocState stMid gPos gOut := hstOut
  obtain ⟨hpref_com, hu_com, hn_com, hcr_com, hcs_com, hps_com, hcg_com, hrv_com, hp_com, hs_com, hbyte_com⟩ :=
    commitUserAlloc_slab_preserve hgPos hidx hfree (rfl : gOut = _)
  rw [← hstOut_eq] at hpref_com hu_com hn_com hcr_com hcs_com hps_com hcg_com hrv_com hp_com hs_com hbyte_com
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
  obtain ⟨hreqs_mid, hm63_reqs_mid, hbyte_tr⟩ := AllocSlotStepTrace_reqs_preserve hsc48 htr
  have hgrps_out : stOut.groups = stMid.groups.set gPos gOut := by simp [hstOut_eq, commitUserAllocState]
  have hm63_reqs_out : (stOut.groups.filter (·.sc == MMAP_SC)).map groupUserAllocReqs =
      (st.groups.filter (·.sc == MMAP_SC)).map groupUserAllocReqs := by
    have hg_ne63 : ((stMid.groups[gPos]'hgPos).sc == MMAP_SC) = false :=
      beq_false_of_ne (by rw [hg_sc]; unfold MMAP_SC; omega)
    rw [hgrps_out, filter_set_false (·.sc == MMAP_SC) stMid.groups hgPos gOut hg_ne63 hg_ne63, hm63_reqs_mid]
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
  obtain ⟨hall_tr, _⟩ := AllocSlotStepTrace_userAllocIds_eq htr
  have hnd_st : (allUserAllocIds st).Nodup := inv_allUserAllocIds_nodup h.state_inv
  have hnd_out : (allUserAllocIds stOut).Nodup := inv_allUserAllocIds_nodup hinvOut
  obtain ⟨hfresh_mid, hall_iff, _⟩ := commitUserAlloc_ids_iff hgPos hidx
    (allocId := allocId) (req := req) (off := off) hfree
    (by simp [gOut]) (by simp [gOut, haid_mid]) hgrps_out hnd_out
  have hlen_out : (allUserAllocIds stOut).length = (allUserAllocIds st).length + 1 := by
    have hins := nodup_filter_len_insert (fun _ => true) (fun _ => true) hnd_st hnd_out
      (hall_tr ▸ hfresh_mid) (fun x => by rw [← hall_tr]; exact hall_iff x) (fun _ _ => rfl)
    have htr_f : ∀ xs : List Nat, xs.filter (fun _ => true) = xs := fun xs => by
      induction xs with | nil => rfl | cons _ _ ih => simp [ih]
    rw [htr_f, htr_f] at hins; simpa using hins
  obtain ⟨paid, hp_len, hp_sum, hp_wt, hp_u⟩ := h.paid_witness
  have hnpc_le : ∀ r, nestedParentSlotsAt st r ≤ nestedParentCap paid r :=
    (nestedParentSlotsAt_le_cap h.state_inv h.pool_inv h.root_valid h.med_nested_le
      h.small_nested_valid h.cold_small_le fun s hs => by
        have := hp_u s (by omega); unfold nestedParentCap at this
        simpa [show ¬(14 ≤ s ∧ s ≤ 23) by omega] using this).1
  have hp_u_out : ∀ c < 48, usageAtSc stOut c ≤ paid.getD c 0 + nestedParentCap paid c + 172 := by
    intro c hc; rw [hu_com c]
    rcases hu_step c hc with heq | ⟨hfull, _⟩
    · rw [heq]; exact hp_u c hc
    · have := full_class_usage_eq h.state_inv hfull
      have := userAllocSlotsAt_le_all_length st c
      have := h.total_count_le; have := h.base_bounds.1; have := h.live_bounds.1
      have := hnpc_le c; omega
  have hm63_cnt_out : (stOut.groups.filter (·.sc == MMAP_SC)).length ≤ 140 := by
    rw [(mmap63_phys_and_count_le_live hinvOut hpoolOut hm63_req_out).2]
    have hc := (liveMmap_le_byteSum_and_totalCount stOut).2
    rw [← allUserAllocIds_length_eq_reqs] at hc
    have := h.total_count_le; have := h.base_bounds.1; omega
  obtain ⟨_, _, hgrps_len_out⟩ := slabBounds_of_paidUserSlots hinvOut hpoolOut hrv_out hsnc_out
    hmed_out hcr_out hcs_out hp_u_out (by omega) (by omega) (by omega)
  have hma_out : stOut.metaAreas.length ≤ 2200 := by
    have hma_eq : stOut.metaAreas.length = stMid.metaAreas.length := by simp [hstOut_eq, commitUserAllocState]
    have hgl_eq : stOut.groups.length = stMid.groups.length := by simp [hstOut_eq, commitUserAllocState]
    rw [hma_eq]
    rcases hma_step 0 (h.pool_inv.toInFlight 0) with heq | ⟨_, _⟩
    · rw [heq]; exact h.meta_areas_le
    · omega
  exact {
    base_bounds := h.base_bounds, live_bounds := ⟨hlk', hlb'⟩
    state_inv := hinvOut, pool_inv := hpoolOut
    phys_conserved := by rw [hp_com]; have := h.phys_conserved; omega
    slots_conserved := by rw [hs_com]; have := h.slots_conserved; omega
    meta_areas_le := hma_out, root_valid := hrv_out, small_nested_valid := hsnc_out
    med_nested_le := hmed_out, cold_root_le := hcr_out, cold_small_le := hcs_out
    slotted_req_lt := hsl_req_out, mmap63_req_ge := hm63_req_out
    total_count_le := by have := h.total_count_le; omega
    byte_sum_le := by rw [hbyte_com, hbyte_tr]; have := h.byte_sum_le; omega
    paid_witness := ⟨paid, hp_len, hp_sum, hp_wt, hp_u_out⟩ }

end VerifiedLibraries.Mallocng.Pure

end
