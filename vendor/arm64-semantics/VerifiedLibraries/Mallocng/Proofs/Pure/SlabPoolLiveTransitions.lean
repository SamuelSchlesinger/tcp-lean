/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolLiveInv
import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolTransitions
import VerifiedLibraries.Mallocng.Proofs.Pure.ReallocSlackPure

/-!
# Pure `LiveSlabPoolStateInv` Transitions (`VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolLiveTransitions`)

Completes all remaining `SlabPoolBounds`-parametric pure transitions for `LiveSlabPoolStateInv`:
1. Individual-`mmap` (`sc = 63`) `malloc` (`LiveSlabPoolStateInv_alloc_mmap63`).
2. `free` (`LiveSlabPoolStateInv_free`).
3. In-place slack & `sc = 63` `mremap` growth `realloc`
   (`LiveSlabPoolStateInv_realloc_in_place`, `LiveSlabPoolStateInv_realloc_mremap`).

Imports **only** `ProofLib.Pure` and `VerifiedLibraries.Mallocng.Proofs.Pure.*`
(`pure-import-boundary`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng.Pure

/-! ## 1. Individual-`mmap` (`sc = 63`) `malloc` Transition -/

/-- Pure individual-`mmap` (`MMAP_THRESHOLD ≤ req`, `sc = 63`) allocation transition for
    `LiveSlabPoolStateInv cfg`. -/
theorem LiveSlabPoolStateInv_alloc_mmap63
    {cfg : SlabPoolBounds} {bb bk lb lk : Nat} {st stOut : MallocngState} {newG : GroupDesc}
    {req off pa pe sa se physRem slotsRem : Nat}
    (h : LiveSlabPoolStateInv cfg bb bk lb lk st pa pe sa se)
    (hlb' : lb + req ≤ 280000000) (hlk' : lk + 1 ≤ 34)
    (hge_thr : MMAP_THRESHOLD ≤ req)
    (hpa_ge : Arm64.Process.pageAlignUp (req + 20) + 4096 ≤ pa)
    (hsa_ge : 4 ≤ sa)
    (hinvOut : MallocngStateInv stOut) (hpoolOut : PoolStructInv stOut)
    (hsc63 : newG.sc = MMAP_SC) (hmp_pos : 0 < newG.mapPages)
    (hpb_eq : newG.physBytes = Arm64.Process.pageAlignUp (req + 20))
    (hsl : newG.slots = [.userAlloc st.nextAllocId req off])
    (hgrps : stOut.groups = st.groups ++ [newG])
    (hma_cases :
      (stOut.metaAreas.length = st.metaAreas.length ∧
        physRem = pa - Arm64.Process.pageAlignUp (req + 20) ∧ slotsRem = sa - 2) ∨
      (st.freeMetaRing = [] ∧ st.availMetaCount = 0 ∧
        stOut.metaAreas.length = st.metaAreas.length + 1 ∧
        pa - Arm64.Process.pageAlignUp (req + 20) - 4096 ≤ physRem ∧ sa - 4 ≤ slotsRem)) :
    LiveSlabPoolStateInv cfg bb bk (lb + req) (lk + 1) stOut physRem pe slotsRem se := by
  have hne48 : ¬ newG.sc < 48 := by rw [hsc63]; unfold MMAP_SC; omega
  have hne_c : ∀ c < 48, (newG.sc == c) = false := fun c _ =>
    beq_false_of_ne (by rw [hsc63]; unfold MMAP_SC; omega)
  have hrv_out : ∀ g ∈ stOut.groups, RootGroupValid g := fun g hg => by
    rw [hgrps, List.mem_append, List.mem_singleton] at hg
    exact hg.elim (h.root_valid g) fun heq => fun hlt => absurd (heq ▸ hlt) hne48
  have hsnc_out : ∀ g ∈ stOut.groups, SmallNestedChildValid stOut g := by
    intro cg hcg hmp0 hle8
    rw [hgrps, List.mem_append, List.mem_singleton] at hcg
    rcases hcg with hold | heq_cg
    · obtain ⟨c1, c2, c3, c4⟩ := h.small_nested_valid cg hold hmp0 hle8
      refine ⟨c1, c2, c3, fun h6 hb0 pg hpg idx hps => ?_⟩
      rw [hgrps, List.mem_append, List.mem_singleton] at hpg
      rcases hpg with hp_old | heq_pg
      · exact c4 h6 hb0 pg hp_old idx hps
      · subst heq_pg
        obtain ⟨pg0, hpg0, hid0, _⟩ :=
          h.state_inv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 cg hold pg.groupId idx hps
        have hgid_nd := inv_group_nodup hinvOut
        rw [hgrps, List.map_append, List.nodup_append] at hgid_nd
        exact absurd hid0 (hgid_nd.2.2 pg0.groupId (List.mem_map_of_mem hpg0) pg.groupId (by simp))
    · subst heq_cg; omega
  have hmed_out : ∀ c, 9 ≤ c → c ≤ 19 → nestedSlotsAtSc stOut c ≤ 159 := fun c h9 h19 => by
    have heq : nestedSlotsAtSc stOut c = nestedSlotsAtSc st c := by
      unfold nestedSlotsAtSc; rw [hgrps, List.filter_append, List.filter_cons, hne_c c (by omega)]; simp
    rw [heq]; exact h.med_nested_le c h9 h19
  have hcr_out : ∀ c < 48, coldRootSlotsAt stOut c ≤ if 9 ≤ c ∧ c ≤ 27 then 159 else 0 := fun c hc => by
    have heq : coldRootSlotsAt stOut c = coldRootSlotsAt st c := by
      unfold coldRootSlotsAt; rw [hgrps, List.filter_append, List.filter_cons, hne_c c hc]; simp
    rw [heq]; exact h.cold_root_le c hc
  have hcs_out : ∀ c ≤ 8, coldSmallNestedSlotsAt stOut c ≤ if 1 ≤ c then 154 else 0 := fun c hc => by
    have heq : coldSmallNestedSlotsAt stOut c = coldSmallNestedSlotsAt st c := by
      unfold coldSmallNestedSlotsAt; rw [hgrps, List.filter_append, List.filter_cons, hne_c c (by omega)]; simp
    rw [heq]; exact h.cold_small_le c hc
  have hsl_req_out : ∀ g ∈ stOut.groups, g.sc < 48 → ∀ r ∈ groupUserAllocReqs g, r < MMAP_THRESHOLD := by
    intro g hg hlt48; rw [hgrps, List.mem_append, List.mem_singleton] at hg
    exact hg.elim (fun hold => h.slotted_req_lt g hold hlt48) fun heq => absurd (heq ▸ hlt48) hne48
  have hm63_req_out : ∀ g ∈ stOut.groups, g.sc = MMAP_SC → ∀ r ∈ groupUserAllocReqs g, MMAP_THRESHOLD ≤ r := by
    intro g hg h63 r hr; rw [hgrps, List.mem_append, List.mem_singleton] at hg
    rcases hg with hold | heq
    · exact h.mmap63_req_ge g hold h63 r hr
    · subst heq; unfold groupUserAllocReqs at hr; rw [hsl] at hr; simp [slotUserAllocReq] at hr; omega
  have hlen_out : (allUserAllocIds stOut).length = (allUserAllocIds st).length + 1 := by
    have hnew_ids : userAllocIds newG = [st.nextAllocId] := by unfold userAllocIds; rw [hsl]; rfl
    unfold allUserAllocIds; rw [hgrps, List.flatMap_append, List.flatMap_singleton, hnew_ids, List.length_append]; simp
  have hbyte_out : liveUserAllocByteSum stOut = liveUserAllocByteSum st + req := by
    unfold liveUserAllocByteSum
    rw [hgrps, List.map_append, List.sum_append, List.map_singleton]
    simp [groupUserAllocReqs, hsl, slotUserAllocReq]
  obtain ⟨paid, hp_len, hp_sum, hp_wt, hp_u⟩ := h.paid_witness
  have hu_out : ∀ c < 48, usageAtSc stOut c = usageAtSc st c := fun c hc => by
    unfold usageAtSc; rw [hgrps, List.filter_append, List.filter_cons, hne_c c hc]; simp
  have hma_out : stOut.metaAreas.length ≤ 2200 := by
    rcases hma_cases with ⟨heq, _, _⟩ | ⟨hf0, ha0, hinc, _, _⟩
    · rw [heq]; exact h.meta_areas_le
    · have ⟨_, _, hgrps_st⟩ := h.slabBounds
      have hms := h.pool_inv.meta_supply; rw [hf0, ha0] at hms; simp only [List.length_nil] at hms; omega
  have hphys_sum : (stOut.groups.map GroupDesc.physBytes).sum =
      (st.groups.map GroupDesc.physBytes).sum + Arm64.Process.pageAlignUp (req + 20) := by
    rw [hgrps, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hpb_eq]
  have hmc_out : mappedGroupCount stOut = mappedGroupCount st + 1 := by
    unfold mappedGroupCount; rw [hgrps, List.filter_append, List.filter_cons]; simp [hmp_pos]
  exact {
    base_bounds := h.base_bounds, live_bounds := ⟨hlk', hlb'⟩
    state_inv := hinvOut, pool_inv := hpoolOut
    phys_conserved := by
      have hpc := h.phys_conserved; unfold heapPhysUsed at hpc ⊢; rw [hphys_sum]
      rcases hma_cases with ⟨hm, hp_rem, _⟩ | ⟨_, _, hm, hp_rem, _⟩ <;> omega
    slots_conserved := by
      have hsc := h.slots_conserved; unfold heapSlotsUsed at hsc ⊢; rw [hmc_out]
      rcases hma_cases with ⟨hm, _, hs_rem⟩ | ⟨_, _, hm, _, hs_rem⟩ <;> omega
    meta_areas_le := hma_out, root_valid := hrv_out, small_nested_valid := hsnc_out
    med_nested_le := hmed_out, cold_root_le := hcr_out, cold_small_le := hcs_out
    slotted_req_lt := hsl_req_out, mmap63_req_ge := hm63_req_out
    total_count_le := by have := h.total_count_le; omega
    byte_sum_le := by rw [hbyte_out]; have := h.byte_sum_le; omega
    paid_witness := ⟨paid, hp_len, hp_sum, hp_wt, fun c hc => by rw [hu_out c hc]; exact hp_u c hc⟩ }

/-! ## 2. `free` Transition -/

/-- Pure `free` transition for `LiveSlabPoolStateInv cfg` (`req ≤ lb`, `1 ≤ lk`). -/
theorem LiveSlabPoolStateInv_free
    {cfg : SlabPoolBounds} {bb bk lb lk : Nat} {st stOut : MallocngState}
    {gPos idx allocId req off unmapPages pa pe sa se : Nat} {hdr3 : BitVec 8 × BitVec 16}
    (h : LiveSlabPoolStateInv cfg bb bk lb lk st pa pe sa se)
    (hreq_lb : req ≤ lb) (hlk1 : 1 ≤ lk)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hinvOut : MallocngStateInv stOut) (hpoolOut : PoolStructInv stOut)
    (htbl : stOut.allocTable = fun k' => if k' = allocId then some [] else st.allocTable k')
    (hma_eq : stOut.metaAreas.length = st.metaAreas.length)
    (hphys_sum : (stOut.groups.map GroupDesc.physBytes).sum + unmapPages * 4096 =
      (st.groups.map GroupDesc.physBytes).sum)
    (hmc_eq : (stOut.groups.filter (fun g => decide (0 < g.mapPages))).length +
      (if 0 < unmapPages then 1 else 0) =
      (st.groups.filter (fun g => decide (0 < g.mapPages))).length)
    (href_le : freePhysRefund req ≤ unmapPages * 4096)
    (hsub_vac : PureGroupsSubPreserved stOut.groups (vacateSlotState st gPos idx hdr3).groups) :
    LiveSlabPoolStateInv cfg bb bk (lb - req) (lk - 1) stOut
      (pa + freePhysRefund req) (pe + (unmapPages * 4096 - freePhysRefund req))
      sa (se + (if 0 < unmapPages then 2 else 0)) := by
  let stVac := vacateSlotState st gPos idx hdr3
  let g0 := st.groups[gPos]'hgPos
  let g1 : GroupDesc := { g0 with slots := g0.slots.set idx (.free (some hdr3)) }
  have hvac_grps : stVac.groups = st.groups.set gPos g1 := by
    dsimp only [stVac, vacateSlotState, g0, g1]; rw [List.getElem?_eq_getElem hgPos]
  obtain ⟨preR, postR, hg0_reqs, hg1_reqs⟩ := filterMap_set_split slotUserAllocReq g0.slots hidx (.free (some hdr3))
  rw [hsl] at hg0_reqs; dsimp only [slotUserAllocReq, Option.toList] at hg0_reqs hg1_reqs
  rw [List.append_assoc, List.singleton_append] at hg0_reqs; rw [List.append_nil] at hg1_reqs
  have hsub_orig : ∀ gOut ∈ stOut.groups, ∃ g ∈ st.groups,
      gOut.groupId = g.groupId ∧ gOut.sc = g.sc ∧ gOut.lastIdx = g.lastIdx ∧
      gOut.mapPages = g.mapPages ∧ gOut.stride = g.stride ∧ gOut.parentSlot = g.parentSlot ∧
      (∀ r ∈ groupUserAllocReqs gOut, r ∈ groupUserAllocReqs g) := by
    intro gOut hgOut
    obtain ⟨gv, hgv, e1, e2, e3, e4, e5, e6, e7⟩ := hsub_vac gOut hgOut
    rw [hvac_grps] at hgv
    rcases List.mem_or_eq_of_mem_set hgv with hm | rfl
    · exact ⟨gv, hm, e1, e2, e3, e4, e5, e6, fun r hr => e7 ▸ hr⟩
    · refine ⟨g0, List.getElem_mem hgPos, e1, e2, e3, e4, e5, e6, fun r hr => ?_⟩
      rw [e7] at hr; unfold groupUserAllocReqs at hr ⊢; dsimp only [g1] at hr
      rw [hg1_reqs, List.mem_append] at hr; rw [hg0_reqs]
      exact hr.elim (List.mem_append_left _) fun hp => List.mem_append_right _ (List.mem_cons_of_mem _ hp)
  have hgid_out := inv_group_nodup hinvOut
  have hgid_st := inv_group_nodup h.state_inv
  have hgid_vac : (stVac.groups.map GroupDesc.groupId).Nodup := by
    have heq : stVac.groups.map GroupDesc.groupId = st.groups.map GroupDesc.groupId := by
      rw [hvac_grps, List.map_set]
      have hid : g1.groupId = (st.groups.map GroupDesc.groupId)[gPos]'(by simp [hgPos]) := by simp [g1, g0]
      rw [hid, List.set_getElem_self]
    rw [heq]; exact hgid_st
  have hmon : ∀ (p : GroupDesc → Bool) (f : GroupDesc → Nat),
      (∀ gOut g, gOut.sc = g.sc → gOut.lastIdx = g.lastIdx → gOut.mapPages = g.mapPages →
        p gOut = p g ∧ f gOut = f g) →
      ((stOut.groups.filter p).map f).sum ≤ ((st.groups.filter p).map f).sum :=
    fun p f hpf => nodup_sub_filter_sum_le hgid_out hgid_st p f fun gOut hgOut => by
      obtain ⟨g, hm, eid, esc, eli, emp, _, _, _⟩ := hsub_orig gOut hgOut
      obtain ⟨hp_eq, hf_eq⟩ := hpf gOut g esc eli emp
      exact ⟨g, hm, eid, fun hp => ⟨hp_eq.symm.trans hp, Nat.le_of_eq hf_eq⟩⟩
  obtain ⟨hrv_out, hsnc_out⟩ := root_and_small_nested_of_sub h.root_valid h.small_nested_valid
    fun gOut hgOut => by
      obtain ⟨g, hm, eid, esc, eli, emp, _, eps, _⟩ := hsub_orig gOut hgOut
      exact ⟨g, hm, eid, esc, fun _ => ⟨eli, emp, eps⟩⟩
  obtain ⟨hall_iff, _⟩ := tombstone_ids_iff h.state_inv hinvOut htbl
  have haid_in : allocId ∈ allUserAllocIds st := List.mem_flatMap.mpr
    ⟨g0, List.getElem_mem hgPos, by
      unfold userAllocIds; rw [List.mem_filterMap]
      exact ⟨.userAlloc allocId req off, hsl ▸ List.getElem_mem hidx, rfl⟩⟩
  have hlen_er : (allUserAllocIds stOut).length + 1 = (allUserAllocIds st).length := by
    have her := nodup_filter_len_erase (fun _ => true) (fun _ => true)
      (inv_allUserAllocIds_nodup h.state_inv) (inv_allUserAllocIds_nodup hinvOut) haid_in
      hall_iff (fun _ _ => rfl)
    have htr_f : ∀ xs : List Nat, xs.filter (fun _ => true) = xs := fun xs => by
      induction xs with | nil => rfl | cons _ _ ih => simp [ih]
    rw [htr_f, htr_f] at her; simpa using her
  have htr_g : ∀ xs : List GroupDesc, xs.filter (fun _ => true) = xs := fun xs => by
    induction xs with | nil => rfl | cons _ _ ih => simp [ih]
  have hbyte_vac : liveUserAllocByteSum stVac + req = liveUserAllocByteSum st := by
    have hs := filter_set_true_sum (fun _ => true) (fun g => (groupUserAllocReqs g).sum)
      st.groups hgPos g1 rfl rfl
    rw [htr_g, htr_g, ← hvac_grps] at hs
    have hg1_s : (groupUserAllocReqs g1).sum + req = (groupUserAllocReqs g0).sum := by
      unfold groupUserAllocReqs; dsimp only [g1, g0] at *; rw [hg1_reqs, hg0_reqs]
      simp only [List.sum_append, List.sum_cons]; omega
    dsimp only [g0] at hs hg1_s; unfold liveUserAllocByteSum; omega
  have hbyte_out_le : liveUserAllocByteSum stOut ≤ liveUserAllocByteSum stVac := by
    have hle := nodup_sub_filter_sum_le hgid_out hgid_vac (fun _ => true)
      (fun g => (groupUserAllocReqs g).sum) fun gOut hgOut => by
        obtain ⟨gv, hgv, eid, _, _, _, _, _, er⟩ := hsub_vac gOut hgOut
        exact ⟨gv, hgv, eid, fun _ => ⟨rfl, Nat.le_of_eq (by rw [er])⟩⟩
    rw [htr_g, htr_g] at hle; exact hle
  obtain ⟨paid, hp_len, hp_sum, hp_wt, hp_u⟩ := h.paid_witness
  exact {
    base_bounds := h.base_bounds
    live_bounds := ⟨by have := h.live_bounds.1; omega, by have := h.live_bounds.2; omega⟩
    state_inv := hinvOut, pool_inv := hpoolOut
    phys_conserved := by have hpc := h.phys_conserved; unfold heapPhysUsed at hpc ⊢; omega
    slots_conserved := by
      have hsc := h.slots_conserved; unfold heapSlotsUsed mappedGroupCount at hsc ⊢
      by_cases hup : 0 < unmapPages <;> simp only [hup, ↓reduceIte] at hmc_eq ⊢ <;> omega
    meta_areas_le := hma_eq ▸ h.meta_areas_le
    root_valid := hrv_out, small_nested_valid := hsnc_out
    med_nested_le := fun c h9 h19 => Nat.le_trans (hmon _ _ fun _ _ e1 e2 e3 => ⟨by rw [e1, e3], by rw [e2]⟩) (h.med_nested_le c h9 h19)
    cold_root_le := fun c hc => Nat.le_trans (hmon _ _ fun _ _ e1 e2 e3 => ⟨by unfold isColdRootGroup; rw [e1, e2, e3], by rw [e2]⟩) (h.cold_root_le c hc)
    cold_small_le := fun c hc => Nat.le_trans (hmon _ _ fun _ _ e1 e2 e3 => ⟨by unfold isColdSmallNested; rw [e1, e2, e3], by rw [e2]⟩) (h.cold_small_le c hc)
    slotted_req_lt := fun gOut hgOut h48 r hr => by
      obtain ⟨g, hm, _, esc, _, _, _, _, hsr⟩ := hsub_orig gOut hgOut
      exact h.slotted_req_lt g hm (esc ▸ h48) r (hsr r hr)
    mmap63_req_ge := fun gOut hgOut h63 r hr => by
      obtain ⟨g, hm, _, esc, _, _, _, _, hsr⟩ := hsub_orig gOut hgOut
      exact h.mmap63_req_ge g hm (esc ▸ h63) r (hsr r hr)
    total_count_le := by have := h.total_count_le; omega
    byte_sum_le := by have := h.byte_sum_le; omega
    paid_witness := ⟨paid, hp_len, hp_sum, hp_wt,
      fun c hc => Nat.le_trans (hmon _ _ fun _ _ e1 e2 _ => ⟨by rw [e1], by rw [e2]⟩) (hp_u c hc)⟩ }

/-! ## 3. In-Place & `sc = 63` `mremap` Growth `realloc` Transitions -/

/-- Pure in-place slack `realloc` growth for `LiveSlabPoolStateInv cfg`. -/
theorem LiveSlabPoolStateInv_realloc_in_place
    {cfg : SlabPoolBounds} {bb bk lb lk : Nat} {st : MallocngState}
    {gPos idx allocId oldReq newReq off pa pe sa se : Nat}
    (h : LiveSlabPoolStateInv cfg bb bk lb lk st pa pe sa se)
    (hold_lb : oldReq ≤ lb) (hlb' : lb - oldReq + newReq ≤ 280000000)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hsc48 : (st.groups[gPos]'hgPos).sc < 48)
    (hle : oldReq ≤ newReq)
    (hfit : newReq ≤ ((st.groups[gPos]'hgPos).stride - 4) - 16 * off)
    (hnew_lt : newReq < MMAP_THRESHOLD) :
    let stOut := inPlaceResizeState st gPos idx allocId newReq off
    let paOut := pa - reallocPhysCost newReq + freePhysRefund oldReq
    let peOut := pa - paOut + pe
    let saOut := sa - reallocSlotsCost newReq
    let seOut := sa - saOut + se
    LiveSlabPoolStateInv cfg bb bk (lb - oldReq + newReq) lk stOut paOut peOut saOut seOut := by
  intro stOut paOut peOut saOut seOut
  let g0 := st.groups[gPos]'hgPos
  let gOut : GroupDesc := { g0 with slots := g0.slots.set idx (.userAlloc allocId newReq off) }
  have hstOut_grps : stOut.groups = st.groups.set gPos gOut := by
    simp [stOut, inPlaceResizeState, hgPos, g0, gOut]
  have hsf := reallocSlotFacts_of_userAlloc (inv_group_wf h.state_inv g0 (List.getElem_mem hgPos)) hidx hsl
  have hfit_new : 16 * off + newReq + 4 ≤ (st.groups[gPos]'hgPos).stride := by
    have := hsf.fit_stride; dsimp only [g0] at *; omega
  have hinvOut : MallocngStateInv stOut :=
    (inPlaceResize_inv h.state_inv hgPos hidx hsl hsc48 hnew_lt hfit_new).1
  have hpoolOut : PoolStructInv stOut := (PoolStructInv_inPlaceResize h.pool_inv hgPos hidx hsl).1
  obtain ⟨hall_eq, _⟩ := inPlaceResize_ids_eq hgPos hidx hsl (newReq := newReq)
  obtain ⟨hp_eq, hs_eq⟩ := heapUsed_inPlaceResize (allocId := allocId) (newReq := newReq) (off := off) hgPos
  have hsum_eq : ∀ (p : GroupDesc → Bool) (f : GroupDesc → Nat),
      p gOut = p g0 → f gOut = f g0 →
      ((stOut.groups.filter p).map f).sum = ((st.groups.filter p).map f).sum :=
    fun p f hp hf => by rw [hstOut_grps]; exact filter_set_map_sum_eq st.groups hgPos gOut p f hp hf
  have hm63_flt : stOut.groups.filter (·.sc == MMAP_SC) = st.groups.filter (·.sc == MMAP_SC) := by
    have hne0 : ((st.groups[gPos]'hgPos).sc == MMAP_SC) = false := beq_false_of_ne (by unfold MMAP_SC; omega)
    rw [hstOut_grps]; exact filter_set_false (·.sc == MMAP_SC) st.groups hgPos gOut hne0 hne0
  obtain ⟨hrv_out, hsnc_out⟩ := root_and_small_nested_of_sub h.root_valid h.small_nested_valid
    fun gx hgx => by
      rw [hstOut_grps] at hgx
      rcases List.mem_or_eq_of_mem_set hgx with hm | rfl
      · exact ⟨gx, hm, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
      · exact ⟨g0, List.getElem_mem hgPos, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  obtain ⟨pre, post, h0, h1⟩ := filterMap_set_split slotUserAllocReq g0.slots hidx (.userAlloc allocId newReq off)
  rw [hsl] at h0; dsimp only [slotUserAllocReq, Option.toList] at h0 h1
  rw [List.append_assoc, List.singleton_append] at h0; rw [List.append_assoc, List.singleton_append] at h1
  have hbyte_rel : liveUserAllocByteSum stOut + oldReq = liveUserAllocByteSum st + newReq := by
    have htr : ∀ xs : List GroupDesc, xs.filter (fun _ => true) = xs := fun xs => by
      induction xs with | nil => rfl | cons _ _ ih => simp [ih]
    have hs := filter_set_true_sum (fun _ => true) (fun g => (groupUserAllocReqs g).sum)
      st.groups hgPos gOut rfl rfl
    rw [htr, htr, ← hstOut_grps] at hs
    have hg_sum : (groupUserAllocReqs gOut).sum + oldReq = (groupUserAllocReqs g0).sum + newReq := by
      unfold groupUserAllocReqs; dsimp only [gOut, g0] at *; rw [h1, h0]
      simp only [List.sum_append, List.sum_cons]; omega
    dsimp only [g0] at hs hg_sum; unfold liveUserAllocByteSum; omega
  obtain ⟨paid, hp_len, hp_sum, hp_wt, hp_u⟩ := h.paid_witness
  exact {
    base_bounds := h.base_bounds, live_bounds := ⟨h.live_bounds.1, hlb'⟩
    state_inv := hinvOut, pool_inv := hpoolOut
    phys_conserved := by rw [hp_eq]; have := h.phys_conserved; dsimp only [paOut, peOut]; omega
    slots_conserved := by rw [hs_eq]; have := h.slots_conserved; dsimp only [saOut, seOut]; omega
    meta_areas_le := by simp [stOut, inPlaceResizeState, hgPos, h.meta_areas_le]
    root_valid := hrv_out, small_nested_valid := hsnc_out
    med_nested_le := fun c h9 h19 => by unfold nestedSlotsAtSc; rw [hsum_eq _ _ rfl rfl]; exact h.med_nested_le c h9 h19
    cold_root_le := fun c hc => by unfold coldRootSlotsAt; rw [hsum_eq _ _ rfl rfl]; exact h.cold_root_le c hc
    cold_small_le := fun c hc => by unfold coldSmallNestedSlotsAt; rw [hsum_eq _ _ rfl rfl]; exact h.cold_small_le c hc
    slotted_req_lt := fun g hg h48 r hr => by
      rw [hstOut_grps] at hg
      rcases List.mem_or_eq_of_mem_set hg with hm | rfl
      · exact h.slotted_req_lt g hm h48 r hr
      · unfold groupUserAllocReqs at hr; dsimp only [gOut] at hr; rw [h1, List.mem_append, List.mem_cons] at hr
        rcases hr with hp | (rfl | hpo)
        · exact h.slotted_req_lt g0 (List.getElem_mem hgPos) hsc48 r
            (by unfold groupUserAllocReqs; rw [h0]; exact List.mem_append_left _ hp)
        · exact hnew_lt
        · exact h.slotted_req_lt g0 (List.getElem_mem hgPos) hsc48 r
            (by unfold groupUserAllocReqs; rw [h0]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hpo))
    mmap63_req_ge := fun g hg h63 r hr => by
      have hm : g ∈ stOut.groups.filter (·.sc == MMAP_SC) := List.mem_filter.mpr ⟨hg, beq_iff_eq.mpr h63⟩
      rw [hm63_flt] at hm; exact h.mmap63_req_ge g (List.mem_filter.mp hm).1 h63 r hr
    total_count_le := by rw [hall_eq]; exact h.total_count_le
    byte_sum_le := by have := h.byte_sum_le; omega
    paid_witness := ⟨paid, hp_len, hp_sum, hp_wt,
      fun c hc => by unfold usageAtSc; rw [hsum_eq _ _ rfl rfl]; exact hp_u c hc⟩ }

/-- Pure `sc = 63` `mremap` growth for `LiveSlabPoolStateInv cfg`. -/
theorem LiveSlabPoolStateInv_realloc_mremap
    {cfg : SlabPoolBounds} {bb bk lb lk : Nat} {st : MallocngState} {newBase : BitVec 64}
    {gPos allocId oldReq newReq off newPages pa pe sa se : Nat}
    (h : LiveSlabPoolStateInv cfg bb bk lb lk st pa pe sa se)
    (hold_lb : oldReq ≤ lb) (hlb' : lb - oldReq + newReq ≤ 280000000)
    (hcap : 4096 * st.metaAreas.length + (st.groups.map GroupDesc.physBytes).sum + pa + pe ≤
      MAX_HEAP_PHYS_INIT)
    (hgPos : gPos < st.groups.length)
    (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length)
    (hsl0 : (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq off)
    (hsc63 : (st.groups[gPos]'hgPos).sc = MMAP_SC)
    (hmp_le : (st.groups[gPos]'hgPos).mapPages ≤ newPages)
    (hnp_eq : newPages * 4096 = mmapAllocPageBytes newReq (16 * off))
    (hthr : MMAP_THRESHOLD ≤ newReq)
    (hpa_ge : reallocPhysCost newReq ≤ pa)
    (hmin : PURE_MMAP_MIN_ADDR ≤ newBase.toNat)
    (hal : newBase.toNat % 4096 = 0)
    (hva : newBase.toNat + newPages * 4096 ≤ PURE_USER_VA_LIMIT) :
    let stOut := mremapResizeState st gPos newBase newPages allocId newReq off
    let paOut := pa - (newPages * 4096 - (st.groups[gPos]'hgPos).mapPages * 4096)
    LiveSlabPoolStateInv cfg bb bk (lb - oldReq + newReq) lk stOut paOut pe sa se := by
  intro stOut paOut
  let g0 := st.groups[gPos]'hgPos
  let gOut := mremapResizeGroup g0 newBase newPages allocId newReq off
  have hstOut_grps : stOut.groups = st.groups.set gPos gOut := by
    simp [stOut, mremapResizeState, hgPos, g0, gOut]
  have hgw0 := inv_group_wf h.state_inv g0 (List.getElem_mem hgPos)
  have hsf := reallocSlotFacts_of_userAlloc hgw0 hidx0 hsl0
  have hlast0 : g0.lastIdx = 0 := (hgw0.2.2.2.2.2.2.2.2.2.1 hsc63).1
  have hmp0_pos : 0 < g0.mapPages := (hgw0.2.2.2.2.2.2.2.2.2.1 hsc63).2.1
  have hlen1 : g0.slots.length = 1 := by rw [hsf.slots_len, hlast0]
  have hnp_pos : 0 < newPages := Nat.lt_of_lt_of_le hmp0_pos hmp_le
  have hnp_le_pa : newPages * 4096 ≤ pa := by
    rw [hnp_eq]
    exact Nat.le_trans (mmapAllocPageBytes_le_reallocPhysCost hthr hsf.off_le255) hpa_ge
  have hcap_new : 4096 * st.metaAreas.length +
      ((st.groups.map GroupDesc.physBytes).sum + newPages * 4096 -
        (st.groups[gPos]'hgPos).mapPages * 4096) ≤ MAX_HEAP_PHYS_INIT := by
    have := Nat.mul_le_mul_right 4096 hmp_le; omega
  have hinvOut : MallocngStateInv stOut :=
    (mremapResize_inv h.state_inv hgPos hidx0 hsl0 hsc63 hnp_eq hmin hal hva hcap_new).1
  have hpoolOut : PoolStructInv stOut :=
    (PoolStructInv_mremapResize h.state_inv h.pool_inv hgPos hsc63 hidx0 hsl0 hnp_pos).1
  obtain ⟨hall_eq, _⟩ := mremapResize_ids_eq hgPos hlen1 hidx0 hsl0
    (newReq := newReq) (newGroupAddr := newBase) (newPages := newPages)
  obtain ⟨hp_delta, hs_eq⟩ := heapUsed_mremapResize newBase hgPos hmp0_pos hnp_pos
    (allocId := allocId) (newReq := newReq) (off := off)
  have hg0_slots : g0.slots = [.userAlloc allocId oldReq off] := by
    cases hs : g0.slots with
    | nil => rw [hs] at hlen1; nomatch hlen1
    | cons s0 tl =>
      have htl : tl = [] := by rw [hs] at hlen1; simpa using hlen1
      subst htl; have hs0 : s0 = .userAlloc allocId oldReq off := by have h0 := hsl0; dsimp only [g0] at hs; simpa [hs] using h0
      subst hs0; rfl
  have hg0_reqs : groupUserAllocReqs g0 = [oldReq] := by unfold groupUserAllocReqs; rw [hg0_slots]; rfl
  have hgOut_reqs : groupUserAllocReqs gOut = [newReq] := rfl
  have hsum48_eq : ∀ (p : GroupDesc → Bool) (f : GroupDesc → Nat),
      (∀ x, p x = true → x.sc < 48) →
      ((stOut.groups.filter p).map f).sum = ((st.groups.filter p).map f).sum := by
    intro p f hp48; rw [hstOut_grps]
    have hp0 : p g0 = false := Bool.eq_false_iff.mpr fun ht => by
      have := hp48 g0 ht; dsimp only [g0] at this; rw [hsc63] at this; unfold MMAP_SC at this; omega
    have hp' : p gOut = false := Bool.eq_false_iff.mpr fun ht => by
      have := hp48 gOut ht; dsimp only [gOut, mremapResizeGroup, g0] at this; rw [hsc63] at this; unfold MMAP_SC at this; omega
    rw [filter_set_false p st.groups hgPos gOut hp0 hp']
  obtain ⟨hrv_out, hsnc_out⟩ := root_and_small_nested_of_sub h.root_valid h.small_nested_valid
    fun gx hgx => by
      rw [hstOut_grps] at hgx
      rcases List.mem_or_eq_of_mem_set hgx with hm | rfl
      · exact ⟨gx, hm, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
      · refine ⟨g0, List.getElem_mem hgPos, rfl, rfl, fun hbad => ?_⟩
        dsimp only [gOut, mremapResizeGroup, g0] at hbad; rw [hsc63] at hbad; unfold MMAP_SC at hbad; omega
  have hbyte_rel : liveUserAllocByteSum stOut + oldReq = liveUserAllocByteSum st + newReq := by
    have htr : ∀ xs : List GroupDesc, xs.filter (fun _ => true) = xs := fun xs => by
      induction xs with | nil => rfl | cons _ _ ih => simp [ih]
    have hs := filter_set_true_sum (fun _ => true) (fun g => (groupUserAllocReqs g).sum)
      st.groups hgPos gOut rfl rfl
    rw [htr, htr, ← hstOut_grps] at hs
    dsimp only [g0] at hg0_reqs hs
    rw [hg0_reqs, hgOut_reqs] at hs
    simp only [List.sum_cons, List.sum_nil] at hs
    unfold liveUserAllocByteSum; omega
  obtain ⟨paid, hp_len, hp_sum, hp_wt, hp_u⟩ := h.paid_witness
  exact {
    base_bounds := h.base_bounds, live_bounds := ⟨h.live_bounds.1, hlb'⟩
    state_inv := hinvOut, pool_inv := hpoolOut
    phys_conserved := by
      have := h.phys_conserved; have := hnp_le_pa; have := Nat.mul_le_mul_right 4096 hmp_le
      dsimp only [stOut, paOut, g0] at hp_delta ⊢; omega
    slots_conserved := by rw [hs_eq]; exact h.slots_conserved
    meta_areas_le := by simp [stOut, mremapResizeState, hgPos, h.meta_areas_le]
    root_valid := hrv_out, small_nested_valid := hsnc_out
    med_nested_le := fun c h9 h19 => by
      unfold nestedSlotsAtSc; rw [hsum48_eq _ _ fun _ hx => by have := eq_of_beq ((Bool.and_eq_true _ _).mp hx).1; omega]
      exact h.med_nested_le c h9 h19
    cold_root_le := fun c hc => by
      unfold coldRootSlotsAt; rw [hsum48_eq _ _ fun _ hx => by have := eq_of_beq ((Bool.and_eq_true _ _).mp hx).1; omega]
      exact h.cold_root_le c hc
    cold_small_le := fun c hc => by
      unfold coldSmallNestedSlotsAt; rw [hsum48_eq _ _ fun _ hx => by have := eq_of_beq ((Bool.and_eq_true _ _).mp hx).1; omega]
      exact h.cold_small_le c hc
    slotted_req_lt := fun g hg h48 r hr => by
      rw [hstOut_grps] at hg
      rcases List.mem_or_eq_of_mem_set hg with hm | rfl
      · exact h.slotted_req_lt g hm h48 r hr
      · dsimp only [gOut, mremapResizeGroup, g0] at h48; rw [hsc63] at h48; unfold MMAP_SC at h48; omega
    mmap63_req_ge := fun g hg h63 r hr => by
      rw [hstOut_grps] at hg
      rcases List.mem_or_eq_of_mem_set hg with hm | rfl
      · exact h.mmap63_req_ge g hm h63 r hr
      · rw [hgOut_reqs] at hr; simp at hr; omega
    total_count_le := by rw [hall_eq]; exact h.total_count_le
    byte_sum_le := by have := h.byte_sum_le; omega
    paid_witness := ⟨paid, hp_len, hp_sum, hp_wt,
      fun c hc => by
        unfold usageAtSc; rw [hsum48_eq _ _ fun _ hx => by have := eq_of_beq hx; omega]; exact hp_u c hc⟩ }

end VerifiedLibraries.Mallocng.Pure

end
