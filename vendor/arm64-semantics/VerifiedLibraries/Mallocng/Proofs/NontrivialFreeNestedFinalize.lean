/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeNestedUnlinkBase

/-! # Post-Unlink State Finalization & Nested Collapse Context (`NontrivialFreeNestedFinalize`) -/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-- Packaged pure & geometric context handed from `nontrivialFree_allfree_68` to `+0x304` when `g.mapPages = 0`. -/
structure NestedCollapseCtx (st0 stMid : Pure.MallocngState) (g : Pure.GroupDesc) where
  pPosMid : Nat
  pidx : Nat
  poff : Nat
  hpMid : pPosMid < stMid.groups.length
  hmap0 : g.mapPages = 0
  hsc48 : g.sc < 48
  hg_al16 : g.groupAddr.toNat % 16 = 0
  hg_lim : g.groupAddr.toNat + g.nestedBytes < USER_VA_LIMIT
  hnb_fit : 12 + (g.lastIdx + 1) * g.stride ≤ g.nestedBytes
  hg_s4 : 4 ≤ g.stride
  hg_s_len : g.slots.length = g.lastIdx + 1
  hg_free : ∀ (j : Nat) (hj : j < g.slots.length), ∃ h3, g.slots[j]'hj = .free h3
  hm_ne : g.metaAddr ≠ 0#64
  hma_g : ∃ ma ∈ st0.metaAreas, ∃ k < ma.carvedSlots, g.metaAddr = ma.base + BitVec.ofNat 64 (24 + 40 * k)
  hpidx : pidx < (stMid.groups[pPosMid]'hpMid).slots.length
  hpg_slot : (stMid.groups[pPosMid]'hpMid).slots[pidx]'hpidx = .nestedGroup g.groupId g.nestedBytes poff
  hpoff255 : poff ≤ 255
  hpfit : 16 * poff + g.nestedBytes + 4 ≤ (stMid.groups[pPosMid]'hpMid).stride
  hsc_lt_pg : g.sc < (stMid.groups[pPosMid]'hpMid).sc
  hpg_sc48 : (stMid.groups[pPosMid]'hpMid).sc < 48
  hpidx_le_act : pidx ≤ (stMid.groups[pPosMid]'hpMid).activeIdx
  hpg_act_le : (stMid.groups[pPosMid]'hpMid).activeIdx ≤ (stMid.groups[pPosMid]'hpMid).lastIdx
  hpg_last32 : (stMid.groups[pPosMid]'hpMid).lastIdx < 32
  hpg_mask_false : ((stMid.groups[pPosMid]'hpMid).availMask ||| (stMid.groups[pPosMid]'hpMid).freedMask).getLsbD pidx = false
  hcaddr : g.groupAddr = (stMid.groups[pPosMid]'hpMid).slotAddr pidx + BitVec.ofNat 64 (16 * poff)
  hpg_m_ne : (stMid.groups[pPosMid]'hpMid).metaAddr ≠ 0#64
  hma_pg : ∃ ma ∈ stMid.metaAreas, ∃ k < ma.carvedSlots,
    (stMid.groups[pPosMid]'hpMid).metaAddr = ma.base + BitVec.ofNat 64 (24 + 40 * k) ∧
    ma.base ≠ 0#64 ∧ ma.base.toNat % 4096 = 0 ∧ ma.base.toNat + 4096 ≤ USER_VA_LIMIT ∧ ma.carvedSlots ≤ Pure.META_AREA_NSLOTS
  hpg_g_ne : (stMid.groups[pPosMid]'hpMid).groupAddr ≠ 0#64
  hpg_g_al16 : (stMid.groups[pPosMid]'hpMid).groupAddr.toNat % 16 = 0
  hpg_g_lim : (stMid.groups[pPosMid]'hpMid).groupAddr.toNat + 12 +
    ((stMid.groups[pPosMid]'hpMid).lastIdx + 1) * (stMid.groups[pPosMid]'hpMid).stride ≤ USER_VA_LIMIT
  hpg_mp_fit : 0 < (stMid.groups[pPosMid]'hpMid).mapPages →
    16 + ((stMid.groups[pPosMid]'hpMid).lastIdx + 1) * (stMid.groups[pPosMid]'hpMid).stride ≤
      (stMid.groups[pPosMid]'hpMid).mapPages * 4096 ∧
    (stMid.groups[pPosMid]'hpMid).mapPages * 4096 ≤ USER_VA_LIMIT
  hpg_cnt_bound : ((stMid.groups[pPosMid]'hpMid).lastIdx + 1) * (stMid.groups[pPosMid]'hpMid).stride ≤ 0xfffff ∨
    (stMid.groups[pPosMid]'hpMid).lastIdx = 0
  hpg_last0_sc : (stMid.groups[pPosMid]'hpMid).lastIdx = 0 → 0 < (stMid.groups[pPosMid]'hpMid).mapPages →
    (28 ≤ (stMid.groups[pPosMid]'hpMid).sc ∨
      ((stMid.groups[pPosMid]'hpMid).sc = 27 ∧ (stMid.groups[pPosMid]'hpMid).mapPages = 1))
  hcollapse : ∀ phdr3 : BitVec 8 × BitVec 16,
    let pg := stMid.groups[pPosMid]'hpMid
    let stNext : Pure.MallocngState := { stMid with groups := stMid.groups.set pPosMid { pg with slots := pg.slots.set pidx (.free (some phdr3)) } }
    Pure.VacatedSlotState stNext pPosMid pidx ∧
    (∃ hpNext : pPosMid < stNext.groups.length,
      (stNext.groups[pPosMid]'hpNext).metaAddr = pg.metaAddr ∧
      (stNext.groups[pPosMid]'hpNext).sc = pg.sc) ∧
    (∀ k, Pure.PoolStructInvWithInFlight st0 k → Pure.PoolStructInvWithInFlight stNext (k + 1)) ∧
    UserAllocCountsEq stNext st0 ∧
    stNext.nextGroupId = st0.nextGroupId ∧
    stNext.availMetaCount = st0.availMetaCount ∧
    stNext.groups.length + 1 = st0.groups.length ∧
    stNext.freeMetaRing = st0.freeMetaRing ∧
    GroupsSubPreserved stNext.groups st0.groups ∧
    stNext.allocTable = st0.allocTable ∧
    stNext.metaAreas = st0.metaAreas ∧
    (stNext.groups.map Pure.GroupDesc.physBytes).sum = (st0.groups.map Pure.GroupDesc.physBytes).sum ∧
    (∀ gx ∈ stNext.groups, gx.sc = 0 → gx.activeIdx = gx.lastIdx) ∧
    (∀ gx ∈ stNext.groups, gx.sc < 48 → gx.lastIdx = 0 → 0 < gx.mapPages → (28 ≤ gx.sc ∨ (gx.sc = 27 ∧ gx.mapPages = 1))) ∧
    (∀ gx ∈ stNext.groups, gx.sc < 48 → gx.stride < 2 ^ 31)

/-! ## Post-Unlink State Finalization (Mmap & Nested Commutation) -/

private theorem liftOpt {P Q : Prop} {R : Nat → Prop} :
    (o : Option Nat) → (match o with | none => Q | some r => R r) → (match o with | none => P ∨ Q | some r => R r)
  | none, h => Or.inr h
  | some _, h => h

private theorem set_comm_ne {α : Type} (xs : List α) (i j : Nat) (hne : i ≠ j) (a b : α) :
    (xs.set i a).set j b = (xs.set j b).set i a := by
  apply List.ext_getElem (by simp); intro m _ _
  by_cases hmi : m = i
  · subst hmi; rw [List.getElem_set_ne (Ne.symm hne), List.getElem_set_self, List.getElem_set_self]
  · by_cases hmj : m = j
    · subst hmj; rw [List.getElem_set_self, List.getElem_set_ne hne, List.getElem_set_self]
    · rw [List.getElem_set_ne (Ne.symm hmj), List.getElem_set_ne (Ne.symm hmi), List.getElem_set_ne (Ne.symm hmi), List.getElem_set_ne (Ne.symm hmj)]

private theorem unlink_nested_groups_comm (st : Pure.MallocngState) {gPos pPos pidx : Nat}
    (hgPos : gPos < st.groups.length) (hpPos : pPos < st.groups.length) (hp_ne_g : pPos ≠ gPos)
    (phdr3 : BitVec 8 × BitVec 16) (optRIdx : Option Nat) (uDec : List (BitVec 64))
    (hpg_ne_gid : (st.groups[pPos]'hpPos).groupId ≠ (st.groups[gPos]'hgPos).groupId)
    (hpg_not_in_ring : ∀ rIdx, (st.groups[pPos]'hpPos).groupId ∉ Pure.eraseAt (st.activeRings.getD (st.groups[gPos]'hgPos).sc []) rIdx) :
    let pg := st.groups[pPos]'hpPos
    let pgFree : Pure.GroupDesc := { pg with slots := pg.slots.set pidx (.free (some phdr3)) }
    let pPosMid := if pPos < gPos then pPos else pPos - 1
    let stUnl := Pure.unlinkAndEraseMmapGroupState st gPos optRIdx st.usageByClass
    let stNest := Pure.unlinkAndEraseNestedGroupState st gPos pPos pidx phdr3 optRIdx uDec
    stUnl.groups.set pPosMid pgFree = stNest.groups ∧
    ({ stUnl with usageByClass := uDec, groups := stUnl.groups.set pPosMid pgFree } : Pure.MallocngState) = stNest ∧
    stNest.activeRings = stUnl.activeRings := by
  dsimp only
  let pg := st.groups[pPos]'hpPos
  let pgFree : Pure.GroupDesc := { pg with slots := pg.slots.set pidx (.free (some phdr3)) }
  have her_comm := Pure.eraseAt_set_comm st.groups hpPos hgPos hp_ne_g pg pgFree
  rw [List.set_getElem_self] at her_comm
  have hgrp : (Pure.unlinkAndEraseMmapGroupState st gPos optRIdx st.usageByClass).groups.set
      (if pPos < gPos then pPos else pPos - 1) pgFree =
      (Pure.unlinkAndEraseNestedGroupState st gPos pPos pidx phdr3 optRIdx uDec).groups := by
    unfold Pure.unlinkAndEraseMmapGroupState Pure.unlinkAndEraseNestedGroupState
    rw [List.getElem?_eq_getElem hgPos, List.getElem?_eq_getElem hpPos]
    cases optRIdx with
    | none => dsimp only; exact her_comm
    | some rIdx =>
      dsimp only; rw [← her_comm, List.map_set]; congr 2
      dsimp only [pgFree, Pure.dequeueGroupMap]
      rw [beq_eq_false_iff_ne.mpr hpg_ne_gid]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [idxOf_eq_none_of_not_mem (hpg_not_in_ring rIdx)]
  refine ⟨hgrp, ?_, ?_⟩
  · unfold Pure.unlinkAndEraseMmapGroupState Pure.unlinkAndEraseNestedGroupState at hgrp ⊢
    rw [List.getElem?_eq_getElem hgPos, List.getElem?_eq_getElem hpPos] at hgrp ⊢
    cases optRIdx <;> (dsimp only at hgrp ⊢; rw [hgrp])
  · unfold Pure.unlinkAndEraseMmapGroupState Pure.unlinkAndEraseNestedGroupState
    rw [List.getElem?_eq_getElem hgPos, List.getElem?_eq_getElem hpPos]
    cases optRIdx <;> rfl

theorem unlink_finalize_post {st : Pure.MallocngState} {gPos idx : Nat}
    (hvac : Pure.VacatedSlotState st gPos idx)
    (hall : (1#32 <<< idx) + ((st.groups[gPos]'hvac.1).freedMask ||| (st.groups[gPos]'hvac.1).availMask) =
      Pure.fullSlotMask32 (st.groups[gPos]'hvac.1).lastIdx)
    (hsc48 : (st.groups[gPos]'hvac.1).sc < 48)
    (hsc0_st : ∀ gx ∈ st.groups, gx.sc = 0 → gx.activeIdx = gx.lastIdx)
    (hlast0_st : ∀ gx ∈ st.groups, gx.sc < 48 → gx.lastIdx = 0 → 0 < gx.mapPages → (28 ≤ gx.sc ∨ (gx.sc = 27 ∧ gx.mapPages = 1)))
    (hsc48_stride_st : ∀ gx ∈ st.groups, gx.sc < 48 → gx.stride < 2 ^ 31)
    {optRIdx : Option Nat}
    (hopt : match optRIdx with
      | none => ∀ (hsc : (st.groups[gPos]'hvac.1).sc < st.activeRings.length),
          (st.groups[gPos]'hvac.1).groupId ∉ st.activeRings[(st.groups[gPos]'hvac.1).sc]'hsc
      | some rIdx =>
          (st.groups[gPos]'hvac.1).sc < 48 ∧
          ∃ (hsc : (st.groups[gPos]'hvac.1).sc < st.activeRings.length)
            (hrIdx : rIdx < (st.activeRings[(st.groups[gPos]'hvac.1).sc]'hsc).length),
            (st.activeRings[(st.groups[gPos]'hvac.1).sc]'hsc)[rIdx]'hrIdx = (st.groups[gPos]'hvac.1).groupId)
    {stAct : Pure.MallocngState}
    (hact : stAct = Pure.unlinkAndEraseMmapGroupState st gPos optRIdx st.usageByClass ∨
      ∃ (hPos : Nat) (hhPos : hPos < (Pure.unlinkAndEraseMmapGroupState st gPos optRIdx st.usageByClass).groups.length)
        (gid_h : Nat) (rest_h : List Nat),
        let stUnl := Pure.unlinkAndEraseMmapGroupState st gPos optRIdx st.usageByClass
        let hg := stUnl.groups[hPos]'hhPos
        stUnl.activeRings[(st.groups[gPos]'hvac.1).sc]? = some (gid_h :: rest_h) ∧
        hg.groupId = gid_h ∧ hg.sc = (st.groups[gPos]'hvac.1).sc ∧ hg.availMask = 0#32 ∧ hg.activeIdx ≤ hg.lastIdx ∧
        stAct = Pure.activateHeadGroupState stUnl hPos hg.activeIdx) :
    let g := st.groups[gPos]'hvac.1
    let uDec := stAct.usageByClass.set g.sc (stAct.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1))
    let stMid : Pure.MallocngState := { stAct with usageByClass := uDec }
    stAct.usageByClass.length = 48 ∧
    (0 < g.mapPages →
      Pure.MallocngStateInv stMid ∧ stMid.initDone = 1 ∧
      (∀ k, Pure.PoolStructInvWithInFlight st k → Pure.PoolStructInvWithInFlight stMid (k + 1)) ∧
      UserAllocCountsEq stMid st ∧
      stMid.nextGroupId = st.nextGroupId ∧ stMid.availMetaCount = st.availMetaCount ∧
      stMid.groups.length + 1 = st.groups.length ∧ stMid.freeMetaRing = st.freeMetaRing ∧
      GroupsSubPreserved stMid.groups st.groups ∧
      (∀ g' ∈ stMid.groups, g'.groupId ≠ g.groupId) ∧
      g.metaAddr ≠ 0#64 ∧
      (∃ ma ∈ stMid.metaAreas, ∃ k < ma.carvedSlots, g.metaAddr = ma.base + BitVec.ofNat 64 (24 + 40 * k)) ∧
      g.metaAddr ∉ stMid.freeMetaRing ∧ g.metaAddr ∉ stMid.groups.map Pure.GroupDesc.metaAddr ∧
      16 + (g.lastIdx + 1) * g.stride ≤ g.mapPages * 4096 ∧ 4 ≤ g.stride ∧
      g.groupAddr ≠ 0#64 ∧ g.groupAddr.toNat % 4096 = 0 ∧ g.groupAddr.toNat + g.mapPages * 4096 ≤ USER_VA_LIMIT ∧
      g.slots.length = g.lastIdx + 1 ∧ (∀ (j : Nat) (hj : j < g.slots.length), ∃ h3, g.slots[j]'hj = .free h3) ∧
      stMid.allocTable = st.allocTable ∧ stMid.metaAreas = st.metaAreas ∧
      (∀ gx ∈ stMid.groups, gx.sc < 48 → gx.lastIdx = 0 → 0 < gx.mapPages → (28 ≤ gx.sc ∨ (gx.sc = 27 ∧ gx.mapPages = 1))) ∧
      (stMid.groups.map Pure.GroupDesc.physBytes).sum + g.mapPages * 4096 = (st.groups.map Pure.GroupDesc.physBytes).sum) ∧
    (g.mapPages = 0 → Nonempty (NestedCollapseCtx st stMid g)) := by
  have hva_eq : Pure.PURE_USER_VA_LIMIT = USER_VA_LIMIT := rfl
  obtain ⟨gw, hinv_stw, hgw_id, _, _, _, _, _, hnd_gid, _, _, hmem_w⟩ := vacated_stw_facts_pub hvac
  have ⟨hgPos, _, _, req_v, off_v, _, hinv_dw⟩ := hvac
  obtain ⟨_, _, _, _, _, _, _, _, hg_s_len, _, _, _⟩ := Pure.VacatedSlotState.groupWf_wit hvac
  obtain ⟨hslots_free, _, _, _⟩ := Pure.vacated_all_slots_free hvac hall
  have hua0_g : (st.groups[gPos]'hgPos).userAllocCount = 0 := userAllocCount_eq_zero_of_all_free hslots_free
  have hopt_pool : match optRIdx with
      | none => True
      | some rIdx =>
          let g := st.groups[gPos]'hgPos
          g.sc < st.activeRings.length ∧
          ∃ hrIdx : rIdx < (st.activeRings.getD g.sc []).length,
            (st.activeRings.getD g.sc [])[rIdx]'hrIdx = g.groupId :=
    match optRIdx, hopt with
    | none, _ => trivial
    | some rIdx, ⟨_, hsc_l, hrIdx, hget⟩ => by
      have hgd : st.activeRings.getD (st.groups[gPos]'hgPos).sc [] = st.activeRings[(st.groups[gPos]'hgPos).sc]'hsc_l := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsc_l]; rfl
      refine ⟨hsc_l, hgd ▸ hrIdx, ?_⟩
      simp only [hgd]; exact hget
  let g := st.groups[gPos]'hgPos
  let stw : Pure.MallocngState := { st with nextAllocId := st.nextAllocId + 1, groups := st.groups.set gPos gw }
  let gw0 : Pure.GroupDesc := { g with slots := g.slots.set idx (.userAlloc st.nextAllocId req_v off_v) }
  let stw0 : Pure.MallocngState := { st with nextAllocId := st.nextAllocId + 1, groups := st.groups.set gPos gw0 }
  have hinv_stw0 : Pure.MallocngStateInv stw0 := by
    unfold Pure.withDummyUserAlloc at hinv_dw; rwa [List.getElem?_eq_getElem hgPos] at hinv_dw
  have hgw0_mem : gw0 ∈ stw0.groups := List.mem_of_getElem
    (i := gPos) (h := by dsimp only [stw0]; rw [List.length_set]; exact hgPos) (by dsimp only [stw0]; exact List.getElem_set_self _)
  have hgw_wf := hinv_stw0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 gw0 hgw0_mem
  have hul_st : st.usageByClass.length = 48 := hinv_stw.2.2.2.2.1
  have hsc_u : (st.groups[gPos]'hgPos).sc < st.usageByClass.length := hul_st ▸ hsc48
  let stUnl := Pure.unlinkAndEraseMmapGroupState st gPos optRIdx st.usageByClass
  have hunl_cnt : stUnl.nextGroupId = st.nextGroupId ∧ stUnl.availMetaCount = st.availMetaCount ∧
      stUnl.groups.length + 1 = st.groups.length ∧ stUnl.freeMetaRing = st.freeMetaRing := by
    unfold stUnl Pure.unlinkAndEraseMmapGroupState; rw [List.getElem?_eq_getElem hgPos]
    have her_len : (Pure.eraseAt st.groups gPos).length + 1 = st.groups.length := by
      simp only [Pure.eraseAt, List.length_append, List.length_take, List.length_drop]; omega
    cases optRIdx with
    | none => exact ⟨rfl, rfl, her_len, rfl⟩
    | some _ => dsimp only; exact ⟨rfl, rfl, by rwa [List.length_map], rfl⟩
  have hul_unl : stUnl.usageByClass = st.usageByClass := by
    unfold stUnl Pure.unlinkAndEraseMmapGroupState; rw [List.getElem?_eq_getElem hgPos]; cases optRIdx <;> rfl
  have hul_act_eq : stAct.usageByClass = st.usageByClass := by
    rcases hact with hact_eq | ⟨hPos, _, _, _, _, _, _, _, _, hact_eq⟩
    · rw [hact_eq]; exact hul_unl
    · rw [hact_eq]; unfold Pure.activateHeadGroupState; cases stUnl.groups[hPos]? <;> exact hul_unl
  have hul_act : stAct.usageByClass.length = 48 := hul_act_eq ▸ hul_st
  have hact_cnt : stAct.nextGroupId = st.nextGroupId ∧ stAct.availMetaCount = st.availMetaCount ∧
      stAct.groups.length + 1 = st.groups.length ∧ stAct.freeMetaRing = st.freeMetaRing := by
    rcases hact with hact_eq | ⟨hPos, hhPos, _, _, _, _, _, _, _, hact_eq⟩
    · rw [hact_eq]; exact hunl_cnt
    · rw [hact_eq]; unfold Pure.activateHeadGroupState; rw [List.getElem?_eq_getElem hhPos]; dsimp only
      exact ⟨hunl_cnt.1, hunl_cnt.2.1, by rw [List.length_set]; exact hunl_cnt.2.2.1, hunl_cnt.2.2.2⟩
  let uDec := st.usageByClass.set g.sc (st.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1))
  have huDec_len : uDec.length = 48 := by dsimp only [uDec]; rw [List.length_set]; exact hul_st
  have hg_s4 : 4 ≤ g.stride := by
    dsimp only [g, Pure.GroupDesc.stride, Pure.groupStride]
    simp only [hsc48, ↓reduceIte]
    split
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc; omega
    · have hb := (Pure.sizeClassStride_bounds hsc48).1; omega
  refine ⟨hul_act, fun hmap_pos => ?_, fun hmap0 => ?_⟩
  · -- Branch 1: `0 < g.mapPages` (`mmap` group)
    have hopt_m := liftOpt (P := (st.groups[gPos]'hvac.1).sc = Pure.MMAP_SC) optRIdx hopt
    obtain ⟨hinv_u, htbl_u, hma_u, hfmr_u, hnot_fmr_u, hnot_grp_u, hma_wit_u, hm_ne_u, hphys_u⟩ :=
      Pure.unlinkAndEraseMmapGroup_inv (optRIdx := optRIdx) hvac hall hmap_pos hopt_m hul_st
    have hlast0_u := unlinkAndEraseMmapGroupState_last0_sc (gPos := gPos) (optRIdx := optRIdx) (usage' := st.usageByClass) hlast0_st
    have hmp_props := hgw_wf.2.2.2.2.2.2.2.2.2.2.2.1 hmap_pos
    let stUnlDec := Pure.unlinkAndEraseMmapGroupState st gPos optRIdx uDec
    have hstUnlDec_eq : ({ stUnl with usageByClass := uDec } : Pure.MallocngState) = stUnlDec := by
      unfold stUnl stUnlDec Pure.unlinkAndEraseMmapGroupState; rw [List.getElem?_eq_getElem hgPos]; cases optRIdx <;> rfl
    have hpool_ud : ∀ k, Pure.PoolStructInvWithInFlight st k → Pure.PoolStructInvWithInFlight stUnlDec (k + 1) := fun k hpk =>
      (Pure.PoolStructInvWithInFlight_eraseMmapGroup hpk hnd_gid hgPos hua0_g (by cases optRIdx <;> exact hopt_pool) (Or.inl ⟨hsc48, hsc_u, rfl⟩)).1
    have huac_u : UserAllocCountsEq stUnl st :=
      UserAllocCountsEq_unlinkAndEraseMmapGroup optRIdx st.usageByClass hgPos hua0_g
    have hsub_u : GroupsSubPreserved stUnl.groups st.groups :=
      GroupsSubPreserved_unlinkAndEraseMmapGroup st gPos optRIdx st.usageByClass
    have hnot_gid_u : ∀ g' ∈ stUnl.groups, g'.groupId ≠ g.groupId :=
      unlinkAndEraseMmapGroup_not_mem_groupId hnd_gid hgPos optRIdx st.usageByClass
    obtain ⟨hinv_ud0, htbl_ud0, hphys_ud0⟩ := Pure.updateFreeCounters_inv hinv_u huDec_len hinv_u.2.2.2.2.2.1 (seq' := stUnl.seq)
    rcases hact with hact_eq | ⟨hPos, hhPos, gid_h, rest_h, hring_h, hgid_h, _, hav0_h, _, hact_eq⟩
    · dsimp only; rw [hul_act_eq, hact_eq]
      have ⟨ma0, hma0_m, _⟩ := hma_wit_u
      exact ⟨hinv_ud0, initDone_eq_one_of_metaArea hinv_u hma0_m,
        fun k hpk => hstUnlDec_eq.symm ▸ hpool_ud k hpk,
        huac_u, hunl_cnt.1, hunl_cnt.2.1, hunl_cnt.2.2.1, hunl_cnt.2.2.2,
        hsub_u, hnot_gid_u,
        hm_ne_u, hma_wit_u, hnot_fmr_u, hnot_grp_u,
        hmp_props.2.2.2.1, hg_s4, hgw_wf.2.2.2.1, hmp_props.2.2.1, hva_eq ▸ hmp_props.2.2.2.2, hg_s_len, hslots_free,
        htbl_ud0.trans htbl_u, hma_u, hlast0_u, by rw [hphys_ud0]; exact hphys_u⟩
    · dsimp only; rw [hul_act_eq, hact_eq]
      obtain ⟨hinv_a, htbl_a, hma_a, hfmr_a, hmap_ma_a, hphys_a⟩ :=
        Pure.activateNewHead_inv hinv_u hsc48 hhPos hring_h hgid_h hav0_h
      let stA := Pure.activateHeadGroupState stUnl hPos (stUnl.groups[hPos]'hhPos).activeIdx
      have hlast0_a := activateNewHeadState_last0_sc hhPos hlast0_u
      obtain ⟨hinv_m, htbl_m, hphys_m⟩ := Pure.updateFreeCounters_inv hinv_a huDec_len hinv_a.2.2.2.2.2.1 (seq' := stA.seq)
      have hhPosDec : hPos < stUnlDec.groups.length := by rw [← hstUnlDec_eq]; exact hhPos
      have hact_comm : ∀ (s1 s2 : Pure.MallocngState) (u : List (BitVec 64))
          (h1 : hPos < s1.groups.length) (h2 : hPos < s2.groups.length),
          { s1 with usageByClass := u } = s2 →
          ({ Pure.activateHeadGroupState s1 hPos (s1.groups[hPos]'h1).activeIdx with usageByClass := u } : Pure.MallocngState) =
            Pure.activateHeadGroupState s2 hPos (s2.groups[hPos]'h2).activeIdx := by
        intro s1 s2 u h1 _ hs; subst hs
        unfold Pure.activateHeadGroupState; rw [List.getElem?_eq_getElem h1]
      have hstADec_eq := hact_comm stUnl stUnlDec uDec hhPos hhPosDec hstUnlDec_eq
      have hsub_ah := GroupsSubPreserved_activateHeadGroup stUnl hPos (stUnl.groups[hPos]'hhPos).activeIdx
      obtain ⟨ma0, hma0_u, hk0, hk0_lt, hma0_eq⟩ := hma_wit_u
      have hma0_a : ma0 ∈ stA.metaAreas := hma_a.symm ▸ hma0_u
      have hcnt_a : stA.nextGroupId = st.nextGroupId ∧ stA.availMetaCount = st.availMetaCount ∧
          stA.groups.length + 1 = st.groups.length ∧ stA.freeMetaRing = st.freeMetaRing := by
        unfold stA; dsimp only [stUnl] at hact_eq ⊢; rw [← hact_eq]; exact hact_cnt
      exact ⟨hinv_m, initDone_eq_one_of_metaArea hinv_a hma0_a,
        fun k hpk => hstADec_eq.symm ▸ (PoolStructInvWithInFlight_activateNewHead_inv
          (hstUnlDec_eq ▸ hinv_ud0) (hpool_ud k hpk) hhPosDec (by simpa [← hstUnlDec_eq] using hav0_h)).1,
        UserAllocCountsEq.trans (UserAllocCountsEq_activateHeadGroup stUnl hPos _) huac_u,
        hcnt_a.1, hcnt_a.2.1, hcnt_a.2.2.1, hcnt_a.2.2.2,
        GroupsSubPreserved.trans hsub_ah hsub_u,
        fun g' hg' => let ⟨gu, hgu, hp⟩ := hsub_ah g' hg'; hp.1 ▸ hnot_gid_u gu hgu,
        hm_ne_u, ⟨ma0, hma0_a, hk0, hk0_lt, hma0_eq⟩,
        hfmr_a ▸ hnot_fmr_u, hmap_ma_a ▸ hnot_grp_u,
        hmp_props.2.2.2.1, hg_s4, hgw_wf.2.2.2.1, hmp_props.2.2.1, hva_eq ▸ hmp_props.2.2.2.2, hg_s_len, hslots_free,
        (htbl_m.trans htbl_a).trans htbl_u, hma_a.trans hma_u, hlast0_a,
        by rw [hphys_m, hphys_a]; exact hphys_u⟩
  · -- Branch 2: `g.mapPages = 0` (`nested` group)
    obtain ⟨pPos, pidx, hpPos, hpidx, hp_ne_g, hps, poff, hpg_slot, hpoff255, hpfit, hsc_lt_pg, hpg_sc48,
      hpidx_le_act, hpg_mask_false, hcaddr, _⟩ := Pure.vacated_nested_parent_wit hvac hall hmap0
    let pg := st.groups[pPos]'hpPos
    have hpg_ne_gid : pg.groupId ≠ g.groupId := fun heq => hp_ne_g (Pure.nodup_map_getElem_eq hnd_gid hpPos hgPos heq)
    have hpg_w_mem : pg ∈ stw.groups := (hmem_w pg hpg_ne_gid).mpr (List.getElem_mem hpPos)
    have hpg_wf := hinv_stw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pg hpg_w_mem
    let pPosMid := if pPos < gPos then pPos else pPos - 1
    have hsc_len : g.sc < st.activeRings.length := by
      have h48 : st.activeRings.length = 48 := (inv_activeRings_wf hinv_stw).1
      dsimp only [g]; omega
    have hpg_not_in_ring : ∀ (rIdx : Nat), pg.groupId ∉ Pure.eraseAt (st.activeRings.getD g.sc []) rIdx := by
      intro rIdx hin
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsc_len] at hin
      have hin_orig := (Pure.eraseAt_sublist _ rIdx).subset hin
      obtain ⟨gy, hgy_w, hgy_id, hgy_sc⟩ := ((inv_activeRings_wf hinv_stw).2 g.sc hsc_len).2.1 pg.groupId hin_orig
      obtain ⟨k, hk_w, rfl⟩ := List.mem_iff_getElem.mp hgy_w
      have hk : k < st.groups.length := by dsimp only [stw] at hk_w; rwa [List.length_set] at hk_w
      have hkg : k ≠ gPos := by
        intro h; subst k
        have hid_gw : (st.groups.set gPos gw)[gPos].groupId = g.groupId := by rw [List.getElem_set_self]; exact hgw_id
        exact hpg_ne_gid (hgy_id.symm.trans hid_gw)
      dsimp only [stw] at hgy_id hgy_sc
      simp only [List.getElem_set_ne (Ne.symm hkg)] at hgy_id hgy_sc
      have hkeq := Pure.nodup_map_getElem_eq hnd_gid hk hpPos hgy_id
      subst hkeq; dsimp only [g] at hgy_sc; omega
    obtain ⟨hpEr_lt, hpg_er_eq⟩ := getElem_eraseAt_idx st.groups hpPos hgPos hp_ne_g
    have hpUnl_lt : pPosMid < stUnl.groups.length := by
      unfold stUnl Pure.unlinkAndEraseMmapGroupState; rw [List.getElem?_eq_getElem hgPos]
      cases optRIdx
      · exact hpEr_lt
      · dsimp only; rw [List.length_map]; exact hpEr_lt
    have hpg_unl_eq : stUnl.groups[pPosMid]'hpUnl_lt = pg := by
      unfold stUnl Pure.unlinkAndEraseMmapGroupState
      cases optRIdx with
      | none =>
        simp only [List.getElem?_eq_getElem hgPos]
        exact hpg_er_eq
      | some rIdx =>
        simp only [List.getElem?_eq_getElem hgPos, List.getElem_map]
        rw [hpg_er_eq]; unfold Pure.dequeueGroupMap
        rw [beq_eq_false_iff_ne.mpr hpg_ne_gid]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [idxOf_eq_none_of_not_mem (hpg_not_in_ring rIdx)]
    have hpAct_lt : pPosMid < stAct.groups.length := by
      rcases hact with hact_eq | ⟨hPos, hhPos, _, _, _, _, _, _, _, hact_eq⟩
      · rw [hact_eq]; exact hpUnl_lt
      · rw [hact_eq]; unfold Pure.activateHeadGroupState; rw [List.getElem?_eq_getElem hhPos]
        dsimp only; rw [List.length_set]; exact hpUnl_lt
    have hpg_act_opt : stAct.groups[pPosMid]? = some pg := by
      rcases hact with hact_eq | ⟨hPos, hhPos, _, _, _, _, hhg_sc, _, _, hact_eq⟩
      · rw [hact_eq, List.getElem?_eq_getElem hpUnl_lt]; exact congrArg some hpg_unl_eq
      · have hne_hp : pPosMid ≠ hPos := fun heq => by
          subst heq; change (stUnl.groups[pPosMid]'hhPos).sc = g.sc at hhg_sc
          rw [hpg_unl_eq] at hhg_sc; dsimp only [pg, g] at hhg_sc; omega
        rw [hact_eq]; unfold Pure.activateHeadGroupState; rw [List.getElem?_eq_getElem hhPos]; dsimp only
        rw [List.getElem?_set_ne (Ne.symm hne_hp), List.getElem?_eq_getElem hpUnl_lt]; exact congrArg some hpg_unl_eq
    have hpg_act_eq : stAct.groups[pPosMid]'hpAct_lt = pg :=
      Option.some.inj ((List.getElem?_eq_getElem hpAct_lt).symm.trans hpg_act_opt)
    have hma_mid_eq : stAct.metaAreas = st.metaAreas := by
      rcases hact with hact_eq | ⟨hPos, hhPos, _, _, _, _, _, _, _, hact_eq⟩
      · rw [hact_eq]; unfold Pure.unlinkAndEraseMmapGroupState; rw [List.getElem?_eq_getElem hgPos]; cases optRIdx <;> rfl
      · rw [hact_eq]; unfold Pure.activateHeadGroupState; rw [List.getElem?_eq_getElem hhPos]; dsimp only
        unfold Pure.unlinkAndEraseMmapGroupState; rw [List.getElem?_eq_getElem hgPos]; cases optRIdx <;> rfl
    obtain ⟨ma_g, hmag_m, kg, hkg_lt, hmag_eq⟩ := hgw_wf.2.2.1
    obtain ⟨ma_pg, hmapg_m, kp, hkp_lt, hmapg_eq⟩ := hpg_wf.2.2.1
    have hmapg_wf := inv_metaAreas_wf hinv_stw ma_pg hmapg_m
    have hg_mp0 := hgw_wf.2.2.2.2.2.2.2.2.2.2.2.2.1 hmap0
    have hpg_g_lim : pg.groupAddr.toNat + 12 + (pg.lastIdx + 1) * pg.stride ≤ USER_VA_LIMIT := by
      by_cases hmp_p : 0 < pg.mapPages
      · have hm := hpg_wf.2.2.2.2.2.2.2.2.2.2.2.1 hmp_p; rw [hva_eq] at hm; omega
      · have hm := hpg_wf.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega); rw [hva_eq] at hm; omega
    refine ⟨{
      pPosMid := pPosMid, pidx := pidx, poff := poff, hpMid := hpAct_lt,
      hmap0 := hmap0, hsc48 := hsc48, hg_al16 := hgw_wf.2.2.2.2.1,
      hg_lim := hva_eq ▸ hg_mp0.2.2, hnb_fit := hg_mp0.2.1, hg_s4 := hg_s4,
      hg_s_len := hg_s_len, hg_free := hslots_free, hm_ne := hgw_wf.2.1,
      hma_g := ⟨ma_g, hmag_m, kg, hkg_lt, hmag_eq⟩,
      hpidx := by rw [hpg_act_eq]; exact hpidx,
      hpg_slot := by dsimp only; simp only [hpg_act_eq]; exact hpg_slot,
      hpoff255 := hpoff255,
      hpfit := by rw [hpg_act_eq]; exact hpfit,
      hsc_lt_pg := by rw [hpg_act_eq]; exact hsc_lt_pg,
      hpg_sc48 := by rw [hpg_act_eq]; exact hpg_sc48,
      hpidx_le_act := by rw [hpg_act_eq]; exact hpidx_le_act,
      hpg_act_le := by rw [hpg_act_eq]; exact hpg_wf.2.2.2.2.2.2.1,
      hpg_last32 := by rw [hpg_act_eq]; exact hpg_wf.2.2.2.2.2.1,
      hpg_mask_false := by rw [hpg_act_eq]; exact hpg_mask_false,
      hcaddr := by rw [hpg_act_eq]; exact hcaddr,
      hpg_m_ne := by rw [hpg_act_eq]; exact hpg_wf.2.1,
      hma_pg := ⟨ma_pg, hma_mid_eq ▸ hmapg_m, kp, hkp_lt, by rw [hpg_act_eq]; exact hmapg_eq,
        hmapg_wf.1, hmapg_wf.2.1, hva_eq ▸ hmapg_wf.2.2.2.1, hmapg_wf.2.2.2.2⟩,
      hpg_g_ne := by rw [hpg_act_eq]; exact hpg_wf.2.2.2.1,
      hpg_g_al16 := by rw [hpg_act_eq]; exact hpg_wf.2.2.2.2.1,
      hpg_g_lim := by rw [hpg_act_eq]; exact hpg_g_lim,
      hpg_mp_fit := fun hmp_p => by
        rw [hpg_act_eq] at hmp_p ⊢
        have hm := hpg_wf.2.2.2.2.2.2.2.2.2.2.2.1 hmp_p
        exact ⟨hm.2.2.2.1, by have hlim := hm.2.2.2.2; rw [hva_eq] at hlim; omega⟩,
      hpg_cnt_bound := by rw [hpg_act_eq]; exact hpg_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hpg_last0_sc := fun hl0 hmp_p => by
        rw [hpg_act_eq] at hl0 hmp_p ⊢
        exact hlast0_st pg (List.getElem_mem hpPos) hpg_sc48 hl0 hmp_p,
      hcollapse := fun phdr3 => ?_
    }⟩
    let pgFree : Pure.GroupDesc := { pg with slots := pg.slots.set pidx (.free (some phdr3)) }
    let stNest := Pure.unlinkAndEraseNestedGroupState st gPos pPos pidx phdr3 optRIdx uDec
    have huDec_eq : stAct.usageByClass.set g.sc (stAct.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1)) = uDec := by
      rw [hul_act_eq]
    let stMid0 : Pure.MallocngState := { stAct with usageByClass := stAct.usageByClass.set g.sc (stAct.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1)) }
    let pg0 : Pure.GroupDesc := stMid0.groups[pPosMid]'hpAct_lt
    have hpg_mid_eq : pg0 = pg := hpg_act_eq
    have hstNext_simp : ({ stMid0 with groups := stMid0.groups.set pPosMid { pg0 with slots := pg0.slots.set pidx (.free (some phdr3)) } } : Pure.MallocngState) =
        { stAct with usageByClass := uDec, groups := stAct.groups.set pPosMid pgFree } := by
      dsimp only [stMid0]; rw [hpg_mid_eq, huDec_eq]
    obtain ⟨hgroups_comm, hstNext_unl, har_eq⟩ := unlink_nested_groups_comm (pidx := pidx) st hgPos hpPos hp_ne_g phdr3 optRIdx uDec hpg_ne_gid hpg_not_in_ring
    obtain ⟨hvac_n, _, htbl_n, _, _, _, _, _, _, hphys_n⟩ :=
      Pure.unlinkAndEraseNestedGroup_inv (optRIdx := optRIdx) hvac hall hmap0 hp_ne_g hps phdr3 hopt huDec_len
    have hpool_n : ∀ k, Pure.PoolStructInvWithInFlight st k → Pure.PoolStructInvWithInFlight stNest (k + 1) := fun k hpk =>
      (Pure.PoolStructInvWithInFlight_eraseNestedGroup phdr3 hpk hnd_gid hgPos hpPos hp_ne_g hpidx hpg_slot hmap0 hua0_g (by cases optRIdx <;> exact hopt_pool) ⟨hsc48, hsc_u, rfl⟩).1
    have huac_n : UserAllocCountsEq stNest st :=
      UserAllocCountsEq_eraseNestedGroup phdr3 optRIdx uDec hgPos hpPos hp_ne_g hpidx hpg_slot hua0_g
    have hsub_n : GroupsSubPreserved stNest.groups st.groups :=
      GroupsSubPreserved_eraseNestedGroup phdr3 optRIdx uDec hpPos hpidx hpg_slot
    have hsc0_n := unlinkAndEraseNestedGroupState_sc0_act (gPos := gPos) (pPos := pPos) (pidx := pidx) (phdr3 := phdr3) (optRIdx := optRIdx) (usage' := uDec) hsc0_st
    have hlast0_n := unlinkAndEraseNestedGroupState_last0_sc (gPos := gPos) (pPos := pPos) (pidx := pidx) (phdr3 := phdr3) (optRIdx := optRIdx) (usage' := uDec) hlast0_st
    have hstride_n := unlinkAndEraseNestedGroupState_sc48_stride (gPos := gPos) (pPos := pPos) (pidx := pidx) (phdr3 := phdr3) (optRIdx := optRIdx) (usage' := uDec) hsc48_stride_st
    rcases hact with hact_eq | ⟨hPos, hhPos, gid_h, rest_h, hring_h, hgid_h, hhg_sc, hav0_h, hact_le_h, hact_eq⟩
    · have hstNext_eq : { stAct with usageByClass := uDec, groups := stAct.groups.set pPosMid pgFree } = stNest := by
        rw [hact_eq]; exact hstNext_unl
      dsimp only
      rw [hstNext_simp, hpg_act_eq]
      have hst_all := hstNext_eq
      exact ⟨hst_all ▸ hvac_n,
        ⟨by rw [List.length_set]; exact hpAct_lt, by rw [List.getElem_set_self], by rw [List.getElem_set_self]⟩,
        fun k hpk => hst_all.symm ▸ hpool_n k hpk,
        hst_all.symm ▸ huac_n,
        hact_cnt.1, hact_cnt.2.1,
        by rw [List.length_set]; exact hact_cnt.2.2.1,
        hact_cnt.2.2.2,
        by rw [show stAct.groups.set pPosMid pgFree = stNest.groups by rw [hact_eq]; exact hgroups_comm]; exact hsub_n,
        (congrArg Pure.MallocngState.allocTable hst_all).trans htbl_n,
        hma_mid_eq,
        by rw [show stAct.groups.set pPosMid pgFree = stNest.groups by rw [hact_eq]; exact hgroups_comm]; exact hphys_n,
        by rw [show stAct.groups.set pPosMid pgFree = stNest.groups by rw [hact_eq]; exact hgroups_comm]; exact hsc0_n,
        by rw [show stAct.groups.set pPosMid pgFree = stNest.groups by rw [hact_eq]; exact hgroups_comm]; exact hlast0_n,
        by rw [show stAct.groups.set pPosMid pgFree = stNest.groups by rw [hact_eq]; exact hgroups_comm]; exact hstride_n⟩
    · have hne_hp : hPos ≠ pPosMid := fun heq => by
        subst heq; change (stUnl.groups[pPosMid]'hhPos).sc = g.sc at hhg_sc
        rw [hpg_unl_eq] at hhg_sc; dsimp only [pg, g] at hhg_sc; omega
      have hhPos_n : hPos < stNest.groups.length := by rw [← hgroups_comm, List.length_set]; exact hhPos
      have hhg_n_opt : stNest.groups[hPos]? = some (stUnl.groups[hPos]'hhPos) := by
        rw [← hgroups_comm, List.getElem?_set_ne (Ne.symm hne_hp), List.getElem?_eq_getElem hhPos]
      have hhg_n_eq : stNest.groups[hPos]'hhPos_n = stUnl.groups[hPos]'hhPos :=
        Option.some.inj ((List.getElem?_eq_getElem hhPos_n).symm.trans hhg_n_opt)
      have hring_n : stNest.activeRings[g.sc]? = some (gid_h :: rest_h) := by rwa [har_eq]
      obtain ⟨hvac_na, _, htbl_na, _, _, _, hphys_na⟩ :=
        Pure.activateNewHead_vacated hvac_n hsc48 hhPos_n hne_hp hring_n (hhg_n_eq ▸ hgid_h) (hhg_n_eq ▸ hav0_h)
      let stNA := Pure.activateHeadGroupState stNest hPos (stNest.groups[hPos]'hhPos_n).activeIdx
      have hstNext_eq : ({ stAct with usageByClass := uDec, groups := stAct.groups.set pPosMid pgFree } : Pure.MallocngState) = stNA := by
        rw [hact_eq]
        unfold stNA Pure.activateHeadGroupState
        rw [List.getElem?_eq_getElem hhPos, List.getElem?_eq_getElem hhPos_n]; dsimp only
        rw [hhg_n_eq, set_comm_ne stUnl.groups hPos pPosMid hne_hp _ pgFree, hgroups_comm]
        have hset_s : ∀ (s1 s2 : Pure.MallocngState) (gs : List Pure.GroupDesc),
            { s1 with groups := gs } = s2 → ∀ gs2, { s1 with groups := gs2 } = { s2 with groups := gs2 } := by
          intro s1 s2 gs h gs2; subst h; rfl
        exact hset_s { stUnl with usageByClass := uDec } stNest (stUnl.groups.set pPosMid pgFree) hstNext_unl _
      have hgrp_na : stAct.groups.set pPosMid pgFree = stNA.groups := congrArg Pure.MallocngState.groups hstNext_eq
      dsimp only
      rw [hstNext_simp, hpg_act_eq]
      exact ⟨hstNext_eq ▸ hvac_na,
        ⟨by rw [List.length_set]; exact hpAct_lt, by rw [List.getElem_set_self], by rw [List.getElem_set_self]⟩,
        fun k hpk => hstNext_eq.symm ▸ (PoolStructInvWithInFlight_activateNewHead_vacated
          hvac_n (hpool_n k hpk) hhPos_n hne_hp (hhg_n_eq ▸ hav0_h)).1,
        hstNext_eq.symm ▸ UserAllocCountsEq.trans (UserAllocCountsEq_activateHeadGroup stNest hPos _) huac_n,
        hact_cnt.1, hact_cnt.2.1,
        by rw [List.length_set]; exact hact_cnt.2.2.1,
        hact_cnt.2.2.2,
        by rw [hgrp_na]; exact GroupsSubPreserved.trans (GroupsSubPreserved_activateHeadGroup stNest hPos _) hsub_n,
        (congrArg Pure.MallocngState.allocTable hstNext_eq).trans (htbl_na.trans htbl_n),
        hma_mid_eq,
        by rw [hgrp_na]; exact hphys_na.trans hphys_n,
        by rw [hgrp_na]; exact activateNewHeadState_sc0_act hhPos_n (hhg_n_eq ▸ hact_le_h) hsc0_n,
        by rw [hgrp_na]; exact activateNewHeadState_last0_sc hhPos_n hlast0_n,
        by rw [hgrp_na]; exact activateNewHeadState_sc48_stride hhPos_n hstride_n⟩

end VerifiedLibraries.Mallocng

end
