/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeNestedQueue

/-! # Pure & Spatial Active-Ring Unlink Cases (`NontrivialFreeNestedUnlinkBase`) -/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. Circular Ring Neighbor Algebra Under `Pure.eraseAt` -/

theorem getElem_eraseAt_idx {α : Type} (xs : List α) {k rIdx : Nat}
    (hk : k < xs.length) (hr : rIdx < xs.length) (hne : k ≠ rIdx) :
    let kNew := if k < rIdx then k else k - 1
    ∃ hkNew : kNew < (Pure.eraseAt xs rIdx).length, (Pure.eraseAt xs rIdx)[kNew]'hkNew = xs[k]'hk := by
  have hlen := Pure.eraseAt_length hr
  by_cases hlt : k < rIdx <;> simp only [hlt, ↓reduceIte]
  · exact ⟨by omega, Pure.getElem_eraseAt_lt xs hk hr hlt (by omega)⟩
  · exact ⟨by omega, Pure.getElem_eraseAt_gt xs hk hr (by omega) (by omega)⟩

private theorem ringPrev_eq_getElem {addrs : List (BitVec 64)} {i : Nat} (hpos : 0 < addrs.length) :
    Pure.ringPrev addrs i = addrs[(i + addrs.length - 1) % addrs.length]'(Nat.mod_lt _ hpos) := by
  unfold Pure.ringPrev; have hne : addrs.isEmpty = false := by cases h : addrs with | nil => simp [h] at hpos | cons _ _ => rfl
  rw [hne]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (Nat.mod_lt _ hpos)]

private theorem ringNext_eq_getElem {addrs : List (BitVec 64)} {i : Nat} (hpos : 0 < addrs.length) :
    Pure.ringNext addrs i = addrs[(i + 1) % addrs.length]'(Nat.mod_lt _ hpos) := by
  unfold Pure.ringNext; have hne : addrs.isEmpty = false := by cases h : addrs with | nil => simp [h] at hpos | cons _ _ => rfl
  rw [hne]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (Nat.mod_lt _ hpos)]

private theorem prev_idx_map_erase {L rIdx k : Nat} (hL : 3 ≤ L) (hr : rIdx < L) (hk : k < L)
    (hk_ne_r : k ≠ rIdx) (hk_ne_n : k ≠ (rIdx + 1) % L) :
    let m := (k + L - 1) % L; let kNew := if k < rIdx then k else k - 1
    m ≠ rIdx ∧ (kNew + (L - 1) - 1) % (L - 1) = (if m < rIdx then m else m - 1) := by
  dsimp only
  by_cases hk0 : k = 0
  · subst hk0
    have hr1 : rIdx + 1 < L := by
      by_cases heq : rIdx + 1 = L; · exfalso; apply hk_ne_n; rw [heq, Nat.mod_self]
      · omega
    rw [show 0 + L - 1 = L - 1 by omega, Nat.mod_eq_of_lt (by omega : L - 1 < L)]
    simp only [show 0 < rIdx by omega, ↓reduceIte, show ¬(L - 1 < rIdx) by omega]
    refine ⟨by omega, ?_⟩
    rw [show 0 + (L - 1) - 1 = L - 2 by omega, Nat.mod_eq_of_lt (by omega : L - 2 < L - 1)]; omega
  · rw [show k + L - 1 = (k - 1) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k - 1 < L)]
    have hk1_ne : k - 1 ≠ rIdx := fun heq => hk_ne_n (by rw [show k = rIdx + 1 by omega, Nat.mod_eq_of_lt (by omega : rIdx + 1 < L)])
    refine ⟨hk1_ne, ?_⟩
    by_cases hlt : k < rIdx
    · simp only [hlt, show k - 1 < rIdx by omega, ↓reduceIte]
      rw [show k + (L - 1) - 1 = (k - 1) + (L - 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k - 1 < L - 1)]
    · simp only [hlt, show ¬(k - 1 < rIdx) by omega, ↓reduceIte]
      rw [show (k - 1) + (L - 1) - 1 = (k - 1 - 1) + (L - 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k - 1 - 1 < L - 1)]

private theorem next_idx_map_erase {L rIdx k : Nat} (hL : 3 ≤ L) (hr : rIdx < L) (hk : k < L)
    (hk_ne_r : k ≠ rIdx) (hk_ne_p : k ≠ (rIdx + L - 1) % L) :
    let m := (k + 1) % L; let kNew := if k < rIdx then k else k - 1
    m ≠ rIdx ∧ (kNew + 1) % (L - 1) = (if m < rIdx then m else m - 1) := by
  dsimp only
  by_cases hk1 : k + 1 = L
  · have hr_pos : 0 < rIdx := by
      by_cases hr0 : rIdx = 0
      · exfalso; apply hk_ne_p; subst hr0; rw [show 0 + L - 1 = L - 1 by omega, Nat.mod_eq_of_lt (by omega : L - 1 < L)]; omega
      · omega
    rw [hk1, Nat.mod_self]; simp only [show ¬(k < rIdx) by omega, hr_pos, ↓reduceIte]
    exact ⟨by omega, by rw [show k - 1 + 1 = L - 1 by omega, Nat.mod_self]⟩
  · rw [Nat.mod_eq_of_lt (by omega : k + 1 < L)]
    have hk1_ne : k + 1 ≠ rIdx := fun heq => hk_ne_p (by
      rw [show rIdx + L - 1 = (rIdx - 1) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : rIdx - 1 < L)]; omega)
    refine ⟨hk1_ne, ?_⟩
    by_cases hlt : k < rIdx <;> simp only [hlt, ↓reduceIte]
    · simp only [show k + 1 < rIdx by omega, ↓reduceIte]; exact Nat.mod_eq_of_lt (by omega : k + 1 < L - 1)
    · simp only [show ¬(k + 1 < rIdx) by omega, ↓reduceIte]; rw [show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt (by omega : k < L - 1)]; omega

private theorem prev_next_adj_erase {L rIdx : Nat} (hL : 3 ≤ L) (hr : rIdx < L) :
    let pIdx := (rIdx + L - 1) % L; let nIdx := (rIdx + 1) % L
    let pNew := if pIdx < rIdx then pIdx else pIdx - 1; let nNew := if nIdx < rIdx then nIdx else nIdx - 1
    pIdx ≠ rIdx ∧ nIdx ≠ rIdx ∧ pIdx ≠ nIdx ∧ (pNew + 1) % (L - 1) = nNew ∧ (nNew + (L - 1) - 1) % (L - 1) = pNew := by
  dsimp only
  have hp_eq : (rIdx + L - 1) % L = if rIdx = 0 then L - 1 else rIdx - 1 := by
    by_cases hr0 : rIdx = 0
    · subst hr0; simp [Nat.mod_eq_of_lt (by omega : L - 1 < L)]
    · simp only [hr0, ↓reduceIte]; rw [show rIdx + L - 1 = (rIdx - 1) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hn_eq : (rIdx + 1) % L = if rIdx + 1 = L then 0 else rIdx + 1 := by
    by_cases hr1 : rIdx + 1 = L; · simp [hr1]
    · simp [hr1, Nat.mod_eq_of_lt (by omega : rIdx + 1 < L)]
  rw [hp_eq, hn_eq]
  by_cases hr0 : rIdx = 0
  · subst hr0; simp only [↓reduceIte, show ¬(0 + 1 = L) by omega, show ¬(L - 1 < 0) by omega, show ¬(0 + 1 < 0) by omega]
    refine ⟨by omega, by omega, by omega, ?_, ?_⟩
    · rw [show L - 1 - 1 + 1 = L - 1 by omega, Nat.mod_self]
    · rw [show (0 + 1 - 1) + (L - 1) - 1 = L - 2 by omega, Nat.mod_eq_of_lt (by omega : L - 2 < L - 1)]; omega
  · by_cases hr1 : rIdx + 1 = L
    · simp only [hr0, hr1, ↓reduceIte, show rIdx - 1 < rIdx by omega, show 0 < rIdx by omega]
      refine ⟨by omega, by omega, by omega, ?_, ?_⟩
      · rw [show rIdx - 1 + 1 = L - 1 by omega, Nat.mod_self]
      · rw [show 0 + (L - 1) - 1 = L - 2 by omega, Nat.mod_eq_of_lt (by omega : L - 2 < L - 1)]; omega
    · simp only [hr0, hr1, ↓reduceIte, show rIdx - 1 < rIdx by omega, show ¬(rIdx + 1 < rIdx) by omega]
      refine ⟨by omega, by omega, by omega, ?_, ?_⟩
      · rw [show rIdx - 1 + 1 = rIdx by omega, Nat.mod_eq_of_lt (by omega : rIdx < L - 1)]; omega
      · rw [show (rIdx + 1 - 1) + (L - 1) - 1 = (rIdx - 1) + (L - 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem filter_map_eq_ub {gs : List Pure.GroupDesc} (upd : Pure.GroupDesc → Pure.GroupDesc)
    (p : Pure.GroupDesc → Bool) (hp : ∀ x, p (upd x) = p x) (hunch : ∀ x ∈ gs, p x = true → upd x = x) :
    (gs.map upd).filter p = gs.filter p := by
  induction gs with | nil => rfl | cons x xs ih =>
    rw [List.map_cons, List.filter_cons, List.filter_cons, hp x]
    cases hpx : p x <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ih fun y hy => hunch y (List.mem_cons_of_mem x hy)
    · rw [hunch x List.mem_cons_self hpx, ih fun y hy => hunch y (List.mem_cons_of_mem x hy)]

/-! ## 2. Spatial & Pure Active-Ring Unlink Cases (`unlink_ring_cases`) -/

theorem unlink_ring_cases {vg : VaGranularity} {pl : LinkPlacement} {st : Pure.MallocngState}
    {gPos idx physBudget slotsBudget : Nat}
    (hvac : Pure.VacatedSlotState st gPos idx) (hsc48 : (st.groups[gPos]'hvac.1).sc < 48) :
    let g := st.groups[gPos]'hvac.1
    let gZero : Pure.GroupDesc := { g with prevMeta := 0#64, nextMeta := 0#64 }
    let ctxAddr := pl.atomAddr malloc_contextAtomId
    (g.nextMeta = 0#64 →
      let stUnl := Pure.unlinkAndEraseMmapGroupState st gPos none st.usageByClass
      g.prevMeta = 0#64 ∧
      (∀ hsc : g.sc < st.activeRings.length, g.groupId ∉ st.activeRings[g.sc]'hsc) ∧
      allocMetaStateSepAt vg pl stUnl physBudget slotsBudget = allocMetaStateSepAt vg pl st physBudget slotsBudget ∧
      sepList (groupSepAt vg) st.groups = (groupSepAt vg gZero ∗ sepList (groupSepAt vg) stUnl.groups)) ∧
    (g.nextMeta = g.metaAddr →
      let stUnl := Pure.unlinkAndEraseMmapGroupState st gPos (some 0) st.usageByClass
      g.prevMeta = g.metaAddr ∧
      (∃ (hsc : g.sc < st.activeRings.length) (hr0 : 0 < (st.activeRings[g.sc]'hsc).length),
        (st.activeRings[g.sc]'hsc)[0]'hr0 = g.groupId ∧ st.activeRings[g.sc]'hsc = [g.groupId]) ∧
      activeHeadMetaAddr st g.sc = g.metaAddr ∧
      activeHeadMetaAddr stUnl g.sc = 0#64 ∧
      mallocCtxNonActiveSepAt vg ctxAddr stUnl g.sc physBudget slotsBudget = mallocCtxNonActiveSepAt vg ctxAddr st g.sc physBudget slotsBudget ∧
      sepList (groupSepAt vg) st.groups = (groupSepAt vg g ∗ sepList (groupSepAt vg) stUnl.groups)) ∧
    (g.nextMeta ≠ 0#64 → g.nextMeta ≠ g.metaAddr →
      ∃ rIdx : Nat,
        let stUnl := Pure.unlinkAndEraseMmapGroupState st gPos (some rIdx) st.usageByClass
        (∃ (hsc : g.sc < st.activeRings.length) (hrIdx : rIdx < (st.activeRings[g.sc]'hsc).length),
          (st.activeRings[g.sc]'hsc)[rIdx]'hrIdx = g.groupId) ∧
        mallocCtxNonActiveSepAt vg ctxAddr stUnl g.sc physBudget slotsBudget = mallocCtxNonActiveSepAt vg ctxAddr st g.sc physBudget slotsBudget ∧
        ((rIdx = 0 ∧ activeHeadMetaAddr st g.sc = g.metaAddr ∧ activeHeadMetaAddr stUnl g.sc = g.nextMeta ∧
          ∃ (hPos : Nat) (hhPos : hPos < stUnl.groups.length),
            let hg := stUnl.groups[hPos]'hhPos
            activeHeadMetaAddr stUnl g.sc = hg.metaAddr ∧ hg.availMask = 0#32 ∧ hg.activeIdx < 32 ∧
            hg.metaAddr ≠ 0#64 ∧ hg.metaAddr.toNat % 8 = 0 ∧ hg.metaAddr.toNat + 40 ≤ USER_VA_LIMIT ∧
            (hg.groupAddr + 8#64).toNat + 1 ≤ 2 ^ 64 ∧
            (∃ (gid_h : Nat) (rest_h : List Nat),
              stUnl.activeRings[g.sc]? = some (gid_h :: rest_h) ∧ hg.groupId = gid_h ∧ hg.sc = g.sc ∧ hg.activeIdx ≤ hg.lastIdx)) ∨
         (0 < rIdx ∧ activeHeadMetaAddr st g.sc ≠ g.metaAddr ∧ activeHeadMetaAddr stUnl g.sc = activeHeadMetaAddr st g.sc)) ∧
        ((∃ gp ∈ Pure.eraseAt st.groups gPos,
            gp.groupId ≠ g.groupId ∧ gp.metaAddr = g.prevMeta ∧ g.nextMeta = gp.metaAddr ∧
            gp.metaAddr.toNat % 8 = 0 ∧ gp.metaAddr.toNat + 40 ≤ USER_VA_LIMIT ∧
            sepList (groupSepAt vg) st.groups =
              (groupSepAt vg g ∗ groupSepAt vg gp ∗ sepList (groupSepAt vg) ((Pure.eraseAt st.groups gPos).filter (fun x => !(x.groupId == gp.groupId)))) ∧
            (groupSepAt vg { gp with prevMeta := gp.metaAddr, nextMeta := gp.metaAddr } ∗
              sepList (groupSepAt vg) ((Pure.eraseAt st.groups gPos).filter (fun x => !(x.groupId == gp.groupId)))) =
              sepList (groupSepAt vg) stUnl.groups) ∨
         (∃ gp ∈ Pure.eraseAt st.groups gPos, ∃ gn ∈ Pure.eraseAt st.groups gPos,
            gp.groupId ≠ g.groupId ∧ gn.groupId ≠ g.groupId ∧ gp.groupId ≠ gn.groupId ∧
            gp.metaAddr = g.prevMeta ∧ gn.metaAddr = g.nextMeta ∧
            gp.metaAddr.toNat % 8 = 0 ∧ gp.metaAddr.toNat + 40 ≤ USER_VA_LIMIT ∧
            gn.metaAddr.toNat % 8 = 0 ∧ gn.metaAddr.toNat + 40 ≤ USER_VA_LIMIT ∧
            sepList (groupSepAt vg) st.groups =
              (groupSepAt vg g ∗ groupSepAt vg gp ∗ groupSepAt vg gn ∗
                sepList (groupSepAt vg) (((Pure.eraseAt st.groups gPos).filter (fun x => !(x.groupId == gp.groupId))).filter (fun x => !(x.groupId == gn.groupId)))) ∧
            (groupSepAt vg { gp with nextMeta := gn.metaAddr } ∗ groupSepAt vg { gn with prevMeta := gp.metaAddr } ∗
              sepList (groupSepAt vg) (((Pure.eraseAt st.groups gPos).filter (fun x => !(x.groupId == gp.groupId))).filter (fun x => !(x.groupId == gn.groupId)))) =
              sepList (groupSepAt vg) stUnl.groups))) := by
  obtain ⟨gw, hinv_stw, hgw_id, hgw_ma, _, hgw_p, hgw_n, hgw_sc, hnd_gid, hfind_w, hact_w, hmem_w⟩ := vacated_stw_facts_pub hvac
  obtain ⟨hm_nz, _, _⟩ := vacated_metaAddr_props hvac
  obtain ⟨hsc_len, hra_ne0, hif_n0, hif_nne0⟩ := Pure.vacated_ring_cases hvac hsc48
  have hgPos := hvac.1; dsimp only at *
  let g := st.groups[gPos]'hgPos
  let stw : Pure.MallocngState := { st with groups := st.groups.set gPos gw, nextAllocId := st.nextAllocId + 1 }
  have hnd_ma : (st.groups.map Pure.GroupDesc.metaAddr).Nodup := by
    have h0 := (inv_groups_nodup hinv_stw).2
    rwa [Pure.map_set_eq_of_eq Pure.GroupDesc.metaAddr st.groups gPos hgPos gw hgw_ma] at h0
  obtain ⟨herase_gid, herase_get_gid⟩ := Pure.mem_eraseAt_of_nodup_map hnd_gid hgPos
  obtain ⟨_, hrings_wf⟩ := inv_activeRings_wf hinv_stw
  have hdisj_other_sc : ∀ (i : Nat), i ≠ g.sc → ∀ gid ∈ st.activeRings.getD i [], gid ≠ g.groupId := by
    intro i hi gid hgid heq
    by_cases hi_lt : i < st.activeRings.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt] at hgid
      obtain ⟨gx, hgx_w, hgx_id, hgx_sc⟩ := (hrings_wf i hi_lt).2.1 gid hgid
      obtain ⟨k, hk_w, rfl⟩ := List.mem_iff_getElem.mp hgx_w
      have hk : k < st.groups.length := by simpa using hk_w
      by_cases hkg : k = gPos
      · subst hkg; simp [hgw_sc] at hgx_sc; exact hi hgx_sc.symm
      · simp only [List.getElem_set_ne (Ne.symm hkg)] at hgx_id hgx_sc
        have hkeq := Pure.nodup_map_getElem_eq hnd_gid hk hgPos (hgx_id.trans heq)
        exact hkg hkeq
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi_lt)] at hgid; cases hgid
  refine ⟨fun hn0 => ?_, fun hn_self => ?_, fun hne0 hne_self => ?_⟩
  · -- Case 1: `g.nextMeta = 0#64`
    obtain ⟨hp0, hnot_in⟩ := hif_n0 hn0
    let stUnl := Pure.unlinkAndEraseMmapGroupState st gPos none st.usageByClass
    have hstUnl_eq : stUnl = { st with groups := Pure.eraseAt st.groups gPos } := by
      unfold stUnl Pure.unlinkAndEraseMmapGroupState; rw [List.getElem?_eq_getElem hgPos]
    have hact_all : ∀ i, activeHeadMetaAddr stUnl i = activeHeadMetaAddr st i := fun i => by
      unfold activeHeadMetaAddr; rw [hstUnl_eq]; dsimp only
      cases hh : (st.activeRings.getD i []).head? with
      | none => rfl
      | some gid =>
        have hmem_i : gid ∈ st.activeRings.getD i [] := List.mem_of_head? hh
        have hne_gid : gid ≠ g.groupId := by
          by_cases heq_sc : i = g.sc
          · subst heq_sc; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsc_len] at hmem_i
            exact fun h => hnot_in (h ▸ hmem_i)
          · exact hdisj_other_sc i heq_sc gid hmem_i
        exact Pure.find_eraseAt_metaAddr st.groups gPos hgPos gid hne_gid
    have hctx_eq : allocMetaStateSepAt vg pl stUnl physBudget slotsBudget = allocMetaStateSepAt vg pl st physBudget slotsBudget := by
      rw [allocMetaStateSepAt_eq_active_split pl stUnl hsc48, allocMetaStateSepAt_eq_active_split pl st hsc48, hact_all g.sc]
      congr 1
      exact mallocCtxNonActiveSepAt_congr_ring _ physBudget slotsBudget (by rw [hstUnl_eq]) (by rw [hstUnl_eq])
        (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq])
        (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq])
        (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq])
        (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) fun i _ => hact_all i
    obtain ⟨hsplit, _⟩ := sepList_pos_split (groupSepAt vg) st.groups hgPos g
    have hgZ : ({ g with prevMeta := 0#64, nextMeta := 0#64 } : Pure.GroupDesc) = g := by
      dsimp only [g]; cases hge : st.groups[gPos]'hgPos
      rw [hge] at hp0 hn0; dsimp only at hp0 hn0; subst hp0 hn0; rfl
    exact ⟨hp0, fun _ => hnot_in, hctx_eq, by
      change sepList (groupSepAt vg) st.groups = groupSepAt vg { g with prevMeta := 0#64, nextMeta := 0#64 } ∗ sepList (groupSepAt vg) stUnl.groups
      rw [hstUnl_eq, hgZ]; exact hsplit⟩
  · -- Case 2: `g.nextMeta = g.metaAddr` (singleton ring)
    obtain ⟨rIdx, hrIdx, hget, hp_eq, _, hsing⟩ := hif_nne0 (hn_self ▸ hm_nz)
    obtain ⟨hring_eq, hr0⟩ := hsing hn_self; subst hr0
    let stUnl := Pure.unlinkAndEraseMmapGroupState st gPos (some 0) st.usageByClass
    have hgetD_sc : st.activeRings.getD g.sc [] = [g.groupId] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsc_len]; exact hring_eq
    have hupd_id : ∀ x ∈ Pure.eraseAt st.groups gPos, Pure.dequeueGroupMap g.groupId [] [] x = x := by
      intro x hx; obtain ⟨_, hne⟩ := herase_gid x hx
      unfold Pure.dequeueGroupMap; rw [beq_eq_false_iff_ne.mpr hne]; rfl
    have hmap_id : ∀ xs : List Pure.GroupDesc, (∀ x ∈ xs, Pure.dequeueGroupMap g.groupId [] [] x = x) →
        xs.map (Pure.dequeueGroupMap g.groupId [] []) = xs := by
      intro xs h; induction xs with | nil => rfl | cons a rest ih =>
        rw [List.map_cons, h a List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem a hy)]
    have hstUnl_raw : stUnl = { st with groups := (Pure.eraseAt st.groups gPos).map (Pure.dequeueGroupMap g.groupId [] []), activeRings := st.activeRings.set g.sc [] } := by
      unfold stUnl Pure.unlinkAndEraseMmapGroupState
      rw [List.getElem?_eq_getElem hgPos]; dsimp only
      have hgetD_g : st.activeRings.getD (st.groups[gPos]'hgPos).sc [] = [g.groupId] := hgetD_sc
      dsimp only [g] at hgetD_g; rw [hgetD_g]; rfl
    have hstUnl_eq : stUnl = { st with groups := Pure.eraseAt st.groups gPos, activeRings := st.activeRings.set g.sc [] } :=
      hstUnl_raw.trans (by rw [hmap_id _ hupd_id])
    have hp_self : g.prevMeta = g.metaAddr := by
      rw [hp_eq, hring_eq, List.map_singleton, find_gid_eq_some hnd_gid (List.getElem_mem hgPos)]; simp [Pure.ringPrev]; rfl
    have hact_st : activeHeadMetaAddr st g.sc = g.metaAddr := by
      rw [← hact_w]
      exact (activeHeadMetaAddr_of_head hinv_stw (g0 := gw)
        (by dsimp only [stw]; rw [List.getElem?_eq_getElem hsc_len, hring_eq])
        (List.mem_of_getElem (i := gPos) (h := by simp [hgPos]) (by simp)) hgw_id).trans hgw_ma
    have hact_unl : activeHeadMetaAddr stUnl g.sc = 0#64 :=
      activeHeadMetaAddr_of_nil (st := stUnl) (by rw [hstUnl_eq]; dsimp only; exact List.getElem?_set_self hsc_len)
    have hrest_act : ∀ i, i ≠ g.sc → activeHeadMetaAddr stUnl i = activeHeadMetaAddr st i := fun i hi => by
      unfold activeHeadMetaAddr; rw [hstUnl_eq]; dsimp only
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hi)]
      cases hh : (st.activeRings[i]?.getD []).head? with
      | none => rfl
      | some gid =>
        exact Pure.find_eraseAt_metaAddr st.groups gPos hgPos gid
          (hdisj_other_sc i hi gid (by rw [List.getD_eq_getElem?_getD]; exact List.mem_of_head? hh))
    have hnon_act : mallocCtxNonActiveSepAt vg (pl.atomAddr malloc_contextAtomId) stUnl g.sc physBudget slotsBudget =
        mallocCtxNonActiveSepAt vg (pl.atomAddr malloc_contextAtomId) st g.sc physBudget slotsBudget :=
      mallocCtxNonActiveSepAt_congr_ring _ physBudget slotsBudget (by rw [hstUnl_eq]) (by rw [hstUnl_eq])
        (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq])
        (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq])
        (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq])
        (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) hrest_act
    obtain ⟨hsplit, _⟩ := sepList_pos_split (groupSepAt vg) st.groups hgPos g
    exact ⟨hp_self, ⟨hsc_len, by rw [hring_eq]; simp, hget, hring_eq⟩, hact_st, hact_unl, hnon_act, by
      change sepList (groupSepAt vg) st.groups = groupSepAt vg g ∗ sepList (groupSepAt vg) stUnl.groups
      rw [hstUnl_eq]; exact hsplit⟩
  · -- Case 3: Multi-element ring (`ring.length ≥ 2`)
    obtain ⟨rIdx, hrIdx, hget, hp_eq, hn_eq, hnot_sing⟩ := hif_nne0 hne0
    let ring := st.activeRings[g.sc]'hsc_len
    have hrIdx_r : rIdx < ring.length := hrIdx
    let ringAddrs := ring.map fun gid => match st.groups.find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64
    have hral_eq : ringAddrs.length = ring.length := List.length_map _
    change g.prevMeta = Pure.ringPrev ringAddrs rIdx at hp_eq
    change g.nextMeta = Pure.ringNext ringAddrs rIdx at hn_eq
    let rest := Pure.eraseAt ring rIdx
    let restAddrs := rest.map fun gid => match st.groups.find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64
    let upd := Pure.dequeueGroupMap g.groupId restAddrs rest
    let stUnl := Pure.unlinkAndEraseMmapGroupState st gPos (some rIdx) st.usageByClass
    have hgetD_sc : st.activeRings.getD g.sc [] = ring := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsc_len]; rfl
    have hstUnl_eq : stUnl = { st with groups := (Pure.eraseAt st.groups gPos).map upd, activeRings := st.activeRings.set g.sc rest } := by
      unfold stUnl Pure.unlinkAndEraseMmapGroupState
      rw [List.getElem?_eq_getElem hgPos]; dsimp only
      have hgetD_g : st.activeRings.getD (st.groups[gPos]'hgPos).sc [] = ring := hgetD_sc
      rw [hgetD_g]; rfl
    obtain ⟨rn_nd, rn_mem, rn_av0, rn_links⟩ := hrings_wf g.sc hsc_len
    have hring_ge2 : 2 ≤ ring.length := by
      by_cases hlt2 : ring.length < 2
      · dsimp only [ring, g] at hlt2
        have hlen1 : (st.activeRings[(st.groups[gPos]'hgPos).sc]'hsc_len).length = 1 := by omega
        have hr0 : rIdx = 0 := by omega
        subst hr0
        cases hrl : (st.activeRings[(st.groups[gPos]'hgPos).sc]'hsc_len) with
        | nil => simp [hrl] at hlen1
        | cons a tl =>
          cases tl with
          | nil =>
            have ha : a = g.groupId := by simpa [hrl] using hget
            have hn_s : g.nextMeta = g.metaAddr := by
              rw [hn_eq]; dsimp only [ringAddrs, ring, g]; rw [hrl, ha, List.map_singleton, find_gid_eq_some hnd_gid (List.getElem_mem hgPos)]
              simp [Pure.ringNext]
            exact absurd hn_s hne_self
          | cons _ _ => simp [hrl] at hlen1
      · omega
    have hra_eq_er : restAddrs = Pure.eraseAt ringAddrs rIdx := by
      dsimp only [restAddrs, ringAddrs, rest]; exact Pure.eraseAt_map _ ring rIdx
    have hcore_u : ∀ x, (upd x).groupId = x.groupId ∧ (upd x).metaAddr = x.metaAddr ∧ (upd x).groupAddr = x.groupAddr ∧
        (upd x).availMask = x.availMask ∧ (upd x).freedMask = x.freedMask ∧ (upd x).lastIdx = x.lastIdx ∧
        (upd x).sc = x.sc ∧ (upd x).activeIdx = x.activeIdx := by
      intro x; dsimp only [upd, Pure.dequeueGroupMap]; split; · simp
      · cases rest.idxOf? x.groupId <;> simp
    have hfind_unl : ∀ id, id ≠ g.groupId →
        (match stUnl.groups.find? (fun x => x.groupId == id) with | some x => x.metaAddr | none => 0#64) =
        (match st.groups.find? (fun x => x.groupId == id) with | some x => x.metaAddr | none => 0#64) := by
      intro id hid; rw [hstUnl_eq]; dsimp only
      exact (find_map_dequeue_metaAddr (Pure.eraseAt st.groups gPos) g.groupId restAddrs rest id).trans
        (Pure.find_eraseAt_metaAddr st.groups gPos hgPos id hid)
    have hrest_act : ∀ i, i ≠ g.sc → activeHeadMetaAddr stUnl i = activeHeadMetaAddr st i := fun i hi => by
      unfold activeHeadMetaAddr
      have har_eq : stUnl.activeRings = st.activeRings.set g.sc rest := by rw [hstUnl_eq]
      rw [har_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hi)]
      cases hh : (st.activeRings[i]?.getD []).head? with
      | none => rfl
      | some gid =>
        exact hfind_unl gid (hdisj_other_sc i hi gid (by rw [List.getD_eq_getElem?_getD]; exact List.mem_of_head? hh))
    have hnon_act : mallocCtxNonActiveSepAt vg (pl.atomAddr malloc_contextAtomId) stUnl g.sc physBudget slotsBudget =
        mallocCtxNonActiveSepAt vg (pl.atomAddr malloc_contextAtomId) st g.sc physBudget slotsBudget :=
      mallocCtxNonActiveSepAt_congr_ring _ physBudget slotsBudget (by rw [hstUnl_eq]) (by rw [hstUnl_eq])
        (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq])
        (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq])
        (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq])
        (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) hrest_act
    -- Helper to look up any `k < ring.length` (`k ≠ rIdx`) in `eraseAt st.groups gPos`
    have hlookup_other : ∀ (k : Nat) (hk : k < ring.length), k ≠ rIdx →
        ∃ (pos : Nat) (hpos : pos < st.groups.length), pos ≠ gPos ∧
          let gx := st.groups[pos]'hpos
          gx ∈ Pure.eraseAt st.groups gPos ∧ gx.groupId = ring[k]'hk ∧ gx.sc = g.sc ∧ gx.groupId ≠ g.groupId ∧
          ringAddrs[k]'(hral_eq ▸ hk) = gx.metaAddr ∧
          gx.metaAddr ≠ 0#64 ∧ gx.metaAddr.toNat % 8 = 0 ∧ gx.metaAddr.toNat + 40 ≤ USER_VA_LIMIT ∧
          gx.activeIdx ≤ gx.lastIdx ∧ gx.lastIdx < 32 ∧ (gx.groupAddr + 8#64).toNat + 1 ≤ 2 ^ 64 ∧
          gx.prevMeta = Pure.ringPrev ringAddrs k ∧ gx.nextMeta = Pure.ringNext ringAddrs k := by
      intro k hk hkne
      obtain ⟨gxw, hgxw_mem, hgxw_id, hgxw_sc⟩ := rn_mem (ring[k]'hk) (List.getElem_mem hk)
      obtain ⟨pos, hpos_w, rfl⟩ := List.mem_iff_getElem.mp hgxw_mem
      have hpos : pos < st.groups.length := by simpa using hpos_w
      have hne_gid_r : ring[k]'hk ≠ g.groupId := fun heq => by
        have heq2 : ring[k]'hk = ring[rIdx]'hrIdx_r := heq.trans hget.symm
        exact hkne (Pure.nodup_map_getElem_eq (f := id) (by simpa using rn_nd) hk hrIdx_r heq2)
      have hpos_ne : pos ≠ gPos := fun heq => by
        subst heq; simp [hgw_id] at hgxw_id; exact hne_gid_r hgxw_id.symm
      simp only [List.getElem_set_ne (Ne.symm hpos_ne)] at hgxw_id hgxw_sc
      let gx := st.groups[pos]'hpos
      have hgxw_mem2 : gx ∈ stw.groups := (hmem_w gx (hgxw_id ▸ hne_gid_r)).mpr (List.getElem_mem hpos)
      obtain ⟨hm_ne_x, hm_al_x, hm_lim_x⟩ := metaAddr_props_of_inv hinv_stw hgxw_mem2
      have hwf_x := hinv_stw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 gx hgxw_mem2
      have hg8_bnd : (gx.groupAddr + 8#64).toNat + 1 ≤ 2 ^ 64 := by
        have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
        have hva_eq : Pure.PURE_USER_VA_LIMIT = USER_VA_LIMIT := rfl
        have hg_lim : gx.groupAddr.toNat + 12 ≤ USER_VA_LIMIT := by
          by_cases hmp : 0 < gx.mapPages
          · have hm := (hwf_x.2.2.2.2.2.2.2.2.2.2.2.1 hmp); rw [hva_eq] at hm; omega
          · have hm := (hwf_x.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)); rw [hva_eq] at hm; omega
        rw [BitVec.toNat_add]; change (gx.groupAddr.toNat + 8) % 2 ^ 64 + 1 ≤ 2 ^ 64
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hra_w : (ring.map fun gid => match (st.groups.set gPos gw).find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64) = ringAddrs :=
        List.map_congr_left fun id _ => hfind_w id
      have hlinks_x := rn_links k hk gx hgxw_mem2 hgxw_id
      change gx.prevMeta = Pure.ringPrev (ring.map fun gid => match (st.groups.set gPos gw).find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64) k ∧
        gx.nextMeta = Pure.ringNext (ring.map fun gid => match (st.groups.set gPos gw).find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64) k at hlinks_x
      rw [hra_w] at hlinks_x
      have hra_k : ringAddrs[k]'(hral_eq ▸ hk) = gx.metaAddr := by
        dsimp only [ringAddrs]; rw [List.getElem_map, ← hgxw_id, find_gid_eq_some hnd_gid (List.getElem_mem hpos)]
      exact ⟨pos, hpos, hpos_ne, herase_get_gid pos hpos hpos_ne, hgxw_id, hgxw_sc, hgxw_id ▸ hne_gid_r,
        hra_k, hm_ne_x, hm_al_x, hm_lim_x, hwf_x.2.2.2.2.2.2.1, hwf_x.2.2.2.2.2.1, hg8_bnd, hlinks_x.1, hlinks_x.2⟩
    refine ⟨rIdx, ⟨hsc_len, hrIdx, hget⟩, hnon_act, ?_, ?_⟩
    · -- Head characterization (`rIdx = 0` vs `0 < rIdx`)
      by_cases hr0 : rIdx = 0
      · left; subst hr0
        have h1_lt : 1 < ring.length := by omega
        obtain ⟨pos1, hpos1, _, hgx1_er, hgx1_id, hgx1_sc, hgx1_ne, hra_1, hm_ne1, hm_al1, hm_lim1, hact_le1, hlast1, hg8_1, _, _⟩ :=
          hlookup_other 1 h1_lt (by omega)
        let gn := st.groups[pos1]'hpos1
        have hn_meta : g.nextMeta = gn.metaAddr := by
          rw [hn_eq, ringNext_eq_getElem (by rw [hral_eq]; omega)]
          have hmod1 : (0 + 1) % ringAddrs.length = 1 := Nat.mod_eq_of_lt (by rw [hral_eq]; omega)
          simpa [hmod1] using hra_1
        have hring_cons : ∃ rest_h, ring = g.groupId :: gn.groupId :: rest_h := by
          rcases hrl : ring with _ | ⟨a, _ | ⟨b, tl⟩⟩
          · simp [hrl] at h1_lt
          · simp [hrl] at h1_lt
          · dsimp only [ring, g] at hrl
            have ha : a = g.groupId := by simpa [hrl] using hget
            have hb : b = gn.groupId := by dsimp only [ring, g] at hgx1_id; simpa [hrl] using hgx1_id.symm
            exact ⟨tl, by subst ha hb; rfl⟩
        obtain ⟨rest_h, hring_c⟩ := hring_cons
        have hact_st : activeHeadMetaAddr st g.sc = g.metaAddr := by
          rw [← hact_w]
          exact (activeHeadMetaAddr_of_head hinv_stw (g0 := gw)
            (by dsimp only [stw]; rw [List.getElem?_eq_getElem hsc_len]; exact congrArg some hring_c)
            (List.mem_of_getElem (i := gPos) (h := by simp [hgPos]) (by simp)) hgw_id).trans hgw_ma
        have hrest_c : rest = gn.groupId :: rest_h := by dsimp only [rest]; rw [hring_c]; rfl
        have hur_ring : stUnl.activeRings[g.sc]? = some (gn.groupId :: rest_h) := by
          rw [hstUnl_eq]; dsimp only; rw [List.getElem?_set_self hsc_len, hrest_c]
        obtain ⟨ePos, hePos, he_eq⟩ := List.mem_iff_getElem.mp hgx1_er
        have hhPos : ePos < stUnl.groups.length := by rw [hstUnl_eq]; simp [hePos]
        have hug_opt : stUnl.groups[ePos]? = some (upd gn) := by
          rw [hstUnl_eq]; dsimp only
          rw [List.getElem?_eq_getElem (by rw [List.length_map]; exact hePos), List.getElem_map, he_eq]
        have hug_eq : stUnl.groups[ePos]'hhPos = upd gn :=
          Option.some.inj ((List.getElem?_eq_getElem hhPos).symm.trans hug_opt)
        have hact_unl : activeHeadMetaAddr stUnl g.sc = gn.metaAddr := by
          unfold activeHeadMetaAddr
          rw [List.getD_eq_getElem?_getD, hur_ring]; simp only [Option.getD_some, List.head?_cons]
          exact (hfind_unl gn.groupId hgx1_ne).trans (by rw [find_gid_eq_some hnd_gid (List.getElem_mem hpos1)])
        have hav0_1 : gn.availMask = 0#32 := by
          have hin_tl : gn.groupId ∈ (st.activeRings[g.sc]'hsc_len).drop 1 := by
            change gn.groupId ∈ ring.drop 1; rw [hring_c]; simp
          exact (rn_av0 gn.groupId hin_tl gn ((hmem_w gn hgx1_ne).mpr (List.getElem_mem hpos1)) rfl).1
        refine ⟨rfl, hact_st, hact_unl.trans hn_meta.symm, ePos, hhPos, ?_⟩
        rw [hug_eq]
        obtain ⟨c_id, c_ma, c_ga, c_av, _, c_li, c_sc, c_ai⟩ := hcore_u gn
        rw [c_ma, c_av, c_ai, c_ga, c_id, c_sc, c_li]
        exact ⟨hact_unl, hav0_1, Nat.lt_of_le_of_lt hact_le1 hlast1, hm_ne1, hm_al1, hm_lim1, hg8_1,
          gn.groupId, rest_h, hur_ring, rfl, hgx1_sc, hact_le1⟩
      · right
        have hr_pos : 0 < rIdx := Nat.pos_of_ne_zero hr0
        obtain ⟨pos0, hpos0, hpos0_ne, _, hgx0_id, _, hgx0_ne, _, _, _, _, _, _, _, _, _⟩ :=
          hlookup_other 0 (by omega) (Ne.symm hr0)
        let gh0 := st.groups[pos0]'hpos0
        have hring_c : ∃ tl, ring = gh0.groupId :: tl := by
          cases hrl : ring with
          | nil => simp [hrl] at hring_ge2
          | cons a tl =>
            dsimp only [ring, g] at hrl hgx0_id
            have ha : a = gh0.groupId := by simpa [hrl] using hgx0_id.symm
            exact ⟨tl, by subst ha; rfl⟩
        obtain ⟨tl, hring_cons⟩ := hring_c
        have hrest_c : ∃ tlRest, rest = gh0.groupId :: tlRest := by
          rcases rIdx with _ | rPred
          · omega
          · exact ⟨Pure.eraseAt tl rPred, by dsimp only [rest]; rw [hring_cons]; rfl⟩
        obtain ⟨tlRest, hrest_cons⟩ := hrest_c
        have hact_st : activeHeadMetaAddr st g.sc = gh0.metaAddr := by
          unfold activeHeadMetaAddr
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsc_len]; simp only [Option.getD_some]
          dsimp only [ring, g] at hring_cons
          rw [hring_cons]; simp only [List.head?_cons]; rw [find_gid_eq_some hnd_gid (List.getElem_mem hpos0)]
        have hur0 : stUnl.activeRings[g.sc]? = some (gh0.groupId :: tlRest) := by
          rw [hstUnl_eq]; dsimp only; rw [List.getElem?_set_self hsc_len, hrest_cons]
        have hact_unl : activeHeadMetaAddr stUnl g.sc = gh0.metaAddr := by
          unfold activeHeadMetaAddr
          rw [List.getD_eq_getElem?_getD, hur0]; simp only [Option.getD_some, List.head?_cons]
          exact (hfind_unl gh0.groupId hgx0_ne).trans (by rw [find_gid_eq_some hnd_gid (List.getElem_mem hpos0)])
        have hma_ne_g : gh0.metaAddr ≠ g.metaAddr := fun heq =>
          hpos0_ne (Pure.nodup_map_getElem_eq hnd_ma hpos0 hgPos heq)
        exact ⟨hr_pos, hact_st ▸ hma_ne_g, hact_unl.trans hact_st.symm⟩
    · -- Spatial `sepList (groupSepAt vg)` split: `ring.length = 2` vs `ring.length ≥ 3`
      obtain ⟨hsplit_g, _⟩ := sepList_pos_split (groupSepAt vg) st.groups hgPos g
      have hnd_er : ((Pure.eraseAt st.groups gPos).map Pure.GroupDesc.groupId).Nodup := by
        rw [Pure.eraseAt_map]; exact Pure.eraseAt_nodup hnd_gid gPos
      have hnd_unl : (stUnl.groups.map Pure.GroupDesc.groupId).Nodup := by
        rw [hstUnl_eq]; dsimp only; rw [List.map_map]
        have hf : (Pure.GroupDesc.groupId ∘ upd) = Pure.GroupDesc.groupId := funext fun x => (hcore_u x).1
        rw [hf]; exact hnd_er
      have hrest_nd : rest.Nodup := Pure.eraseAt_nodup rn_nd rIdx
      by_cases hlen2 : ring.length = 2
      · -- 2-element ring
        left
        let oIdx := 1 - rIdx
        have ho_lt : oIdx < ring.length := by omega
        have ho_ne : oIdx ≠ rIdx := by omega
        obtain ⟨posP, hposP, _, hgp_er, hgp_id, _, hgp_ne, hra_o, _, hm_alP, hm_limP, _, _, _, _, _⟩ :=
          hlookup_other oIdx ho_lt ho_ne
        let gp := st.groups[posP]'hposP
        have hp_meta : g.prevMeta = gp.metaAddr := by
          rw [hp_eq, ringPrev_eq_getElem (by rw [hral_eq]; omega)]
          have hmod : (rIdx + ringAddrs.length - 1) % ringAddrs.length = oIdx := by
            rw [hral_eq, hlen2]; dsimp only [oIdx]; omega
          simpa [hmod] using hra_o
        have hn_meta : g.nextMeta = gp.metaAddr := by
          rw [hn_eq, ringNext_eq_getElem (by rw [hral_eq]; omega)]
          have hmod : (rIdx + 1) % ringAddrs.length = oIdx := by
            rw [hral_eq, hlen2]; dsimp only [oIdx]; omega
          simpa [hmod] using hra_o
        have hrest_s : rest = [gp.groupId] := by
          rcases hrl : ring with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
          · simp [hrl] at hlen2
          · simp [hrl] at hlen2
          · dsimp only [ring, g] at hrl hgp_id
            have hr01 : rIdx = 0 ∨ rIdx = 1 := by omega
            rcases hr01 with rfl | rfl
            · have hb : b = gp.groupId := by dsimp only [oIdx] at hgp_id; simpa [hrl] using hgp_id.symm
              subst hb; dsimp only [rest, ring, g]; rw [hrl]; rfl
            · have ha : a = gp.groupId := by dsimp only [oIdx] at hgp_id; simpa [hrl] using hgp_id.symm
              subst ha; dsimp only [rest, ring, g]; rw [hrl]; rfl
          · simp [hrl] at hlen2
        have hra_s : restAddrs = [gp.metaAddr] := by
          dsimp only [restAddrs]; rw [hrest_s, List.map_singleton, find_gid_eq_some hnd_gid (List.getElem_mem hposP)]
        have hugp_eq : upd gp = { gp with prevMeta := gp.metaAddr, nextMeta := gp.metaAddr } := by
          dsimp only [upd, Pure.dequeueGroupMap]; rw [beq_eq_false_iff_ne.mpr hgp_ne]; simp [hrest_s, hra_s, Pure.ringPrev, Pure.ringNext]
        have hugp_mem : upd gp ∈ stUnl.groups := by rw [hstUnl_eq]; exact List.mem_map_of_mem hgp_er
        have hsl_er := sepList_extract_gid (groupSepAt vg) hnd_er hgp_er rfl
        have hsl_unl := sepList_extract_gid (groupSepAt vg) hnd_unl hugp_mem (hcore_u gp).1
        have hfilt : stUnl.groups.filter (fun x => !(x.groupId == gp.groupId)) =
            (Pure.eraseAt st.groups gPos).filter (fun x => !(x.groupId == gp.groupId)) := by
          rw [hstUnl_eq]; dsimp only
          refine filter_map_eq_ub upd _ (fun x => by rw [(hcore_u x).1]) fun x hxm hx => ?_
          obtain ⟨_, hne_xg⟩ := herase_gid x hxm
          have hne_xp : x.groupId ≠ gp.groupId := beq_eq_false_iff_ne.mp (by simpa using hx)
          dsimp only [upd, Pure.dequeueGroupMap]; rw [beq_eq_false_iff_ne.mpr hne_xg]
          simp only [Bool.false_eq_true, ↓reduceIte, hrest_s, idxOf_eq_none_of_not_mem (fun h => hne_xp (List.mem_singleton.mp h))]
        exact ⟨gp, hgp_er, hgp_ne, hp_meta.symm, hn_meta.trans hp_meta.symm ▸ hn_meta, hm_alP, hm_limP,
          by rw [hsplit_g, hsl_er], by change _ = sepList (groupSepAt vg) stUnl.groups; rw [hsl_unl, hugp_eq, hfilt]⟩
      · -- `≥ 3`-element ring
        right
        have hL3 : 3 ≤ ring.length := by omega
        let pIdx := (rIdx + ring.length - 1) % ring.length; let nIdx := (rIdx + 1) % ring.length
        obtain ⟨hp_ne_r, hn_ne_r, hp_ne_n, hpNew_next, hnNew_prev⟩ := prev_next_adj_erase hL3 hrIdx_r
        have hp_lt : pIdx < ring.length := Nat.mod_lt _ (by omega); have hn_lt : nIdx < ring.length := Nat.mod_lt _ (by omega)
        obtain ⟨posP, hposP, _, hgp_er, hgp_id, _, hgp_ne, hra_p, _, hm_alP, hm_limP, _, _, _, hgp_prev, _⟩ := hlookup_other pIdx hp_lt hp_ne_r
        obtain ⟨posN, hposN, _, hgn_er, hgn_id, _, hgn_ne, hra_n, _, hm_alN, hm_limN, _, _, _, _, hgn_next⟩ := hlookup_other nIdx hn_lt hn_ne_r
        let gp := st.groups[posP]'hposP; let gn := st.groups[posN]'hposN
        have hgp_ne_gn : gp.groupId ≠ gn.groupId := fun heq =>
          hp_ne_n (Pure.nodup_map_getElem_eq (f := id) (by simpa using rn_nd) hp_lt hn_lt (by rw [← hgp_id, ← hgn_id, heq]))
        have hrest_len : rest.length = ring.length - 1 := Pure.eraseAt_length hrIdx_r
        have hra_rest_len : restAddrs.length = ring.length - 1 := (List.length_map _).trans hrest_len
        have her_ra_len : (Pure.eraseAt ringAddrs rIdx).length = ring.length - 1 := hra_eq_er ▸ hra_rest_len
        have hp_meta : gp.metaAddr = g.prevMeta := by
          rw [hp_eq, ringPrev_eq_getElem (by rw [hral_eq]; omega), ← hra_p]; congr 1; rw [hral_eq]
        have hn_meta : gn.metaAddr = g.nextMeta := by
          rw [hn_eq, ringNext_eq_getElem (by rw [hral_eq]; omega), ← hra_n]; congr 1; rw [hral_eq]
        let pNew := if pIdx < rIdx then pIdx else pIdx - 1
        let nNew := if nIdx < rIdx then nIdx else nIdx - 1
        obtain ⟨hpNew_lt, hrest_p⟩ := getElem_eraseAt_idx ring hp_lt hrIdx_r hp_ne_r
        obtain ⟨hnNew_lt, hrest_n⟩ := getElem_eraseAt_idx ring hn_lt hrIdx_r hn_ne_r
        obtain ⟨hpNew_ra_lt, hra_rest_p⟩ := getElem_eraseAt_idx ringAddrs (by rw [hral_eq]; exact hp_lt) (by rw [hral_eq]; exact hrIdx_r) hp_ne_r
        obtain ⟨hnNew_ra_lt, hra_rest_n⟩ := getElem_eraseAt_idx ringAddrs (by rw [hral_eq]; exact hn_lt) (by rw [hral_eq]; exact hrIdx_r) hn_ne_r
        have hidx_p : rest.idxOf? gp.groupId = some pNew := by
          rw [← hrest_p.trans hgp_id.symm]; exact idxOf_eq_some_of_nodup hrest_nd hpNew_lt
        have hidx_n : rest.idxOf? gn.groupId = some nNew := by
          rw [← hrest_n.trans hgn_id.symm]; exact idxOf_eq_some_of_nodup hrest_nd hnNew_lt
        have hugp_eq : upd gp = { gp with nextMeta := gn.metaAddr } := by
          dsimp only [upd, Pure.dequeueGroupMap]; rw [beq_eq_false_iff_ne.mpr hgp_ne]
          simp only [Bool.false_eq_true, ↓reduceIte, hidx_p]
          have hprev_eq : Pure.ringPrev restAddrs pNew = gp.prevMeta := by
            obtain ⟨hm_ne, hm_idx⟩ := prev_idx_map_erase hL3 hrIdx_r hp_lt hp_ne_r hp_ne_n
            obtain ⟨_, hra_m⟩ := getElem_eraseAt_idx ringAddrs (by rw [hral_eq]; exact Nat.mod_lt _ (by omega)) (by rw [hral_eq]; exact hrIdx_r) hm_ne
            rw [hgp_prev, ringPrev_eq_getElem (by rw [hra_rest_len]; omega), ringPrev_eq_getElem (by rw [hral_eq]; omega)]
            dsimp only [pNew]
            simp only [hra_eq_er, her_ra_len, hral_eq, hm_idx] at hra_m ⊢; exact hra_m
          have hnext_eq : Pure.ringNext restAddrs pNew = gn.metaAddr := by
            rw [ringNext_eq_getElem (by rw [hra_rest_len]; omega), ← hra_n]
            dsimp only [pNew, nNew, pIdx, nIdx] at hpNew_next hra_rest_n ⊢
            simp only [hra_eq_er, her_ra_len, hpNew_next]; exact hra_rest_n
          rw [hprev_eq, hnext_eq]
        have hugn_eq : upd gn = { gn with prevMeta := gp.metaAddr } := by
          dsimp only [upd, Pure.dequeueGroupMap]; rw [beq_eq_false_iff_ne.mpr hgn_ne]
          simp only [Bool.false_eq_true, ↓reduceIte, hidx_n]
          have hprev_eq : Pure.ringPrev restAddrs nNew = gp.metaAddr := by
            rw [ringPrev_eq_getElem (by rw [hra_rest_len]; omega), ← hra_p]
            dsimp only [pNew, nNew, pIdx, nIdx] at hnNew_prev hra_rest_p ⊢
            simp only [hra_eq_er, her_ra_len, hnNew_prev]; exact hra_rest_p
          have hnext_eq : Pure.ringNext restAddrs nNew = gn.nextMeta := by
            obtain ⟨hm_ne, hm_idx⟩ := next_idx_map_erase hL3 hrIdx_r hn_lt hn_ne_r (Ne.symm hp_ne_n)
            obtain ⟨_, hra_m⟩ := getElem_eraseAt_idx ringAddrs (by rw [hral_eq]; exact Nat.mod_lt _ (by omega)) (by rw [hral_eq]; exact hrIdx_r) hm_ne
            rw [hgn_next, ringNext_eq_getElem (by rw [hra_rest_len]; omega), ringNext_eq_getElem (by rw [hral_eq]; omega)]
            dsimp only [nNew]
            simp only [hra_eq_er, her_ra_len, hral_eq, hm_idx] at hra_m ⊢; exact hra_m
          rw [hprev_eq, hnext_eq]
        have hupd_other : ∀ x ∈ Pure.eraseAt st.groups gPos,
            x.groupId ≠ gp.groupId → x.groupId ≠ gn.groupId → upd x = x := by
          intro x hx_er hne_xp hne_xn
          obtain ⟨hx_mem, hne_xg⟩ := herase_gid x hx_er
          dsimp only [upd, Pure.dequeueGroupMap]; rw [beq_eq_false_iff_ne.mpr hne_xg]; simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hxr : x.groupId ∈ rest
          · obtain ⟨jNew, hjNew, hrest_j⟩ := List.mem_iff_getElem.mp hxr
            have hidx_x : rest.idxOf? x.groupId = some jNew := by rw [← hrest_j]; exact idxOf_eq_some_of_nodup hrest_nd hjNew
            rw [hidx_x]; dsimp only
            obtain ⟨hin_ring, _⟩ := (Pure.mem_eraseAt_of_nodup_map (f := id) (by simpa using rn_nd) hrIdx_r).1 x.groupId hxr
            obtain ⟨k, hk, hring_k⟩ := List.mem_iff_getElem.mp hin_ring
            have hk_ne_r : k ≠ rIdx := fun heq => by subst heq; exact hne_xg (hring_k.symm.trans hget)
            have hk_ne_p : k ≠ pIdx := fun heq => by subst heq; exact hne_xp (hring_k.symm.trans hgp_id.symm)
            have hk_ne_n : k ≠ nIdx := fun heq => by subst heq; exact hne_xn (hring_k.symm.trans hgn_id.symm)
            obtain ⟨hkNew_lt, hrest_k⟩ := getElem_eraseAt_idx ring hk hrIdx_r hk_ne_r
            have hj_eq : jNew = (if k < rIdx then k else k - 1) :=
              Pure.nodup_map_getElem_eq (f := id) (by simpa using hrest_nd) hjNew hkNew_lt
                (by dsimp only [id]; exact hrest_j.trans (hrest_k.trans hring_k).symm)
            subst hj_eq
            have hra_w : (ring.map fun gid => match (st.groups.set gPos gw).find? (fun y => y.groupId == gid) with | some y => y.metaAddr | none => 0#64) = ringAddrs :=
              List.map_congr_left fun id _ => hfind_w id
            have hxl := rn_links k hk x ((hmem_w x hne_xg).mpr hx_mem) hring_k.symm
            change x.prevMeta = Pure.ringPrev (ring.map fun gid => match (st.groups.set gPos gw).find? (fun y => y.groupId == gid) with | some y => y.metaAddr | none => 0#64) k ∧
              x.nextMeta = Pure.ringNext (ring.map fun gid => match (st.groups.set gPos gw).find? (fun y => y.groupId == gid) with | some y => y.metaAddr | none => 0#64) k at hxl
            rw [hra_w] at hxl
            obtain ⟨hmp_ne, hmp_idx⟩ := prev_idx_map_erase hL3 hrIdx_r hk hk_ne_r hk_ne_n
            obtain ⟨_, hra_mp⟩ := getElem_eraseAt_idx ringAddrs (by rw [hral_eq]; exact Nat.mod_lt _ (by omega)) (by rw [hral_eq]; exact hrIdx_r) hmp_ne
            obtain ⟨hmn_ne, hmn_idx⟩ := next_idx_map_erase hL3 hrIdx_r hk hk_ne_r hk_ne_p
            obtain ⟨_, hra_mn⟩ := getElem_eraseAt_idx ringAddrs (by rw [hral_eq]; exact Nat.mod_lt _ (by omega)) (by rw [hral_eq]; exact hrIdx_r) hmn_ne
            have hp_x : Pure.ringPrev restAddrs (if k < rIdx then k else k - 1) = x.prevMeta := by
              rw [hxl.1, ringPrev_eq_getElem (by rw [hra_rest_len]; omega), ringPrev_eq_getElem (by rw [hral_eq]; omega)]
              simp only [hra_eq_er, her_ra_len, hral_eq, hmp_idx] at hra_mp ⊢; exact hra_mp
            have hn_x : Pure.ringNext restAddrs (if k < rIdx then k else k - 1) = x.nextMeta := by
              rw [hxl.2, ringNext_eq_getElem (by rw [hra_rest_len]; omega), ringNext_eq_getElem (by rw [hral_eq]; omega)]
              simp only [hra_eq_er, her_ra_len, hral_eq, hmn_idx] at hra_mn ⊢; exact hra_mn
            rw [hp_x, hn_x]
          · rw [idxOf_eq_none_of_not_mem hxr]
        have hnot_eq_gn_gp : (!(gn.groupId == gp.groupId)) = true := by
          rw [beq_eq_false_iff_ne.mpr (Ne.symm hgp_ne_gn)]; rfl
        have hsl_er1 := sepList_extract_gid (groupSepAt vg) hnd_er hgp_er rfl
        have hsl_er2 := sepList_extract_gid (groupSepAt vg) (nodup_map_filter_gid gp.groupId hnd_er)
          (List.mem_filter.mpr ⟨hgn_er, hnot_eq_gn_gp⟩) rfl
        have hugp_mem : upd gp ∈ stUnl.groups := by rw [hstUnl_eq]; exact List.mem_map_of_mem hgp_er
        have hugn_mem : upd gn ∈ stUnl.groups := by rw [hstUnl_eq]; exact List.mem_map_of_mem hgn_er
        have hsl_unl1 := sepList_extract_gid (groupSepAt vg) hnd_unl hugp_mem (hcore_u gp).1
        have hsl_unl2 := sepList_extract_gid (groupSepAt vg) (nodup_map_filter_gid gp.groupId hnd_unl)
          (List.mem_filter.mpr ⟨hugn_mem, by rw [(hcore_u gn).1]; exact hnot_eq_gn_gp⟩) (hcore_u gn).1
        have hfilt2 : (stUnl.groups.filter (fun x => !(x.groupId == gp.groupId))).filter (fun x => !(x.groupId == gn.groupId)) =
            ((Pure.eraseAt st.groups gPos).filter (fun x => !(x.groupId == gp.groupId))).filter (fun x => !(x.groupId == gn.groupId)) := by
          rw [List.filter_filter, List.filter_filter, hstUnl_eq]; dsimp only
          refine filter_map_eq_ub upd _ (fun x => by rw [(hcore_u x).1]) fun x hxm hx => ?_
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hx
          exact hupd_other x hxm hx.2 hx.1
        exact ⟨gp, hgp_er, gn, hgn_er, hgp_ne, hgn_ne, hgp_ne_gn, hp_meta, hn_meta, hm_alP, hm_limP, hm_alN, hm_limN,
          by rw [hsplit_g, hsl_er1, hsl_er2],
          by change _ = sepList (groupSepAt vg) stUnl.groups; rw [hsl_unl1, hsl_unl2, hugp_eq, hugn_eq, hfilt2]⟩

end VerifiedLibraries.Mallocng

end
