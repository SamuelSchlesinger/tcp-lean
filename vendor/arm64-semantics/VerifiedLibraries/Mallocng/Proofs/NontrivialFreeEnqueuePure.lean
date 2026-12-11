/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeSlotPure

/-!
# Pure Vacated-Group Enqueue Transition (`NontrivialFreeEnqueuePure`)

Proves `enqueueVacatedGroup_inv` (`nontrivial_free+0x424..+0x4a4`), appending `g.groupId` to the tail
of `st.activeRings[g.sc]`, updating circular ring neighbor links, and setting `g.freedMask := 1#32 <<< idx`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.Mallocng.Pure

def enqueueGroupMap (gidNew idx : Nat) (ring' : List Nat) (ringAddrs' : List (BitVec 64))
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

def enqueueVacatedGroupState (st : MallocngState) (gPos idx : Nat) : MallocngState :=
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
        groups := st.groups.map (enqueueGroupMap g.groupId idx ring' ringAddrs')
        activeRings := st.activeRings.set g.sc ring' }

theorem enqueueVacatedGroup_inv {st : MallocngState} {gPos idx : Nat}
    (hvac : VacatedSlotState st gPos idx)
    (hsc48 : (st.groups[gPos]'hvac.1).sc < 48)
    (hstride : sizeClassStride (st.groups[gPos]'hvac.1).sc ≤ (st.groups[gPos]'hvac.1).stride)
    (hav0 : (st.groups[gPos]'hvac.1).availMask = 0#32)
    (hfm0 : (st.groups[gPos]'hvac.1).freedMask = 0#32)
    (hnot_in : ∀ hsc : (st.groups[gPos]'hvac.1).sc < st.activeRings.length,
      (st.groups[gPos]'hvac.1).groupId ∉ st.activeRings[(st.groups[gPos]'hvac.1).sc]'hsc) :
    let st' := enqueueVacatedGroupState st gPos idx
    MallocngStateInv st' ∧
    st'.allocTable = st.allocTable ∧
    st'.metaAreas = st.metaAreas ∧
    st'.freeMetaRing = st.freeMetaRing ∧
    st'.groups.map GroupDesc.metaAddr = st.groups.map GroupDesc.metaAddr ∧
    (st'.groups.map GroupDesc.physBytes).sum = (st.groups.map GroupDesc.physBytes).sum := by
  dsimp only
  have hnd_all := vacated_flatMap_nodup hvac
  obtain ⟨_, _, _, hinit1, _, _, _, hlast32, hsl_len, _, _, _⟩ := VacatedSlotState.groupWf_wit hvac
  obtain ⟨hgPos, hidx, hdr3, req, off, hsl_free, hinv_w⟩ := hvac
  have hvac' : VacatedSlotState st gPos idx := ⟨hgPos, hidx, hdr3, req, off, hsl_free, hinv_w⟩
  let g := st.groups[gPos]'hgPos
  let gw : GroupDesc := { g with slots := g.slots.set idx (.userAlloc st.nextAllocId req off) }
  have hwd : withDummyUserAlloc st gPos idx req off =
      { st with groups := st.groups.set gPos gw, nextAllocId := st.nextAllocId + 1 } := by
    simp [withDummyUserAlloc, hgPos, g, gw]
  rw [hwd] at hinv_w
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, _, h28, h29, ⟨_, h30b⟩, h31, h32⟩ := hinv_w
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h28 h29 h30b h31 h32
  have hgid_nodup : (st.groups.map GroupDesc.groupId).Nodup := by
    rwa [map_set_eq_of_eq GroupDesc.groupId st.groups gPos hgPos gw rfl] at h24
  have hmeta_nodup : (st.groups.map GroupDesc.metaAddr).Nodup := by
    rwa [map_set_eq_of_eq GroupDesc.metaAddr st.groups gPos hgPos gw rfl] at h25
  have hsc_len : g.sc < st.activeRings.length := by dsimp only [g]; omega
  let ring := st.activeRings[g.sc]'hsc_len
  let ring' := ring ++ [g.groupId]
  let ringAddrs' := ring'.map fun gid =>
    match st.groups.find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64
  let upd := enqueueGroupMap g.groupId idx ring' ringAddrs'
  have hgetD_ring : st.activeRings.getD g.sc [] = ring := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsc_len]; rfl
  have hst'_eq : enqueueVacatedGroupState st gPos idx =
      { st with groups := st.groups.map upd, activeRings := st.activeRings.set g.sc ring' } := by
    unfold enqueueVacatedGroupState
    rw [List.getElem?_eq_getElem hgPos]
    dsimp only
    change { st with
      groups := st.groups.map (enqueueGroupMap g.groupId idx ((st.activeRings.getD g.sc []) ++ [g.groupId]) _)
      activeRings := st.activeRings.set g.sc ((st.activeRings.getD g.sc []) ++ [g.groupId]) } = _
    rw [hgetD_ring]
  rw [hst'_eq]
  let st' : MallocngState := { st with groups := st.groups.map upd, activeRings := st.activeRings.set g.sc ring' }
  have hcore : ∀ x,
      (upd x).groupId = x.groupId ∧ (upd x).metaAddr = x.metaAddr ∧
      (upd x).groupAddr = x.groupAddr ∧ (upd x).availMask = x.availMask ∧
      (upd x).lastIdx = x.lastIdx ∧ (upd x).freeable = x.freeable ∧
      (upd x).sc = x.sc ∧ (upd x).mapPages = x.mapPages ∧
      (upd x).activeIdx = x.activeIdx ∧ (upd x).parentSlot = x.parentSlot ∧
      (upd x).nestedBytes = x.nestedBytes ∧ (upd x).nestingDepth = x.nestingDepth ∧
      (upd x).slots = x.slots := by
    intro x; dsimp only [upd, enqueueGroupMap]
    split
    · simp
    · cases ring'.idxOf? x.groupId <;> simp
  obtain ⟨hm_gid, hm_meta, hm_phys, hm_ua, hm_tab_aux, hm_find⟩ := map_upd_preserves_meta_and_table st upd
    (fun x => by obtain ⟨c1, c2, c3, _, c5, _, c7, c8, _, _, _, _, c13⟩ := hcore x; exact ⟨c1, c2, c3, c5, c7, c8, c13⟩)
  have hm_tab : st'.allocTable = st.allocTable := hm_tab_aux
  have hwf_all := vacated_upd_groups_wf (st' := st') hvac' (fun _ => hstride) upd
    rfl rfl rfl rfl hcore
    (by
      have h0 : (st.groups[gPos]'hgPos).freedMask ||| (1#32 <<< idx) = 1#32 <<< idx := by
        rw [hfm0]; simp
      simp [upd, enqueueGroupMap, g, h0])
    (fun k hk0 hne => by
      have hne_id : (st.groups[k]'hk0).groupId ≠ g.groupId :=
        fun heq => hne (nodup_map_getElem_eq hgid_nodup hk0 hgPos heq)
      dsimp only [upd, enqueueGroupMap]
      rw [beq_false_of_ne hne_id]
      cases ring'.idxOf? (st.groups[k]'hk0).groupId <;> rfl)
  have hidx_lt32 : idx < 32 := by omega
  have h1_ne : (1#32 <<< idx) ≠ 0#32 := (shiftLeft_one_lt_pow32 (by omega) hlast32).2
  have hgw_mem : gw ∈ st.groups.set gPos gw :=
    List.mem_of_getElem (i := gPos) (h := by simp [hgPos]) (by simp)
  have h9' : st'.initDone = 0 →
      st'.freeMetaRing = [] ∧ st'.availMetaCount = 0 ∧ st'.availMetaAreas = 0 ∧
      st'.metaAllocShift = 0 ∧ st'.metaAreas = [] ∧ st'.groups = [] ∧
      st'.activeRings = List.replicate 48 [] := by
    intro h0; change st.initDone = 0 at h0; rw [hinit1] at h0; cases h0
  have hgeom_w : ∀ gx ∈ st'.groups, ∃ gw0 ∈ st.groups.set gPos gw,
      gx.sc = gw0.sc ∧ gx.activeIdx = gw0.activeIdx ∧ gx.lastIdx = gw0.lastIdx ∧
      gx.mapPages = gw0.mapPages ∧ gx.stride = gw0.stride := by
    intro gx hgx
    obtain ⟨x0, hx0_mem, rfl⟩ := List.mem_map.mp hgx
    obtain ⟨k, hk0, rfl⟩ := List.getElem_of_mem hx0_mem
    obtain ⟨_, _, _, _, c5, _, c7, c8, c9, _, _, _, _⟩ := hcore (st.groups[k]'hk0)
    have hstr : (upd (st.groups[k]'hk0)).stride = (st.groups[k]'hk0).stride := by
      simp [GroupDesc.stride, c5, c7, c8]
    by_cases hk_eq : k = gPos
    · subst hk_eq; exact ⟨gw, hgw_mem, c7, c9, c5, c8, hstr⟩
    · have hmem_k : st.groups[k]'hk0 ∈ st.groups.set gPos gw :=
        List.mem_of_getElem (i := k) (h := by simp [hk0]) (by simp [List.getElem_set_ne (Ne.symm hk_eq)])
      exact ⟨st.groups[k]'hk0, hmem_k, c7, c9, c5, c8, hstr⟩
  refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, by simp [h8], h9', h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, h22, h23,
    by dsimp only [st']; rwa [hm_gid],
    by dsimp only [st']; rwa [hm_meta],
    fun m hm => by
      dsimp only [st']; rw [hm_meta]
      have h := h26 m hm
      rwa [map_set_eq_of_eq GroupDesc.metaAddr st.groups gPos hgPos gw rfl] at h,
    hwf_all, ?_, ?_, ⟨by dsimp only [st']; rwa [hm_ua], ?_⟩, ?_,
    ⟨h32.1,
      fun gx hgx hsc0 => by
        obtain ⟨gw0, hgw0, es, ea, el, _, _⟩ := hgeom_w gx hgx
        rw [ea, el]; exact h32.2.1 gw0 hgw0 (es ▸ hsc0),
      fun gx hgx h48 hl0 hmp0 => by
        obtain ⟨gw0, hgw0, es, _, el, em, _⟩ := hgeom_w gx hgx
        rw [es, em]; exact h32.2.2.1 gw0 hgw0 (es ▸ h48) (el ▸ hl0) (em ▸ hmp0),
      fun gx hgx h48 => by
        obtain ⟨gw0, hgw0, es, _, _, _, estr⟩ := hgeom_w gx hgx
        rw [estr]; exact h32.2.2.2 gw0 hgw0 (es ▸ h48)⟩⟩,
    hm_tab, rfl, rfl, hm_meta, congrArg List.sum hm_phys⟩
  · intro gx hgx pid pidx hp
    obtain ⟨x0, hx0_mem, rfl⟩ := List.mem_map.mp hgx
    obtain ⟨k, hk0, rfl⟩ := List.getElem_of_mem hx0_mem
    have hkw : k < (st.groups.set gPos gw).length := by simp [hk0]
    have hps_w : ((st.groups.set gPos gw)[k]'hkw).parentSlot = some (pid, pidx) ∧
        ((st.groups.set gPos gw)[k]'hkw).groupId = (upd (st.groups[k]'hk0)).groupId := by
      rw [(hcore _).1]; rw [(hcore _).2.2.2.2.2.2.2.2.2.1] at hp
      by_cases hk_eq : k = gPos
      · subst hk_eq; simp [gw, g]; exact hp
      · simp [List.getElem_set_ne (Ne.symm hk_eq)]; exact hp
    obtain ⟨pg, hpg_mem, hpg_id, hpidx_lt, preq, poff, hpg_sl⟩ := h28 _ (List.getElem_mem hkw) pid pidx hps_w.1
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hpg_mem
    have hm0 : m < st.groups.length := by simpa using hm
    refine ⟨upd (st.groups[m]'hm0), List.mem_map_of_mem (List.getElem_mem hm0), ?_, ?_⟩
    · rw [(hcore _).1]
      by_cases hmg : m = gPos
      · subst hmg; simpa [gw, g] using hpg_id
      · simpa [List.getElem_set_ne (Ne.symm hmg)] using hpg_id
    · rw [← hps_w.2]
      have hc_sl := (hcore (st.groups[m]'hm0)).2.2.2.2.2.2.2.2.2.2.2.2
      by_cases hmg : m = gPos
      · subst hmg
        have hne_pidx : pidx ≠ idx := by intro heq; subst heq; simp [gw] at hpg_sl
        have hpidx0 : pidx < (upd (st.groups[m]'hm0)).slots.length := by rw [hc_sl]; simpa [gw, g] using hpidx_lt
        refine ⟨hpidx0, preq, poff, ?_⟩
        have hget : (upd (st.groups[m]'hm0)).slots[pidx]'hpidx0 =
            (st.groups[m]'hm0).slots[pidx]'(by rwa [← hc_sl]) := by
          have : ∀ {l1 l2 : List SlotStatus} (he : l1 = l2) {p : Nat} {h1 : p < l1.length} {h2 : p < l2.length},
              l1[p]'h1 = l2[p]'h2 := by intro _ _ he _ _ _; subst he; rfl
          exact this hc_sl
        rw [hget]
        simpa [gw, g, List.getElem_set_ne (Ne.symm hne_pidx)] using hpg_sl
      · have hpidx0 : pidx < (upd (st.groups[m]'hm0)).slots.length := by
          rw [hc_sl]; simpa [List.getElem_set_ne (Ne.symm hmg)] using hpidx_lt
        refine ⟨hpidx0, preq, poff, ?_⟩
        have hget : (upd (st.groups[m]'hm0)).slots[pidx]'hpidx0 =
            (st.groups[m]'hm0).slots[pidx]'(by rwa [← hc_sl]) := by
          have : ∀ {l1 l2 : List SlotStatus} (he : l1 = l2) {p : Nat} {h1 : p < l1.length} {h2 : p < l2.length},
              l1[p]'h1 = l2[p]'h2 := by intro _ _ he _ _ _; subst he; rfl
          exact this hc_sl
        rw [hget]
        simpa [List.getElem_set_ne (Ne.symm hmg)] using hpg_sl
  · intro sc' hsc'
    have hsc'_0 : sc' < st.activeRings.length := by simpa [st'] using hsc'
    by_cases hsc_eq : sc' = g.sc
    · subst hsc_eq
      dsimp only [st']
      simp only [List.getElem_set_self]
      obtain ⟨rn1, rn2, rn3, _⟩ := h29 g.sc hsc_len
      have hg_notin_ring : g.groupId ∉ ring := hnot_in hsc_len
      have hring'_nd : ring'.Nodup := by
        rw [List.nodup_append]
        exact ⟨rn1, by simp, fun a ha b hb hab => by simp at hb; subst hb; subst hab; exact hg_notin_ring ha⟩
      refine ⟨hring'_nd, ?_, ?_, ?_⟩
      · intro gid hgid
        rw [List.mem_append] at hgid
        rcases hgid with hgid | hgid
        · obtain ⟨gx, hgx, e1, e2⟩ := rn2 gid hgid
          obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hgx
          have hm0 : m < st.groups.length := by simpa using hm
          refine ⟨upd (st.groups[m]'hm0), List.mem_map_of_mem (List.getElem_mem hm0), ?_, ?_⟩
          · rw [(hcore _).1]; by_cases hmg : m = gPos
            · subst hmg; simpa [gw, g] using e1
            · simpa [List.getElem_set_ne (Ne.symm hmg)] using e1
          · rw [(hcore _).2.2.2.2.2.2.1]; by_cases hmg : m = gPos
            · subst hmg; rfl
            · simpa [List.getElem_set_ne (Ne.symm hmg)] using e2
        · simp at hgid; subst hgid
          exact ⟨upd g, List.mem_map_of_mem (List.getElem_mem hgPos), (hcore g).1, (hcore g).2.2.2.2.2.2.1⟩
      · intro gid hgid gx hgx hgid_eq
        obtain ⟨x0, hx0_mem, rfl⟩ := List.mem_map.mp hgx
        obtain ⟨k, hk0, rfl⟩ := List.getElem_of_mem hx0_mem
        rw [(hcore _).1] at hgid_eq; rw [(hcore _).2.2.2.1]
        by_cases hk_eq : k = gPos
        · subst hk_eq
          exact ⟨hav0, by simpa [upd, enqueueGroupMap, g] using h1_ne⟩
        · have hne_id : (st.groups[k]'hk0).groupId ≠ g.groupId :=
            fun heq => hk_eq (nodup_map_getElem_eq hgid_nodup hk0 hgPos heq)
          -- `gid = x0.groupId ≠ g.groupId`, and `gid ∈ ring'.drop 1 = (ring ++ [g.groupId]).drop 1`:
          -- note `ring` cannot be `[]` (if `ring = []`, `ring'.drop 1 = []`, contradiction!)
          have hring_drop : gid ∈ ring.drop 1 := by
            cases hr : ring with
            | nil => simp [ring', hr] at hgid
            | cons a rest =>
              simp only [ring', hr, List.cons_append, List.drop_succ_cons, List.drop_zero, List.mem_append] at hgid
              rcases hgid with hm | hm
              · simpa [hr] using hm
              · simp at hm; exact absurd (hgid_eq.trans hm) hne_id
          have hmem_w : st.groups[k]'hk0 ∈ st.groups.set gPos gw :=
            List.mem_of_getElem (i := k) (h := by simp [hk0]) (by simp [List.getElem_set_ne (Ne.symm hk_eq)])
          have ⟨ha0, hf_ne⟩ := rn3 gid hring_drop _ hmem_w hgid_eq
          have hfm_same : (upd (st.groups[k]'hk0)).freedMask = (st.groups[k]'hk0).freedMask := by
            dsimp only [upd, enqueueGroupMap]; rw [beq_false_of_ne hne_id]
            cases ring'.idxOf? (st.groups[k]'hk0).groupId <;> rfl
          exact ⟨ha0, hfm_same ▸ hf_ne⟩
      · intro i hi gx hgx hgid_eq
        obtain ⟨x0, hx0_mem, rfl⟩ := List.mem_map.mp hgx
        obtain ⟨k, hk0, rfl⟩ := List.getElem_of_mem hx0_mem
        rw [(hcore _).1] at hgid_eq
        have hmap_eq : ring'.map (fun gid =>
            match (st.groups.map upd).find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64) =
            ringAddrs' := by
          apply List.map_congr_left; intro id _; exact hm_find id
        change (upd (st.groups[k]'hk0)).prevMeta =
            ringPrev (ring'.map (fun gid =>
              match (st.groups.map upd).find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64)) i ∧
          (upd (st.groups[k]'hk0)).nextMeta =
            ringNext (ring'.map (fun gid =>
              match (st.groups.map upd).find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64)) i
        rw [hmap_eq]
        by_cases hk_eq : k = gPos
        · subst hk_eq
          have hi_eq : i = ring.length := by
            have hnd_id : (ring'.map id).Nodup := by simpa using hring'_nd
            have hlast : ring'[ring.length]'(by simp [ring']) = g.groupId := by simp [ring']
            have heq_i : ring'[i]'hi = ring'[ring.length]'(by simp [ring']) :=
              hgid_eq.symm.trans hlast.symm
            exact nodup_map_getElem_eq hnd_id hi (by simp [ring']) (by simpa using heq_i)
          subst hi_eq
          have hlen_sub : ring'.length - 1 = ring.length := by simp [ring']
          simp [upd, enqueueGroupMap, g, hlen_sub]
        · have hne_id : (st.groups[k]'hk0).groupId ≠ g.groupId :=
            fun heq => hk_eq (nodup_map_getElem_eq hgid_nodup hk0 hgPos heq)
          have hidxOf : ring'.idxOf? (st.groups[k]'hk0).groupId = some i := by
            rw [hgid_eq, List.idxOf?_eq_some_iff]
            refine ⟨hi, rfl, fun j hj heqj => ?_⟩
            have hnd_id : (ring'.map id).Nodup := by simpa using hring'_nd
            have hji : j = i := nodup_map_getElem_eq hnd_id (Nat.lt_trans hj hi) hi (by simpa using heqj)
            omega
          dsimp only [upd, enqueueGroupMap]
          rw [beq_false_of_ne hne_id]; simp [hidxOf]
    · dsimp only [st']
      simp only [List.getElem_set_ne (Ne.symm hsc_eq)]
      obtain ⟨rn1, rn2, rn3, rn4⟩ := h29 sc' hsc'_0
      -- No group in `activeRings[sc']` (`sc' ≠ g.sc`) has `groupId` in `ring'`!
      have hdisj_sc' : ∀ id ∈ st.activeRings[sc']'hsc'_0, id ≠ g.groupId ∧ id ∉ ring' := by
        intro id hid
        obtain ⟨gx, hgx, e1, e2⟩ := rn2 id hid
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hgx
        have hm0 : m < st.groups.length := by simpa using hm
        have hm_sc : (st.groups[m]'hm0).sc = sc' ∧ (st.groups[m]'hm0).groupId = id := by
          by_cases hmg : m = gPos
          · subst hmg; exact ⟨by simpa [gw, g] using e2, by simpa [gw, g] using e1⟩
          · exact ⟨by simpa [List.getElem_set_ne (Ne.symm hmg)] using e2,
                   by simpa [List.getElem_set_ne (Ne.symm hmg)] using e1⟩
        have hne_g : id ≠ g.groupId := by
          intro heq; have hmg := nodup_map_getElem_eq hgid_nodup hm0 hgPos (hm_sc.2.trans heq)
          subst hmg; exact hsc_eq hm_sc.1.symm
        refine ⟨hne_g, fun hin => ?_⟩
        rw [List.mem_append] at hin
        rcases hin with hin | hin
        · obtain ⟨_, rn2_g, _, _⟩ := h29 g.sc hsc_len
          obtain ⟨gy, hgy, f1, f2⟩ := rn2_g id hin
          obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hgy
          have hn0 : n < st.groups.length := by simpa using hn
          have hn_sc : (st.groups[n]'hn0).sc = g.sc ∧ (st.groups[n]'hn0).groupId = id := by
            by_cases hng : n = gPos
            · subst hng; exact ⟨rfl, by simpa [gw, g] using f1⟩
            · exact ⟨by simpa [List.getElem_set_ne (Ne.symm hng)] using f2,
                     by simpa [List.getElem_set_ne (Ne.symm hng)] using f1⟩
          have hmn := nodup_map_getElem_eq hgid_nodup hm0 hn0 (hm_sc.2.trans hn_sc.2.symm)
          subst hmn; exact hsc_eq (hm_sc.1.symm.trans hn_sc.1)
        · simp at hin; exact hne_g hin
      refine ⟨rn1, ?_, ?_, ?_⟩
      · intro gid hgid
        obtain ⟨gx, hgx, e1, e2⟩ := rn2 gid hgid
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hgx
        have hm0 : m < st.groups.length := by simpa using hm
        refine ⟨upd (st.groups[m]'hm0), List.mem_map_of_mem (List.getElem_mem hm0), ?_, ?_⟩
        · rw [(hcore _).1]; by_cases hmg : m = gPos
          · subst hmg; simpa [gw, g] using e1
          · simpa [List.getElem_set_ne (Ne.symm hmg)] using e1
        · rw [(hcore _).2.2.2.2.2.2.1]; by_cases hmg : m = gPos
          · subst hmg; simpa [gw, g] using e2
          · simpa [List.getElem_set_ne (Ne.symm hmg)] using e2
      · intro gid hgid gx hgx hgid_eq
        obtain ⟨x0, hx0_mem, rfl⟩ := List.mem_map.mp hgx
        obtain ⟨k, hk0, rfl⟩ := List.getElem_of_mem hx0_mem
        rw [(hcore _).1] at hgid_eq
        have ⟨hne_g, _⟩ := hdisj_sc' gid (List.mem_of_mem_drop hgid)
        have hne_id : (st.groups[k]'hk0).groupId ≠ g.groupId := hgid_eq ▸ hne_g
        have hk_ne : k ≠ gPos := fun h => by subst h; exact hne_id rfl
        have hmem_w : st.groups[k]'hk0 ∈ st.groups.set gPos gw :=
          List.mem_of_getElem (i := k) (h := by simp [hk0]) (by simp [List.getElem_set_ne (Ne.symm hk_ne)])
        have hfm_same : (upd (st.groups[k]'hk0)).freedMask = (st.groups[k]'hk0).freedMask := by
          dsimp only [upd, enqueueGroupMap]; rw [beq_false_of_ne hne_id]
          cases ring'.idxOf? (st.groups[k]'hk0).groupId <;> rfl
        rw [(hcore _).2.2.2.1, hfm_same]
        exact rn3 gid hgid _ hmem_w hgid_eq
      · intro i hi gx hgx hgid_eq
        obtain ⟨x0, hx0_mem, rfl⟩ := List.mem_map.mp hgx
        obtain ⟨k, hk0, rfl⟩ := List.getElem_of_mem hx0_mem
        rw [(hcore _).1] at hgid_eq
        obtain ⟨hne_g, hnot_r'⟩ := hdisj_sc' (st.groups[k]'hk0).groupId (hgid_eq ▸ List.getElem_mem hi)
        have hk_ne : k ≠ gPos := fun h => by subst h; exact hne_g rfl
        have hupd_id : upd (st.groups[k]'hk0) = st.groups[k]'hk0 := by
          dsimp only [upd, enqueueGroupMap]
          rw [beq_false_of_ne hne_g]; simp [List.idxOf?_eq_none_iff.mpr hnot_r']
        rw [hupd_id]
        have hmap_eq : (st.activeRings[sc']'hsc'_0).map (fun gid =>
            match (st.groups.map upd).find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64) =
            (st.activeRings[sc']'hsc'_0).map (fun gid =>
            match (st.groups.set gPos gw).find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64) := by
          apply List.map_congr_left; intro gid' _
          exact (hm_find gid').trans (find_set_metaAddr st.groups gPos hgPos gw rfl rfl gid').symm
        change (st.groups[k]'hk0).prevMeta =
            ringPrev ((st.activeRings[sc']'hsc'_0).map (fun gid =>
              match (st.groups.map upd).find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64)) i ∧
          (st.groups[k]'hk0).nextMeta =
            ringNext ((st.activeRings[sc']'hsc'_0).map (fun gid =>
              match (st.groups.map upd).find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64)) i
        rw [hmap_eq]
        have hmem_w : st.groups[k]'hk0 ∈ st.groups.set gPos gw :=
          List.mem_of_getElem (i := k) (h := by simp [hk0]) (by simp [List.getElem_set_ne (Ne.symm hk_ne)])
        exact rn4 i hi _ hmem_w hgid_eq
  · intro gx hgx hcond
    obtain ⟨x0, hx0_mem, rfl⟩ := List.mem_map.mp hgx
    obtain ⟨k, hk0, rfl⟩ := List.getElem_of_mem hx0_mem
    by_cases hk_eq : k = gPos
    · subst hk_eq
      rcases hcond with hge | hnotin
      · rw [(hcore _).2.2.2.2.2.2.1] at hge; exact absurd hsc48 (by omega)
      · have hsc_lt' : (upd (st.groups[k]'hk0)).sc < st'.activeRings.length := by
          dsimp only [st', g] at hsc_len ⊢; rw [(hcore _).2.2.2.2.2.2.1]; simp [hsc_len]
        have hin' : (upd (st.groups[k]'hk0)).groupId ∈ st'.activeRings[(upd (st.groups[k]'hk0)).sc]'hsc_lt' := by
          dsimp only [st']; simp only [(hcore _).1, (hcore _).2.2.2.2.2.2.1]
          change g.groupId ∈ (st.activeRings.set g.sc ring')[g.sc]'_
          simp [ring', g]
        exact False.elim (hnotin hsc_lt' hin')
    · have hne_id : (st.groups[k]'hk0).groupId ≠ g.groupId :=
        fun heq => hk_eq (nodup_map_getElem_eq hgid_nodup hk0 hgPos heq)
      have hnot_r' : (st.groups[k]'hk0).groupId ∉ ring' := by
        intro hin
        rw [List.mem_append] at hin
        rcases hin with hin | hin
        · obtain ⟨_, rn2_g, _, _⟩ := h29 g.sc hsc_len
          obtain ⟨gy, hgy, f1, f2⟩ := rn2_g _ hin
          obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hgy
          have hn0 : n < st.groups.length := by simpa using hn
          have hkn : k = n := by
            apply nodup_map_getElem_eq hgid_nodup hk0 hn0
            by_cases hng : n = gPos
            · subst hng; simpa [gw, g] using f1.symm
            · simpa [List.getElem_set_ne (Ne.symm hng)] using f1.symm
          subst hkn
          have hsc_k : (st.groups[k]'hk0).sc = g.sc := by
            simpa [List.getElem_set_ne (Ne.symm hk_eq)] using f2
          rcases hcond with hge | hnotin
          · rw [(hcore _).2.2.2.2.2.2.1, hsc_k] at hge; exact absurd hsc48 (by omega)
          · have hsc_lt' : (upd (st.groups[k]'hk0)).sc < st'.activeRings.length := by
              dsimp only [st']; rw [(hcore _).2.2.2.2.2.2.1, hsc_k]; simp [hsc_len]
            have hin' : (upd (st.groups[k]'hk0)).groupId ∈ st'.activeRings[(upd (st.groups[k]'hk0)).sc]'hsc_lt' := by
              dsimp only [st']; simp [(hcore _).1, (hcore _).2.2.2.2.2.2.1, hsc_k, ring', hin]
            exact hnotin hsc_lt' hin'
        · simp at hin; exact hne_id hin
      have hupd_id : upd (st.groups[k]'hk0) = st.groups[k]'hk0 := by
        dsimp only [upd, enqueueGroupMap]
        rw [beq_false_of_ne hne_id]; simp [List.idxOf?_eq_none_iff.mpr hnot_r']
      rw [hupd_id] at hcond ⊢
      have hcond_old : (st.groups[k]'hk0).sc ≥ 48 ∨
          ∀ hsc : (st.groups[k]'hk0).sc < st.activeRings.length,
            (st.groups[k]'hk0).groupId ∉ st.activeRings[(st.groups[k]'hk0).sc]'hsc := by
        rcases hcond with hge | hnotin
        · exact Or.inl hge
        · refine Or.inr (fun hsc_k hin => ?_)
          have hsc_lt' : (st.groups[k]'hk0).sc < st'.activeRings.length := by simp [st', hsc_k]
          apply hnotin hsc_lt'
          dsimp only [st']
          by_cases hsc_eq : (st.groups[k]'hk0).sc = g.sc
          · have hin_g : (st.groups[k]'hk0).groupId ∈ ring := by
              dsimp only [ring]; simp only [← hsc_eq]; exact hin
            simp [hsc_eq, ring', hin_g]
          · simpa [List.getElem_set_ne (Ne.symm hsc_eq)] using hin
      have hmem_w : st.groups[k]'hk0 ∈ st.groups.set gPos gw :=
        List.mem_of_getElem (i := k) (h := by simp [hk0]) (by simp [List.getElem_set_ne (Ne.symm hk_eq)])
      exact h30b _ hmem_w hcond_old
  · dsimp only [st']; rw [hm_phys]
    rwa [map_set_eq_of_eq GroupDesc.physBytes st.groups gPos hgPos gw rfl] at h31

end VerifiedLibraries.Mallocng.Pure

end
