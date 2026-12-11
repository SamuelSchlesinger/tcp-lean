/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeUnlinkPure

/-!
# Pure Mmap Group-Erasure Transition (`NontrivialFreeErasePure`)

Proves `unlinkAndEraseMmapGroup_inv`: unlinks `g = st.groups[gPos]` from `activeRings[g.sc]`
(if present) and erases `g` (`0 < g.mapPages`) from `st.groups`, re-establishing
`MallocngStateInv` and freeing `g.metaAddr` and `g.mapPages * 4096` physical bytes.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.Mallocng.Pure

private theorem getElem_of_eq {α : Type} {l1 l2 : List α} (h : l1 = l2)
    {i : Nat} {h1 : i < l1.length} {h2 : i < l2.length} :
    l1[i]'h1 = l2[i]'h2 := by
  subst h; rfl

def unlinkAndEraseMmapGroupState (st : MallocngState) (gPos : Nat)
    (optRIdx : Option Nat) (usage' : List (BitVec 64)) : MallocngState :=
  match st.groups[gPos]? with
  | none => st
  | some g =>
      match optRIdx with
      | none =>
          { st with
            usageByClass := usage'
            groups := eraseAt st.groups gPos }
      | some rIdx =>
          let ring := st.activeRings.getD g.sc []
          let rest := eraseAt ring rIdx
          let restAddrs := rest.map fun gid =>
            match st.groups.find? (fun x => x.groupId == gid) with
            | some x => x.metaAddr | none => 0#64
          { st with
            usageByClass := usage'
            groups := (eraseAt st.groups gPos).map (dequeueGroupMap g.groupId restAddrs rest)
            activeRings := st.activeRings.set g.sc rest }

theorem unlinkAndEraseMmapGroup_inv {st : MallocngState} {gPos idx : Nat}
    (hvac : VacatedSlotState st gPos idx)
    (hall : (1#32 <<< idx) +
      ((st.groups[gPos]'hvac.1).freedMask ||| (st.groups[gPos]'hvac.1).availMask) =
      fullSlotMask32 (st.groups[gPos]'hvac.1).lastIdx)
    (hmap : 0 < (st.groups[gPos]'hvac.1).mapPages)
    {optRIdx : Option Nat}
    (hopt : match optRIdx with
      | none => (st.groups[gPos]'hvac.1).sc = MMAP_SC ∨
          ∀ (hsc : (st.groups[gPos]'hvac.1).sc < st.activeRings.length),
            (st.groups[gPos]'hvac.1).groupId ∉ st.activeRings[(st.groups[gPos]'hvac.1).sc]'hsc
      | some rIdx =>
          (st.groups[gPos]'hvac.1).sc < 48 ∧
          ∃ (hsc : (st.groups[gPos]'hvac.1).sc < st.activeRings.length)
            (hrIdx : rIdx < (st.activeRings[(st.groups[gPos]'hvac.1).sc]'hsc).length),
            (st.activeRings[(st.groups[gPos]'hvac.1).sc]'hsc)[rIdx]'hrIdx =
              (st.groups[gPos]'hvac.1).groupId)
    {usage' : List (BitVec 64)} (husage_len : usage'.length = 48) :
    let g := st.groups[gPos]'hvac.1
    let st' := unlinkAndEraseMmapGroupState st gPos optRIdx usage'
    MallocngStateInv st' ∧
    st'.allocTable = st.allocTable ∧
    st'.metaAreas = st.metaAreas ∧
    st'.freeMetaRing = st.freeMetaRing ∧
    g.metaAddr ∉ st'.freeMetaRing ∧
    g.metaAddr ∉ st'.groups.map GroupDesc.metaAddr ∧
    (∃ ma ∈ st'.metaAreas, ∃ k < ma.carvedSlots,
      g.metaAddr = ma.base + BitVec.ofNat 64 (24 + 40 * k)) ∧
    g.metaAddr ≠ 0#64 ∧
    (st'.groups.map GroupDesc.physBytes).sum + g.mapPages * 4096 =
      (st.groups.map GroupDesc.physBytes).sum := by
  have hnd_all_st : (st.groups.flatMap userAllocIds).Nodup := vacated_flatMap_nodup hvac
  obtain ⟨_, _, hhit_none, hno_child⟩ := vacated_all_slots_free hvac hall
  obtain ⟨hgPos, hidx, hdr3, req, off, hsl_free, hinv_w⟩ := hvac
  obtain ⟨_, _, _, hinit1, _, _, _, _, _, _, _, _⟩ :=
    VacatedSlotState.groupWf_wit ⟨hgPos, hidx, hdr3, req, off, hsl_free, hinv_w⟩
  let g := st.groups[gPos]'hgPos
  let gw : GroupDesc := { g with slots := g.slots.set idx (.userAlloc st.nextAllocId req off) }
  have hwd : withDummyUserAlloc st gPos idx req off =
      { st with nextAllocId := st.nextAllocId + 1, groups := st.groups.set gPos gw } := by
    unfold withDummyUserAlloc; simp [List.getElem?_eq_getElem hgPos, gw, g]
  rw [hwd] at hinv_w
  obtain ⟨h1, h2, h3, h4, _, h6, h7, h8, _, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, ⟨h30a, h30b⟩, h31, h32⟩ := hinv_w
  dsimp only at h1 h2 h3 h4 h6 h7 h8 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30a h30b h31 h32
  have hgid_nd : (st.groups.map GroupDesc.groupId).Nodup := by
    rwa [map_set_eq_of_eq GroupDesc.groupId st.groups gPos hgPos gw rfl] at h24
  have hmeta_nd : (st.groups.map GroupDesc.metaAddr).Nodup := by
    rwa [map_set_eq_of_eq GroupDesc.metaAddr st.groups gPos hgPos gw rfl] at h25
  have hgw_mem : gw ∈ st.groups.set gPos gw :=
    List.mem_of_getElem (i := gPos) (h := by simp [hgPos]) (by simp)
  have hgw_wf := h27 gw hgw_mem
  have hg_notin_fmr : g.metaAddr ∉ st.freeMetaRing := by
    intro hmem
    have hnot := h26 g.metaAddr hmem
    rw [map_set_eq_of_eq GroupDesc.metaAddr st.groups gPos hgPos gw rfl] at hnot
    exact hnot (List.mem_map_of_mem (List.getElem_mem hgPos))
  obtain ⟨herase_mem_gid, herase_get_gid⟩ := mem_eraseAt_of_nodup_map hgid_nd hgPos
  obtain ⟨herase_mem_ma, _⟩ := mem_eraseAt_of_nodup_map hmeta_nd hgPos
  let upd : GroupDesc → GroupDesc :=
    match optRIdx with
    | none => id
    | some rIdx =>
        let ring := st.activeRings.getD g.sc []
        let rest := eraseAt ring rIdx
        let restAddrs := rest.map fun gid =>
          match st.groups.find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64
        dequeueGroupMap g.groupId restAddrs rest
  let activeRings' : List (List Nat) :=
    match optRIdx with
    | none => st.activeRings
    | some rIdx => st.activeRings.set g.sc (eraseAt (st.activeRings.getD g.sc []) rIdx)
  have hst'_eq : unlinkAndEraseMmapGroupState st gPos optRIdx usage' =
      { st with usageByClass := usage', groups := (eraseAt st.groups gPos).map upd, activeRings := activeRings' } := by
    unfold unlinkAndEraseMmapGroupState
    rw [List.getElem?_eq_getElem hgPos]
    cases optRIdx <;> simp [upd, activeRings', g]
  rw [hst'_eq]
  let st' : MallocngState :=
    { st with usageByClass := usage', groups := (eraseAt st.groups gPos).map upd, activeRings := activeRings' }
  have hcore : ∀ x,
      (upd x).groupId = x.groupId ∧ (upd x).metaAddr = x.metaAddr ∧
      (upd x).groupAddr = x.groupAddr ∧ (upd x).availMask = x.availMask ∧
      (upd x).freedMask = x.freedMask ∧ (upd x).lastIdx = x.lastIdx ∧
      (upd x).freeable = x.freeable ∧ (upd x).sc = x.sc ∧
      (upd x).mapPages = x.mapPages ∧ (upd x).activeIdx = x.activeIdx ∧
      (upd x).parentSlot = x.parentSlot ∧ (upd x).nestedBytes = x.nestedBytes ∧
      (upd x).nestingDepth = x.nestingDepth ∧ (upd x).slots = x.slots := by
    intro x
    cases optRIdx with
    | none => simp [upd]
    | some rIdx =>
      dsimp only [upd, dequeueGroupMap]
      split
      · simp
      · split <;> simp
  have hm_gid : st'.groups.map GroupDesc.groupId = eraseAt (st.groups.map GroupDesc.groupId) gPos := by
    dsimp only [st']
    rw [List.map_map, ← eraseAt_map]
    apply List.map_congr_left; intro x _; exact (hcore x).1
  have hm_meta : st'.groups.map GroupDesc.metaAddr = eraseAt (st.groups.map GroupDesc.metaAddr) gPos := by
    dsimp only [st']
    rw [List.map_map, ← eraseAt_map]
    apply List.map_congr_left; intro x _; exact (hcore x).2.1
  have hm_phys : st'.groups.map GroupDesc.physBytes = eraseAt (st.groups.map GroupDesc.physBytes) gPos := by
    dsimp only [st']
    rw [List.map_map, ← eraseAt_map]
    apply List.map_congr_left; intro x _; simp [GroupDesc.physBytes, (hcore x).2.2.2.2.2.2.2.2.1]
  have hm_ua : st'.groups.flatMap userAllocIds = (eraseAt st.groups gPos).flatMap userAllocIds := by
    dsimp only [st']
    rw [List.flatMap_map]
    congr 1; funext x; simp [userAllocIds, (hcore x).2.2.2.2.2.2.2.2.2.2.2.2.2]
  have hm_phys_sum : (st'.groups.map GroupDesc.physBytes).sum + g.mapPages * 4096 =
      (st.groups.map GroupDesc.physBytes).sum := by
    rw [hm_phys, ← eraseAt_map]
    exact eraseAt_sum GroupDesc.physBytes hgPos
  have hphys_w_eq : ((st.groups.set gPos gw).map GroupDesc.physBytes).sum =
      (st.groups.map GroupDesc.physBytes).sum := by
    rw [map_set_eq_of_eq GroupDesc.physBytes st.groups gPos hgPos gw rfl]
  have hm_tab : st'.allocTable = st.allocTable := by
    funext aid
    unfold MallocngState.allocTable
    dsimp only [st']
    have hhit_eq : ∀ x, groupAllocHit (upd x) aid = groupAllocHit x aid := by
      intro x
      obtain ⟨c1, _, c3, _, _, c6, _, c8, c9, _, _, _, _, c14⟩ := hcore x
      unfold groupAllocHit GroupDesc.slotAddr GroupDesc.stride
      rw [c1, c3, c6, c8, c9, c14]
    have hfs : ((eraseAt st.groups gPos).map upd).findSome? (fun x => groupAllocHit x aid) =
        (eraseAt st.groups gPos).findSome? (fun x => groupAllocHit x aid) := by
      rw [List.findSome?_map]
      have hf : ((fun x => groupAllocHit x aid) ∘ upd) = (fun x => groupAllocHit x aid) := by
        funext x; exact hhit_eq x
      rw [hf]
    rw [hfs, findSome_eraseAt_eq _ st.groups gPos hgPos (hhit_none aid)]
  have hg_notin_ma' : g.metaAddr ∉ st'.groups.map GroupDesc.metaAddr := by
    rw [hm_meta, ← eraseAt_map]
    intro hm
    obtain ⟨y, hy, heq⟩ := List.mem_map.mp hm
    exact (herase_mem_ma y hy).2 heq
  have h9' : st'.initDone = 0 →
      st'.freeMetaRing = [] ∧ st'.availMetaCount = 0 ∧ st'.availMetaAreas = 0 ∧
      st'.metaAllocShift = 0 ∧ st'.metaAreas = [] ∧ st'.groups = [] ∧
      st'.activeRings = List.replicate 48 [] := by
    intro h0; change st.initDone = 0 at h0; rw [hinit1] at h0; cases h0
  have har_len : st'.activeRings.length = 48 := by
    cases optRIdx <;> simp [st', activeRings', h8]
  have hphys_bound : 4096 * st'.metaAreas.length +
      (st'.groups.map GroupDesc.physBytes).sum ≤ MAX_HEAP_PHYS_INIT := by
    have hsum_eq := hm_phys_sum
    dsimp only [st'] at hsum_eq ⊢
    rw [hphys_w_eq] at h31
    omega
  have hgeom_w : ∀ gx ∈ st'.groups, ∃ gw0 ∈ st.groups.set gPos gw,
      gx.sc = gw0.sc ∧ gx.activeIdx = gw0.activeIdx ∧ gx.lastIdx = gw0.lastIdx ∧
      gx.mapPages = gw0.mapPages ∧ gx.stride = gw0.stride := by
    intro gx hgx
    obtain ⟨x0, hx0_er, rfl⟩ := List.mem_map.mp hgx
    obtain ⟨hx0_mem, hx0_ne_id⟩ := herase_mem_gid x0 hx0_er
    obtain ⟨k, hk0, rfl⟩ := List.getElem_of_mem hx0_mem
    have hk_ne : k ≠ gPos := fun h => by subst h; exact hx0_ne_id rfl
    have hmem_w : st.groups[k]'hk0 ∈ st.groups.set gPos gw :=
      List.mem_of_getElem (i := k) (h := by simp [hk0]) (by simp [List.getElem_set_ne (Ne.symm hk_ne)])
    obtain ⟨_, _, _, _, _, c6, _, c8, c9, c10, _, _, _, _⟩ := hcore (st.groups[k]'hk0)
    have hstr : (upd (st.groups[k]'hk0)).stride = (st.groups[k]'hk0).stride := by
      simp [GroupDesc.stride, c6, c8, c9]
    exact ⟨st.groups[k]'hk0, hmem_w, c8, c10, c6, c9, hstr⟩
  refine ⟨⟨h1, h2, h3, h4, husage_len, h6, h7, har_len, h9', h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, h22, h23,
    by rw [hm_gid]; exact eraseAt_nodup hgid_nd gPos,
    by rw [hm_meta]; exact eraseAt_nodup hmeta_nd gPos,
    fun m hm => by
      rw [hm_meta]
      have h := h26 m hm
      rw [map_set_eq_of_eq GroupDesc.metaAddr st.groups gPos hgPos gw rfl] at h
      exact fun hin => h ((eraseAt_sublist _ gPos).subset hin),
    ?_, ?_, ?_, ⟨by rw [hm_ua]; exact hnd_all_st.sublist (flatMap_eraseAt_sublist _ _ _), ?_⟩,
    hphys_bound,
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
    hm_tab, rfl, rfl, hg_notin_fmr, hg_notin_ma', hgw_wf.2.2.1, hgw_wf.2.1, hm_phys_sum⟩
  · intro gx hgx
    obtain ⟨x0, hx0_er, rfl⟩ := List.mem_map.mp hgx
    obtain ⟨hx0_mem, hx0_ne_id⟩ := herase_mem_gid x0 hx0_er
    obtain ⟨k, hk0, rfl⟩ := List.getElem_of_mem hx0_mem
    have hk_ne : k ≠ gPos := fun h => by subst h; exact hx0_ne_id rfl
    have hmem_w : st.groups[k]'hk0 ∈ st.groups.set gPos gw :=
      List.mem_of_getElem (i := k) (h := by simp [hk0]) (by simp [List.getElem_set_ne (Ne.symm hk_ne)])
    have hwf0 := h27 _ hmem_w
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := hcore (st.groups[k]'hk0)
    have hstride_eq : (upd (st.groups[k]'hk0)).stride = (st.groups[k]'hk0).stride := by
      simp [GroupDesc.stride, c6, c8, c9]
    have hslotAddr_eq : ∀ j, (upd (st.groups[k]'hk0)).slotAddr j = (st.groups[k]'hk0).slotAddr j := by
      intro j; simp [GroupDesc.slotAddr, c3, hstride_eq]
    unfold GroupWf at hwf0 ⊢
    dsimp only [st'] at hwf0 ⊢
    rw [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, hstride_eq]
    obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17,
      w18, w19, w20, w21, w22, w23, w24⟩ := hwf0
    refine ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17,
      w18, w19, w20, w21, w22, ?_, ?_⟩
    · intro hsc_x hact_x g2 hg2 hsc2 hact2
      obtain ⟨y0, hy0_er, rfl⟩ := List.mem_map.mp hg2
      obtain ⟨hy0_mem, hy0_ne_id⟩ := herase_mem_gid y0 hy0_er
      obtain ⟨m, hm0, rfl⟩ := List.getElem_of_mem hy0_mem
      have hm_ne : m ≠ gPos := fun h => by subst h; exact hy0_ne_id rfl
      have hmy_w : st.groups[m]'hm0 ∈ st.groups.set gPos gw :=
        List.mem_of_getElem (i := m) (h := by simp [hm0]) (by simp [List.getElem_set_ne (Ne.symm hm_ne)])
      rw [(hcore _).2.2.2.2.2.2.2.1] at hsc2
      rw [(hcore _).2.2.2.2.2.2.2.2.2.1, (hcore _).2.2.2.2.2.1] at hact2
      rw [(hcore _).1]
      exact w23 hsc_x hact_x _ hmy_w hsc2 hact2
    · intro j hj
      have hj0 : j < (st.groups[k]'hk0).slots.length := c14 ▸ hj
      have hsj := w24 j hj0
      cases hsl_eq : (st.groups[k]'hk0).slots[j]'hj0 with
      | free h3 => rw [hsl_eq] at hsj; exact hsj
      | userAlloc aid r' o' =>
        rw [hsl_eq] at hsj
        obtain ⟨hb, haid1, ho, hr, hm1, hm2⟩ := hsj
        have haid_lt := vacated_other_aid_lt hgPos hidx h30a hk0 hj0
          (fun _ _ _ h => by rw [hsl_free] at h; cases h) hsl_eq haid1
        exact ⟨hb, haid_lt, ho, hr, hm1, hm2⟩
      | nestedGroup cgid preq poff =>
        rw [hsl_eq] at hsj
        obtain ⟨hb, hsc_k, ho, hr, cg, hcg_mem, cg1, cg2, cg3, cg4, cg5, cg6, cg7⟩ := hsj
        obtain ⟨m, hm_w, rfl⟩ := List.getElem_of_mem hcg_mem
        have hm0 : m < st.groups.length := by simpa using hm_w
        have hm_ne : m ≠ gPos := by
          intro hmg; subst hmg
          simp only [List.getElem_set_self, gw, g] at cg3
          omega
        simp only [List.getElem_set_ne (Ne.symm hm_ne)] at cg1 cg2 cg3 cg4 cg5 cg6 cg7
        have hcg_er : st.groups[m]'hm0 ∈ eraseAt st.groups gPos := herase_get_gid m hm0 hm_ne
        obtain ⟨d1, _, d3, _, _, _, _, d8, d9, _, d11, d12, d13, _⟩ := hcore (st.groups[m]'hm0)
        refine ⟨hb, hsc_k, ho, hr, upd (st.groups[m]'hm0), List.mem_map_of_mem hcg_er,
          d1.trans cg1, d8.symm ▸ cg2, d9.trans cg3, d11.trans cg4, d13.trans cg5, ?_, cg7.trans d12.symm⟩
        rw [d3, hslotAddr_eq j]
        exact cg6
  · intro gx hgx pid pidx hp
    obtain ⟨x0, hx0_er, rfl⟩ := List.mem_map.mp hgx
    obtain ⟨hx0_mem, hx0_ne_id⟩ := herase_mem_gid x0 hx0_er
    obtain ⟨k, hk0, rfl⟩ := List.getElem_of_mem hx0_mem
    have hk_ne : k ≠ gPos := fun h => by subst h; exact hx0_ne_id rfl
    have hmem_w : st.groups[k]'hk0 ∈ st.groups.set gPos gw :=
      List.mem_of_getElem (i := k) (h := by simp [hk0]) (by simp [List.getElem_set_ne (Ne.symm hk_ne)])
    rw [(hcore _).2.2.2.2.2.2.2.2.2.2.1] at hp
    obtain ⟨pg, hpg_w, hpg_id, hpidx_lt, preq, poff, hpg_sl⟩ := h28 _ hmem_w pid pidx hp
    obtain ⟨m, hm_w, rfl⟩ := List.getElem_of_mem hpg_w
    have hm0 : m < st.groups.length := by simpa using hm_w
    have hm_ne : m ≠ gPos := by
      intro hmg; subst hmg
      simp only [List.getElem_set_self, gw, g] at hpg_id
      subst hpg_id
      exact hno_child (st.groups[k]'hk0) (List.getElem_mem hk0) pidx hp
    simp only [List.getElem_set_ne (Ne.symm hm_ne)] at hpg_id hpidx_lt hpg_sl
    have hpg_er : st.groups[m]'hm0 ∈ eraseAt st.groups gPos := herase_get_gid m hm0 hm_ne
    have hc_sl := (hcore (st.groups[m]'hm0)).2.2.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨upd (st.groups[m]'hm0), List.mem_map_of_mem hpg_er, (hcore _).1.trans hpg_id,
      hc_sl.symm ▸ hpidx_lt, preq, poff, ?_⟩
    rw [getElem_of_eq hc_sl, (hcore (st.groups[k]'hk0)).1]
    exact hpg_sl
  · intro sc' hsc'
    have hsc'_0 : sc' < st.activeRings.length := by rw [har_len] at hsc'; omega
    have hfind_st' : ∀ gid0, gid0 ≠ g.groupId →
        (match (st'.groups).find? (fun x => x.groupId == gid0) with | some x => x.metaAddr | none => 0#64) =
        (match st.groups.find? (fun x => x.groupId == gid0) with | some x => x.metaAddr | none => 0#64) := by
      intro gid0 hne
      exact (find_map_upd_metaAddr (eraseAt st.groups gPos) upd
        (fun x => ⟨(hcore x).1, (hcore x).2.1⟩) gid0).trans
        (find_eraseAt_metaAddr st.groups gPos hgPos gid0 hne)
    cases optRIdx with
    | none =>
      dsimp only [st', activeRings', upd]
      simp only [List.map_id]
      obtain ⟨rn1, rn2, rn3, rn4⟩ := h29 sc' hsc'_0
      have hdisj_g : ∀ gid0 ∈ st.activeRings[sc']'hsc'_0, gid0 ≠ g.groupId := by
        intro gid0 hid heq
        subst heq
        obtain ⟨gx, hgx, e1, e2⟩ := rn2 g.groupId hid
        obtain ⟨m, hm_w, rfl⟩ := List.getElem_of_mem hgx
        have hm0 : m < st.groups.length := by simpa using hm_w
        have hmg : m = gPos := by
          by_cases h : m = gPos
          · exact h
          · exact nodup_map_getElem_eq hgid_nd hm0 hgPos
              (by simpa [List.getElem_set_ne (Ne.symm h)] using e1)
        subst hmg
        have hsc_eq : g.sc = sc' := by simpa [gw, g] using e2
        rcases hopt with h63 | hnotin
        · dsimp only [g] at hsc_eq; rw [h63, MMAP_SC] at hsc_eq; omega
        · subst hsc_eq; exact hnotin hsc'_0 hid
      refine ⟨rn1, ?_, ?_, ?_⟩
      · intro gid hgid
        obtain ⟨gx, hgx, e1, e2⟩ := rn2 gid hgid
        obtain ⟨m, hm_w, rfl⟩ := List.getElem_of_mem hgx
        have hm0 : m < st.groups.length := by simpa using hm_w
        have hmg : m ≠ gPos := fun h => by
          subst h; simp [gw, g] at e1; exact hdisj_g gid hgid e1.symm
        simp only [List.getElem_set_ne (Ne.symm hmg)] at e1 e2
        exact ⟨st.groups[m]'hm0, herase_get_gid m hm0 hmg, e1, e2⟩
      · intro gid hgid gx hgx hgid_eq
        obtain ⟨hx_mem, hx_ne⟩ := herase_mem_gid gx hgx
        obtain ⟨k, hk0, rfl⟩ := List.getElem_of_mem hx_mem
        have hk_ne : k ≠ gPos := fun h => by subst h; exact hx_ne rfl
        have hmem_w : st.groups[k]'hk0 ∈ st.groups.set gPos gw :=
          List.mem_of_getElem (i := k) (h := by simp [hk0]) (by simp [List.getElem_set_ne (Ne.symm hk_ne)])
        exact rn3 gid hgid _ hmem_w hgid_eq
      · intro i hi gx hgx hgid_eq
        obtain ⟨hx_mem, hx_ne⟩ := herase_mem_gid gx hgx
        obtain ⟨k, hk0, rfl⟩ := List.getElem_of_mem hx_mem
        have hk_ne : k ≠ gPos := fun h => by subst h; exact hx_ne rfl
        have hmem_w : st.groups[k]'hk0 ∈ st.groups.set gPos gw :=
          List.mem_of_getElem (i := k) (h := by simp [hk0]) (by simp [List.getElem_set_ne (Ne.symm hk_ne)])
        have hmap_eq : (st.activeRings[sc']'hsc'_0).map (fun gid =>
            match (eraseAt st.groups gPos).find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64) =
            (st.activeRings[sc']'hsc'_0).map (fun gid =>
            match (st.groups.set gPos gw).find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64) := by
          apply List.map_congr_left; intro gid0 hid
          exact (find_eraseAt_metaAddr st.groups gPos hgPos gid0 (hdisj_g gid0 hid)).trans
            (find_set_metaAddr_pub st.groups gPos hgPos gw rfl rfl gid0).symm
        change (st.groups[k]'hk0).prevMeta =
            ringPrev ((st.activeRings[sc']'hsc'_0).map (fun gid =>
              match (eraseAt st.groups gPos).find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64)) i ∧
          (st.groups[k]'hk0).nextMeta =
            ringNext ((st.activeRings[sc']'hsc'_0).map (fun gid =>
              match (eraseAt st.groups gPos).find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64)) i
        rw [hmap_eq]
        exact rn4 i hi _ hmem_w hgid_eq
    | some rIdx =>
      obtain ⟨hsc48, hsc_g, hrIdx, hring_r⟩ := hopt
      let ring := st.activeRings[g.sc]'hsc_g
      let rest := eraseAt ring rIdx
      let restAddrs := rest.map fun gid =>
        match st.groups.find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64
      have hgetD_ring : st.activeRings.getD g.sc [] = ring := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsc_g]; rfl
      obtain ⟨rn1_g, rn2_g, rn3_g, _⟩ := h29 g.sc hsc_g
      have hr_nd_id : (ring.map (fun x => x)).Nodup := by simpa using rn1_g
      obtain ⟨hrest_mem, hrest_get⟩ := mem_eraseAt_of_nodup_map hr_nd_id hrIdx
      by_cases hsc_eq : sc' = g.sc
      · subst hsc_eq
        dsimp only [st', activeRings']
        simp only [List.getElem_set_self, hgetD_ring]
        have hrest_nd : rest.Nodup := eraseAt_nodup rn1_g rIdx
        refine ⟨hrest_nd, ?_, ?_, ?_⟩
        · intro gid hgid
          obtain ⟨hgid_in, hgid_ne0⟩ := hrest_mem gid hgid
          have hgid_ne : gid ≠ g.groupId := by
            dsimp only [ring, g] at hgid_ne0 ⊢; rwa [hring_r] at hgid_ne0
          obtain ⟨gx, hgx, e1, e2⟩ := rn2_g gid hgid_in
          obtain ⟨m, hm_w, rfl⟩ := List.getElem_of_mem hgx
          have hm0 : m < st.groups.length := by simpa using hm_w
          have hmg : m ≠ gPos := fun h => by subst h; simp [gw, g] at e1; exact hgid_ne e1.symm
          simp only [List.getElem_set_ne (Ne.symm hmg)] at e1 e2
          exact ⟨upd (st.groups[m]'hm0), List.mem_map_of_mem (herase_get_gid m hm0 hmg),
            (hcore _).1.trans e1, (hcore _).2.2.2.2.2.2.2.1.trans e2⟩
        · intro gid hgid gx hgx hgid_eq
          obtain ⟨x0, hx0_er, rfl⟩ := List.mem_map.mp hgx
          obtain ⟨hx0_mem, hx0_ne⟩ := herase_mem_gid x0 hx0_er
          obtain ⟨k, hk0, rfl⟩ := List.getElem_of_mem hx0_mem
          have hk_ne : k ≠ gPos := fun h => by subst h; exact hx0_ne rfl
          have hmem_w : st.groups[k]'hk0 ∈ st.groups.set gPos gw :=
            List.mem_of_getElem (i := k) (h := by simp [hk0]) (by simp [List.getElem_set_ne (Ne.symm hk_ne)])
          rw [(hcore _).1] at hgid_eq
          rw [(hcore _).2.2.2.1, (hcore _).2.2.2.2.1]
          exact rn3_g gid (drop_one_eraseAt_mem hgid) _ hmem_w hgid_eq
        · intro i hi gx hgx hgid_eq
          obtain ⟨x0, hx0_er, rfl⟩ := List.mem_map.mp hgx
          obtain ⟨hx0_mem, hx0_ne⟩ := herase_mem_gid x0 hx0_er
          obtain ⟨k, hk0, rfl⟩ := List.getElem_of_mem hx0_mem
          rw [(hcore _).1] at hgid_eq
          have hmap_eq : rest.map (fun gid =>
              match (st'.groups).find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64) =
              restAddrs := by
            apply List.map_congr_left; intro gid0 hid
            have hid_ne : gid0 ≠ g.groupId := by
              have h := (hrest_mem gid0 hid).2
              dsimp only [ring, g] at h ⊢; rwa [hring_r] at h
            exact hfind_st' gid0 hid_ne
          change (upd (st.groups[k]'hk0)).prevMeta =
              ringPrev (rest.map (fun gid =>
                match (st'.groups).find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64)) i ∧
            (upd (st.groups[k]'hk0)).nextMeta =
              ringNext (rest.map (fun gid =>
                match (st'.groups).find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64)) i
          rw [hmap_eq]
          have hidxOf : rest.idxOf? (st.groups[k]'hk0).groupId = some i := by
            rw [hgid_eq, List.idxOf?_eq_some_iff]
            refine ⟨hi, rfl, fun j hj heqj => ?_⟩
            have hnd_id : (rest.map (fun x => x)).Nodup := by simpa using hrest_nd
            have hji : j = i := nodup_map_getElem_eq hnd_id (Nat.lt_trans hj hi) hi (by simpa using heqj)
            omega
          dsimp only [upd, dequeueGroupMap]
          rw [hgetD_ring, beq_false_of_ne hx0_ne]
          simp [rest, restAddrs, hidxOf]
      · dsimp only [st', activeRings']
        simp only [List.getElem_set_ne (Ne.symm hsc_eq)]
        obtain ⟨rn1, rn2, rn3, rn4⟩ := h29 sc' hsc'_0
        have hdisj_sc' : ∀ gid0 ∈ st.activeRings[sc']'hsc'_0, gid0 ≠ g.groupId ∧ gid0 ∉ rest := by
          intro gid0 hid
          obtain ⟨gx, hgx, e1, e2⟩ := rn2 gid0 hid
          obtain ⟨m, hm_w, rfl⟩ := List.getElem_of_mem hgx
          have hm0 : m < st.groups.length := by simpa using hm_w
          have hm_sc : (st.groups[m]'hm0).sc = sc' ∧ (st.groups[m]'hm0).groupId = gid0 := by
            by_cases hmg : m = gPos
            · subst hmg; exact ⟨by simpa [gw, g] using e2, by simpa [gw, g] using e1⟩
            · exact ⟨by simpa [List.getElem_set_ne (Ne.symm hmg)] using e2,
                     by simpa [List.getElem_set_ne (Ne.symm hmg)] using e1⟩
          have hne_g : gid0 ≠ g.groupId := by
            intro heq; have hmg := nodup_map_getElem_eq hgid_nd hm0 hgPos (hm_sc.2.trans heq)
            subst hmg; exact hsc_eq hm_sc.1.symm
          refine ⟨hne_g, fun hin => ?_⟩
          obtain ⟨gy, hgy, f1, f2⟩ := rn2_g gid0 ((hrest_mem gid0 hin).1)
          obtain ⟨n, hn_w, rfl⟩ := List.getElem_of_mem hgy
          have hn0 : n < st.groups.length := by simpa using hn_w
          have hn_sc : (st.groups[n]'hn0).sc = g.sc ∧ (st.groups[n]'hn0).groupId = gid0 := by
            by_cases hng : n = gPos
            · subst hng; exact ⟨rfl, by simpa [gw, g] using f1⟩
            · exact ⟨by simpa [List.getElem_set_ne (Ne.symm hng)] using f2,
                     by simpa [List.getElem_set_ne (Ne.symm hng)] using f1⟩
          have hmn := nodup_map_getElem_eq hgid_nd hm0 hn0 (hm_sc.2.trans hn_sc.2.symm)
          subst hmn; exact hsc_eq (hm_sc.1.symm.trans hn_sc.1)
        refine ⟨rn1, ?_, ?_, ?_⟩
        · intro gid hgid
          obtain ⟨gx, hgx, e1, e2⟩ := rn2 gid hgid
          obtain ⟨m, hm_w, rfl⟩ := List.getElem_of_mem hgx
          have hm0 : m < st.groups.length := by simpa using hm_w
          have hmg : m ≠ gPos := fun h => by
            subst h; simp [gw, g] at e1; exact (hdisj_sc' gid hgid).1 e1.symm
          simp only [List.getElem_set_ne (Ne.symm hmg)] at e1 e2
          exact ⟨upd (st.groups[m]'hm0), List.mem_map_of_mem (herase_get_gid m hm0 hmg),
            (hcore _).1.trans e1, (hcore _).2.2.2.2.2.2.2.1.trans e2⟩
        · intro gid hgid gx hgx hgid_eq
          obtain ⟨x0, hx0_er, rfl⟩ := List.mem_map.mp hgx
          obtain ⟨hx0_mem, hx0_ne⟩ := herase_mem_gid x0 hx0_er
          obtain ⟨k, hk0, rfl⟩ := List.getElem_of_mem hx0_mem
          have hk_ne : k ≠ gPos := fun h => by subst h; exact hx0_ne rfl
          have hmem_w : st.groups[k]'hk0 ∈ st.groups.set gPos gw :=
            List.mem_of_getElem (i := k) (h := by simp [hk0]) (by simp [List.getElem_set_ne (Ne.symm hk_ne)])
          rw [(hcore _).1] at hgid_eq
          rw [(hcore _).2.2.2.1, (hcore _).2.2.2.2.1]
          exact rn3 gid hgid _ hmem_w hgid_eq
        · intro i hi gx hgx hgid_eq
          obtain ⟨x0, hx0_er, rfl⟩ := List.mem_map.mp hgx
          obtain ⟨hx0_mem, hx0_ne⟩ := herase_mem_gid x0 hx0_er
          obtain ⟨k, hk0, rfl⟩ := List.getElem_of_mem hx0_mem
          have hk_ne : k ≠ gPos := fun h => by subst h; exact hx0_ne rfl
          rw [(hcore _).1] at hgid_eq
          obtain ⟨hne_g, hnot_r⟩ := hdisj_sc' (st.groups[k]'hk0).groupId (hgid_eq ▸ List.getElem_mem hi)
          have hidx_none : rest.idxOf? (st.groups[k]'hk0).groupId = none :=
            List.idxOf?_eq_none_iff.mpr hnot_r
          have hupd_id : upd (st.groups[k]'hk0) = st.groups[k]'hk0 := by
            dsimp only [upd, dequeueGroupMap]
            rw [hgetD_ring, beq_false_of_ne hne_g]
            change (match rest.idxOf? (st.groups[k]'hk0).groupId with
              | some j => _ | none => st.groups[k]'hk0) = st.groups[k]'hk0
            rw [hidx_none]
          rw [hupd_id]
          have hmap_eq : (st.activeRings[sc']'hsc'_0).map (fun gid =>
              match ((eraseAt st.groups gPos).map upd).find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64) =
              (st.activeRings[sc']'hsc'_0).map (fun gid =>
              match (st.groups.set gPos gw).find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64) := by
            apply List.map_congr_left; intro gid0 hid
            exact (hfind_st' gid0 (hdisj_sc' gid0 hid).1).trans
              (find_set_metaAddr_pub st.groups gPos hgPos gw rfl rfl gid0).symm
          change (st.groups[k]'hk0).prevMeta =
              ringPrev ((st.activeRings[sc']'hsc'_0).map (fun gid =>
                match ((eraseAt st.groups gPos).map upd).find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64)) i ∧
            (st.groups[k]'hk0).nextMeta =
              ringNext ((st.activeRings[sc']'hsc'_0).map (fun gid =>
                match ((eraseAt st.groups gPos).map upd).find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64)) i
          rw [hmap_eq]
          have hmem_w : st.groups[k]'hk0 ∈ st.groups.set gPos gw :=
            List.mem_of_getElem (i := k) (h := by simp [hk0]) (by simp [List.getElem_set_ne (Ne.symm hk_ne)])
          exact rn4 i hi _ hmem_w hgid_eq
  · intro gx hgx hcond
    obtain ⟨x0, hx0_er, rfl⟩ := List.mem_map.mp hgx
    obtain ⟨hx0_mem, hx0_ne⟩ := herase_mem_gid x0 hx0_er
    obtain ⟨k, hk0, rfl⟩ := List.getElem_of_mem hx0_mem
    have hk_ne : k ≠ gPos := fun h => by subst h; exact hx0_ne rfl
    have hmem_w : st.groups[k]'hk0 ∈ st.groups.set gPos gw :=
      List.mem_of_getElem (i := k) (h := by simp [hk0]) (by simp [List.getElem_set_ne (Ne.symm hk_ne)])
    rw [(hcore _).1, (hcore _).2.2.2.2.2.2.2.1] at hcond
    rw [(hcore _).2.2.2.1, (hcore _).2.2.2.2.1, (hcore _).2.2.2.2.2.2.2.1]
    cases optRIdx with
    | none =>
      exact h30b _ hmem_w hcond
    | some rIdx =>
      obtain ⟨hsc48, hsc_g, hrIdx, hring_r⟩ := hopt
      let ring := st.activeRings[g.sc]'hsc_g
      let rest := eraseAt ring rIdx
      have hgetD_ring : st.activeRings.getD g.sc [] = ring := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsc_g]; rfl
      obtain ⟨rn1_g, rn2_g, _, _⟩ := h29 g.sc hsc_g
      have hr_nd_id : (ring.map (fun x => x)).Nodup := by simpa using rn1_g
      obtain ⟨hrest_mem, hrest_get⟩ := mem_eraseAt_of_nodup_map hr_nd_id hrIdx
      have hcond0 : (st.groups[k]'hk0).sc ≥ 48 ∨
          ∀ (hsc0 : (st.groups[k]'hk0).sc < st.activeRings.length),
            (st.groups[k]'hk0).groupId ∉ st.activeRings[(st.groups[k]'hk0).sc]'hsc0 := by
        rcases hcond with hge | hnotin
        · exact Or.inl hge
        · right; intro hsc0 hin0
          have hsc'_lt : (st.groups[k]'hk0).sc < st'.activeRings.length := by
            dsimp only [st', activeRings']; simp [hsc0]
          by_cases hsc_eq : (st.groups[k]'hk0).sc = g.sc
          · obtain ⟨r, hr, hget_r⟩ := List.getElem_of_mem hin0
            have hr_g : r < ring.length := by simpa [ring, hsc_eq] using hr
            have hring_eq : ring = st.activeRings[(st.groups[k]'hk0).sc]'hsc0 := by
              have haux : ∀ (a b : Nat) (he : a = b) (ha : a < st.activeRings.length)
                  (hb : b < st.activeRings.length), st.activeRings[a]'ha = st.activeRings[b]'hb := by
                intro _ _ he _ _; subst he; rfl
              exact haux g.sc (st.groups[k]'hk0).sc hsc_eq.symm hsc_g hsc0
            have hget_g : ring[r]'hr_g = (st.groups[k]'hk0).groupId :=
              (getElem_of_eq hring_eq (h1 := hr_g) (h2 := hr)).trans hget_r
            have hr_ne : r ≠ rIdx := fun h => by
              subst h; exact hx0_ne (hget_g.symm.trans hring_r)
            have hin_rest : (st.groups[k]'hk0).groupId ∈ rest :=
              hget_g ▸ hrest_get r hr_g hr_ne
            have hnot_st' := hnotin hsc'_lt
            dsimp only [st', activeRings'] at hnot_st'
            simp only [hsc_eq, List.getElem_set_self, hgetD_ring] at hnot_st'
            exact hnot_st' hin_rest
          · have hnot_st' := hnotin hsc'_lt
            dsimp only [st', activeRings'] at hnot_st'
            simp only [List.getElem_set_ne (Ne.symm hsc_eq)] at hnot_st'
            exact hnot_st' hin0
      have hnot_rest : (st.groups[k]'hk0).groupId ∉ rest := by
        intro hin_r
        obtain ⟨hin_ring, _⟩ := hrest_mem _ hin_r
        obtain ⟨gy, hgy, f1, f2⟩ := rn2_g _ hin_ring
        obtain ⟨n, hn_w, rfl⟩ := List.getElem_of_mem hgy
        have hn0 : n < st.groups.length := by simpa using hn_w
        have hn_sc : (st.groups[n]'hn0).sc = g.sc ∧ (st.groups[n]'hn0).groupId = (st.groups[k]'hk0).groupId := by
          by_cases hng : n = gPos
          · subst hng; exact ⟨rfl, by simpa [gw, g] using f1⟩
          · exact ⟨by simpa [List.getElem_set_ne (Ne.symm hng)] using f2,
                   by simpa [List.getElem_set_ne (Ne.symm hng)] using f1⟩
        have hnk : n = k := nodup_map_getElem_eq hgid_nd hn0 hk0 hn_sc.2
        subst hnk
        rcases hcond0 with hge | hnotin0
        · dsimp only [g] at hn_sc; omega
        · exact hnotin0 (hn_sc.1.symm ▸ hsc_g) (by simpa [hn_sc.1] using hin_ring)
      have hidx_none : rest.idxOf? (st.groups[k]'hk0).groupId = none :=
        List.idxOf?_eq_none_iff.mpr hnot_rest
      have hupd_id : upd (st.groups[k]'hk0) = st.groups[k]'hk0 := by
        dsimp only [upd, dequeueGroupMap]
        rw [hgetD_ring, beq_false_of_ne hx0_ne]
        change (match rest.idxOf? (st.groups[k]'hk0).groupId with
          | some j => _ | none => st.groups[k]'hk0) = st.groups[k]'hk0
        rw [hidx_none]
      rw [hupd_id]
      exact h30b _ hmem_w hcond0

end VerifiedLibraries.Mallocng.Pure

end
