/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeNestedGroupsPure

/-!
# Pure Nested-Group Ring Unlink & Erasure (`NontrivialFreeNestedErasePure`)

Proves `unlinkAndEraseNestedGroup_inv`: when all slots of a nested group `g` (`g.mapPages = 0`)
are free, splicing `g` out of `activeRings[g.sc]`, erasing `g` from `st.groups`, and marking its
unique parent slot `(pPos, pidx)` as `.free (some phdr3)` yields a state `st'` satisfying
`VacatedSlotState st' pPos' pidx` (`pPos' := if pPos < gPos then pPos else pPos - 1`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.Mallocng.Pure

private theorem getElem_of_eq {α : Type} {l1 l2 : List α} (h : l1 = l2)
    {i : Nat} {h1 : i < l1.length} {h2 : i < l2.length} :
    l1[i]'h1 = l2[i]'h2 := by
  subst h; rfl

theorem unlinkAndEraseNestedGroup_inv {st : MallocngState} {gPos idx : Nat}
    (hvac : VacatedSlotState st gPos idx)
    (hall : (1#32 <<< idx) +
      ((st.groups[gPos]'hvac.1).freedMask ||| (st.groups[gPos]'hvac.1).availMask) =
      fullSlotMask32 (st.groups[gPos]'hvac.1).lastIdx)
    (hmap0 : (st.groups[gPos]'hvac.1).mapPages = 0)
    {pPos pidx : Nat} {hpPos : pPos < st.groups.length}
    (_hp_ne_g : pPos ≠ gPos)
    (hps : (st.groups[gPos]'hvac.1).parentSlot = some ((st.groups[pPos]'hpPos).groupId, pidx))
    (phdr3 : BitVec 8 × BitVec 16)
    {optRIdx : Option Nat}
    (hopt : match optRIdx with
      | none => ∀ (hsc : (st.groups[gPos]'hvac.1).sc < st.activeRings.length),
          (st.groups[gPos]'hvac.1).groupId ∉ st.activeRings[(st.groups[gPos]'hvac.1).sc]'hsc
      | some rIdx =>
          (st.groups[gPos]'hvac.1).sc < 48 ∧
          ∃ (hsc : (st.groups[gPos]'hvac.1).sc < st.activeRings.length)
            (hrIdx : rIdx < (st.activeRings[(st.groups[gPos]'hvac.1).sc]'hsc).length),
            (st.activeRings[(st.groups[gPos]'hvac.1).sc]'hsc)[rIdx]'hrIdx =
              (st.groups[gPos]'hvac.1).groupId)
    {usage' : List (BitVec 64)} (husage_len : usage'.length = 48) :
    let g := st.groups[gPos]'hvac.1
    let pPos' := if pPos < gPos then pPos else pPos - 1
    let st' := unlinkAndEraseNestedGroupState st gPos pPos pidx phdr3 optRIdx usage'
    VacatedSlotState st' pPos' pidx ∧
    (∃ (hp' : pPos' < st'.groups.length),
      (st'.groups[pPos']'hp').metaAddr = (st.groups[pPos]'hpPos).metaAddr ∧
      (st'.groups[pPos']'hp').sc = (st.groups[pPos]'hpPos).sc ∧
      g.sc < (st'.groups[pPos']'hp').sc ∧
      (st'.groups[pPos']'hp').sc < 48) ∧
    st'.allocTable = st.allocTable ∧
    st'.metaAreas = st.metaAreas ∧
    st'.freeMetaRing = st.freeMetaRing ∧
    g.metaAddr ∉ st'.freeMetaRing ∧
    g.metaAddr ∉ st'.groups.map GroupDesc.metaAddr ∧
    (∃ ma ∈ st'.metaAreas, ∃ k < ma.carvedSlots,
      g.metaAddr = ma.base + BitVec.ofNat 64 (24 + 40 * k)) ∧
    g.metaAddr ≠ 0#64 ∧
    (st'.groups.map GroupDesc.physBytes).sum = (st.groups.map GroupDesc.physBytes).sum := by
  dsimp only
  obtain ⟨pPos0, pidx0, hpPos0, hpidx0, hp0_ne_g, hps0, poff, hpg0_sl, hpoff255,
    hpoff_str, hsc_lt, hpg_sc48, hpidx_le_act, hbit_or_f, _, huniq_parent⟩ :=
    vacated_nested_parent_wit hvac hall hmap0
  obtain ⟨_, _, hhit_none, _⟩ := vacated_all_slots_free hvac hall
  obtain ⟨hgPos, hidx, hdr3, req, off, hsl_free, hinv_w⟩ := hvac
  obtain ⟨_, _, _, hinit1, _, _, _, _, _, _, _, _⟩ :=
    VacatedSlotState.groupWf_wit ⟨hgPos, hidx, hdr3, req, off, hsl_free, hinv_w⟩
  let g := st.groups[gPos]'hgPos
  let gw : GroupDesc := { g with slots := g.slots.set idx (.userAlloc st.nextAllocId req off) }
  have hwd : withDummyUserAlloc st gPos idx req off =
      { st with nextAllocId := st.nextAllocId + 1, groups := st.groups.set gPos gw } := by
    unfold withDummyUserAlloc; simp [List.getElem?_eq_getElem hgPos, gw, g]
  have hinv_w0 := hinv_w
  rw [hwd] at hinv_w
  obtain ⟨h1, h2, h3, h4, _, h6, h7, h8, _, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, _, h29, ⟨_, h30b⟩, h31, h32⟩ := hinv_w
  dsimp only at h1 h2 h3 h4 h6 h7 h8 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h29 h30b h31 h32
  have hgid_nd : (st.groups.map GroupDesc.groupId).Nodup := by
    rwa [map_set_eq_of_eq GroupDesc.groupId st.groups gPos hgPos gw rfl] at h24
  have hmeta_nd : (st.groups.map GroupDesc.metaAddr).Nodup := by
    rwa [map_set_eq_of_eq GroupDesc.metaAddr st.groups gPos hgPos gw rfl] at h25
  have hp_eq : pPos0 = pPos ∧ pidx0 = pidx := by
    have heq : some ((st.groups[pPos0]'hpPos0).groupId, pidx0) =
        some ((st.groups[pPos]'hpPos).groupId, pidx) := hps0.symm.trans hps
    injection heq with hpair
    exact ⟨nodup_map_getElem_eq hgid_nd hpPos0 hpPos (congrArg Prod.fst hpair),
           congrArg Prod.snd hpair⟩
  rcases hp_eq with ⟨rfl, rfl⟩
  let pg := st.groups[pPos0]'hpPos0
  have hgw_mem : gw ∈ st.groups.set gPos gw :=
    List.mem_of_getElem (i := gPos) (h := by simp [hgPos]) (by simp)
  have hgw_wf := h27 gw hgw_mem
  have hg_notin_fmr : g.metaAddr ∉ st.freeMetaRing := by
    intro hmem
    have hnot := h26 g.metaAddr hmem
    rw [map_set_eq_of_eq GroupDesc.metaAddr st.groups gPos hgPos gw rfl] at hnot
    exact hnot (List.mem_map_of_mem (List.getElem_mem hgPos))
  let pg_free : GroupDesc := { pg with slots := pg.slots.set pidx0 (.free (some phdr3)) }
  let pg_ua : GroupDesc := { pg with slots := pg.slots.set pidx0 (.userAlloc st.nextAllocId 0 poff) }
  let groups_free := st.groups.set pPos0 pg_free
  let groups_ua := st.groups.set pPos0 pg_ua
  let upd : GroupDesc → GroupDesc := nestedDequeueUpd st g optRIdx
  let activeRings' : List (List Nat) := nestedActiveRings st g optRIdx
  let st' := unlinkAndEraseNestedGroupState st gPos pPos0 pidx0 phdr3 optRIdx usage'
  have hst'_eq : st' =
      { st with usageByClass := usage', groups := (eraseAt groups_free gPos).map upd, activeRings := activeRings' } := by
    unfold st' unlinkAndEraseNestedGroupState
    rw [List.getElem?_eq_getElem hgPos, List.getElem?_eq_getElem hpPos0]
    dsimp only
    cases optRIdx <;> simp [upd, activeRings', nestedDequeueUpd, nestedActiveRings, groups_free, pg_free, pg, g]
  let pPos' := if pPos0 < gPos then pPos0 else pPos0 - 1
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
    | none => simp [upd, nestedDequeueUpd]
    | some rIdx =>
      dsimp only [upd, nestedDequeueUpd, dequeueGroupMap]
      split
      · simp
      · split <;> simp
  have hgPos_f : gPos < groups_free.length := by simp [groups_free, hgPos]
  have hpPos_f : pPos0 < groups_free.length := by simp [groups_free, hpPos0]
  have hgPos_u : gPos < groups_ua.length := by simp [groups_ua, hgPos]
  have hp'_er : ∃ (hp_er : pPos' < (eraseAt groups_free gPos).length),
      (eraseAt groups_free gPos)[pPos']'hp_er = pg_free := by
    by_cases hlt : pPos0 < gPos
    · have hp_er0 : pPos0 < (eraseAt groups_free gPos).length := by
        rw [eraseAt_length hgPos_f]; simp [groups_free]; omega
      exact ⟨by simpa [pPos', hlt] using hp_er0,
        by simpa [pPos', hlt, groups_free] using getElem_eraseAt_lt groups_free hpPos_f hgPos_f hlt hp_er0⟩
    · have hgt : gPos < pPos0 := by omega
      have hp_er0 : pPos0 - 1 < (eraseAt groups_free gPos).length := by
        rw [eraseAt_length hgPos_f]; simp [groups_free]; omega
      exact ⟨by simpa [pPos', hlt] using hp_er0,
        by simpa [pPos', hlt, groups_free] using getElem_eraseAt_gt groups_free hpPos_f hgPos_f hgt hp_er0⟩
  obtain ⟨hp_er, hget_er⟩ := hp'_er
  have hp'_lt : pPos' < st'.groups.length := by rw [hst'_eq]; simp [hp_er]
  have hst'_p : st'.groups[pPos']'hp'_lt = upd pg_free := by simp [hst'_eq, hget_er]
  have hpidx_p' : pidx0 < (st'.groups[pPos']'hp'_lt).slots.length := by
    rw [hst'_p, (hcore pg_free).2.2.2.2.2.2.2.2.2.2.2.2.2]; simp [pg_free, pg, hpidx0]
  have hsl_p'_free : (st'.groups[pPos']'hp'_lt).slots[pidx0]'hpidx_p' = .free (some phdr3) := by
    have h1_sl : (st'.groups[pPos']'hp'_lt).slots = pg_free.slots := by
      rw [hst'_p, (hcore pg_free).2.2.2.2.2.2.2.2.2.2.2.2.2]
    rw [getElem_of_eq h1_sl (h2 := by simp [pg_free, pg, hpidx0])]; simp [pg_free]
  have hupd_slots : ∀ (x : GroupDesc) (s' : List SlotStatus),
      { upd x with slots := s' } = upd { x with slots := s' } := by
    intro x s'
    cases optRIdx with
    | none => rfl
    | some rIdx =>
      dsimp only [upd, nestedDequeueUpd, dequeueGroupMap]; split
      · rfl
      · split <;> rfl
  let sw' : MallocngState :=
    { st with
      nextAllocId := st.nextAllocId + 1
      usageByClass := usage'
      groups := (eraseAt groups_ua gPos).map upd
      activeRings := activeRings' }
  have hwd_st' : withDummyUserAlloc st' pPos' pidx0 0 poff = sw' := by
    unfold withDummyUserAlloc
    rw [List.getElem?_eq_getElem hp'_lt]; dsimp only
    let g_p' := st'.groups[pPos']'hp'_lt
    have hpg_set : ({ g_p' with slots := g_p'.slots.set pidx0 (.userAlloc st.nextAllocId 0 poff) } : GroupDesc) =
        upd pg_ua := by
      dsimp only [g_p']; rw [hst'_p]
      change { upd pg_free with slots := (upd pg_free).slots.set pidx0 (.userAlloc st.nextAllocId 0 poff) } = upd pg_ua
      rw [(hcore pg_free).2.2.2.2.2.2.2.2.2.2.2.2.2, hupd_slots]
      congr 1; simp [pg_free, pg_ua, List.set_set]
    change { st' with
      nextAllocId := st'.nextAllocId + 1
      groups := st'.groups.set pPos'
        { g_p' with slots := g_p'.slots.set pidx0 (.userAlloc st'.nextAllocId 0 poff) } } = sw'
    have hna : st'.nextAllocId = st.nextAllocId := by rw [hst'_eq]
    rw [hna, hpg_set]; simp only [hst'_eq, sw']
    congr 1; rw [← List.map_set, eraseAt_set_comm st.groups hpPos0 hgPos hp0_ne_g pg_free pg_ua]
  -- Extract `h30a`, `h27`, `h28` for `sw'` from `nestedErase_groupsWf_and_parent`:
  obtain ⟨hsw_ua_nd, hsw_wf, hsw_parent⟩ :=
    nestedErase_groupsWf_and_parent ⟨hgPos, hidx, hdr3, req, off, hsl_free, hinv_w0⟩ hall hmap0
      hp0_ne_g hpg0_sl hpoff255 hpoff_str hpg_sc48 hpidx_le_act hbit_or_f huniq_parent
      upd hcore usage' activeRings'
  have hua_map_gid : groups_ua.map GroupDesc.groupId = st.groups.map GroupDesc.groupId :=
    map_set_eq_of_eq GroupDesc.groupId st.groups pPos0 hpPos0 pg_ua rfl
  have hua_map_ma : groups_ua.map GroupDesc.metaAddr = st.groups.map GroupDesc.metaAddr :=
    map_set_eq_of_eq GroupDesc.metaAddr st.groups pPos0 hpPos0 pg_ua rfl
  have hua_map_phys : groups_ua.map GroupDesc.physBytes = st.groups.map GroupDesc.physBytes :=
    map_set_eq_of_eq GroupDesc.physBytes st.groups pPos0 hpPos0 pg_ua rfl
  have hfr_map_ma : groups_free.map GroupDesc.metaAddr = st.groups.map GroupDesc.metaAddr :=
    map_set_eq_of_eq GroupDesc.metaAddr st.groups pPos0 hpPos0 pg_free rfl
  have hfr_map_phys : groups_free.map GroupDesc.physBytes = st.groups.map GroupDesc.physBytes :=
    map_set_eq_of_eq GroupDesc.physBytes st.groups pPos0 hpPos0 pg_free rfl
  have hua_gid_nd : (groups_ua.map GroupDesc.groupId).Nodup := hua_map_gid.symm ▸ hgid_nd
  have hua_g_eq : groups_ua[gPos]'hgPos_u = g := by simp [groups_ua, List.getElem_set_ne hp0_ne_g, g]
  have hfr_g_eq : groups_free[gPos]'hgPos_f = g := by simp [groups_free, List.getElem_set_ne hp0_ne_g, g]
  obtain ⟨herase_mem_gid0, herase_get_gid⟩ := mem_eraseAt_of_nodup_map hua_gid_nd hgPos_u
  have herase_mem_gid : ∀ y ∈ eraseAt groups_ua gPos, y ∈ groups_ua ∧ y.groupId ≠ g.groupId := by
    intro y hy; simpa [hua_g_eq] using herase_mem_gid0 y hy
  obtain ⟨herase_mem_ma0, _⟩ :=
    mem_eraseAt_of_nodup_map (show (groups_free.map GroupDesc.metaAddr).Nodup by rwa [hfr_map_ma]) hgPos_f
  have hm_tab : st'.allocTable = st.allocTable := by
    funext aid
    rw [hst'_eq]; unfold MallocngState.allocTable; dsimp only
    have hhit_upd : ∀ x, groupAllocHit (upd x) aid = groupAllocHit x aid := by
      intro x
      obtain ⟨c1, _, c3, _, _, c6, _, c8, c9, _, _, _, _, c14⟩ := hcore x
      unfold groupAllocHit GroupDesc.slotAddr GroupDesc.stride
      rw [c1, c3, c6, c8, c9, c14]
    have hfs_map : ((eraseAt groups_free gPos).map upd).findSome? (fun x => groupAllocHit x aid) =
        (eraseAt groups_free gPos).findSome? (fun x => groupAllocHit x aid) := by
      rw [List.findSome?_map]
      have hf : ((fun x => groupAllocHit x aid) ∘ upd) = (fun x => groupAllocHit x aid) := funext hhit_upd
      rw [hf]
    have hhit_fr_g : groupAllocHit (groups_free[gPos]'hgPos_f) aid = none := by
      rw [hfr_g_eq]; exact hhit_none aid
    have hhit_pg : groupAllocHit pg_free aid = groupAllocHit pg aid := by
      unfold groupAllocHit
      exact zipIdx_findSome_set_eq _ pg.slots pidx0 0 hpidx0 (.free (some phdr3))
        (by dsimp only [pg]; rw [hpg0_sl])
    rw [hfs_map, findSome_eraseAt_eq _ groups_free gPos hgPos_f hhit_fr_g,
        findSome_set_eq (fun x => groupAllocHit x aid) st.groups pPos0 hpPos0 pg_free hhit_pg]
  have hg_phys0 : (st.groups[gPos]'hgPos).physBytes = 0 := by
    simp [GroupDesc.physBytes, hmap0]
  have hm_phys_st' : (st'.groups.map GroupDesc.physBytes).sum = (st.groups.map GroupDesc.physBytes).sum := by
    have hmp : st'.groups.map GroupDesc.physBytes = eraseAt (st.groups.map GroupDesc.physBytes) gPos := by
      rw [hst'_eq]; dsimp only
      rw [List.map_map, ← hfr_map_phys, ← eraseAt_map]
      apply List.map_congr_left; intro x _; simp [GroupDesc.physBytes, (hcore x).2.2.2.2.2.2.2.2.1]
    have hsum := eraseAt_sum GroupDesc.physBytes hgPos
    rw [hg_phys0] at hsum
    rw [hmp, ← eraseAt_map]; omega
  have hg_notin_ma' : g.metaAddr ∉ st'.groups.map GroupDesc.metaAddr := by
    rw [hst'_eq]; dsimp only; rw [List.map_map]
    intro hm
    obtain ⟨y, hy, heq⟩ := List.mem_map.mp hm
    dsimp only [Function.comp] at heq
    rw [(hcore y).2.1] at heq
    have hne := (herase_mem_ma0 y hy).2
    rw [hfr_g_eq] at hne
    exact hne heq
  have hm_gid_sw : sw'.groups.map GroupDesc.groupId = eraseAt (st.groups.map GroupDesc.groupId) gPos := by
    dsimp only [sw']; rw [List.map_map, ← hua_map_gid, ← eraseAt_map]
    apply List.map_congr_left; intro x _; exact (hcore x).1
  have hm_ma_sw : sw'.groups.map GroupDesc.metaAddr = eraseAt (st.groups.map GroupDesc.metaAddr) gPos := by
    dsimp only [sw']; rw [List.map_map, ← hua_map_ma, ← eraseAt_map]
    apply List.map_congr_left; intro x _; exact (hcore x).2.1
  have hm_phys_sw : (sw'.groups.map GroupDesc.physBytes).sum = (st.groups.map GroupDesc.physBytes).sum := by
    have hmp : sw'.groups.map GroupDesc.physBytes = eraseAt (st.groups.map GroupDesc.physBytes) gPos := by
      dsimp only [sw']; rw [List.map_map, ← hua_map_phys, ← eraseAt_map]
      apply List.map_congr_left; intro x _; simp [GroupDesc.physBytes, (hcore x).2.2.2.2.2.2.2.2.1]
    have hsum := eraseAt_sum GroupDesc.physBytes hgPos
    rw [hg_phys0] at hsum
    rw [hmp, ← eraseAt_map]; omega
  have h9' : sw'.initDone = 0 →
      sw'.freeMetaRing = [] ∧ sw'.availMetaCount = 0 ∧ sw'.availMetaAreas = 0 ∧
      sw'.metaAllocShift = 0 ∧ sw'.metaAreas = [] ∧ sw'.groups = [] ∧
      sw'.activeRings = List.replicate 48 [] := by
    intro h0; change st.initDone = 0 at h0; rw [hinit1] at h0; cases h0
  have har_len : sw'.activeRings.length = 48 := by
    cases optRIdx <;> simp [sw', activeRings', nestedActiveRings, h8]
  have hphys_bound : 4096 * sw'.metaAreas.length +
      (sw'.groups.map GroupDesc.physBytes).sum ≤ MAX_HEAP_PHYS_INIT := by
    have hphys_w_eq : ((st.groups.set gPos gw).map GroupDesc.physBytes).sum =
        (st.groups.map GroupDesc.physBytes).sum := by
      rw [map_set_eq_of_eq GroupDesc.physBytes st.groups gPos hgPos gw rfl]
    rw [hm_phys_sw]; dsimp only [sw']; rw [hphys_w_eq] at h31; exact h31
  have hua_k_core : ∀ (k : Nat) (hk : k < st.groups.length),
      let u := groups_ua[k]'(by simp [groups_ua, hk])
      let s := st.groups[k]'hk
      u.groupId = s.groupId ∧ u.metaAddr = s.metaAddr ∧ u.groupAddr = s.groupAddr ∧
      u.availMask = s.availMask ∧ u.freedMask = s.freedMask ∧ u.lastIdx = s.lastIdx ∧
      u.freeable = s.freeable ∧ u.sc = s.sc ∧ u.mapPages = s.mapPages ∧
      u.activeIdx = s.activeIdx ∧ u.parentSlot = s.parentSlot ∧
      u.nestedBytes = s.nestedBytes ∧ u.nestingDepth = s.nestingDepth := by
    intro k hk
    by_cases hkp : k = pPos0
    · subst hkp; simp [groups_ua, pg_ua, pg]
    · simp [groups_ua, List.getElem_set_ne (Ne.symm hkp)]
  have hgeom_sw' : ∀ gx ∈ sw'.groups, ∃ gw0 ∈ st.groups.set gPos gw,
      gx.sc = gw0.sc ∧ gx.activeIdx = gw0.activeIdx ∧ gx.lastIdx = gw0.lastIdx ∧
      gx.mapPages = gw0.mapPages ∧ gx.stride = gw0.stride := by
    intro gx hgx
    obtain ⟨x0, hx0_er, rfl⟩ := List.mem_map.mp hgx
    obtain ⟨hx0_mem, hx0_ne_id⟩ := herase_mem_gid x0 hx0_er
    obtain ⟨k, hk_u, rfl⟩ := List.getElem_of_mem hx0_mem
    have hk0 : k < st.groups.length := by simpa [groups_ua] using hk_u
    obtain ⟨ec1, _, _, _, _, ec6, _, ec8, ec9, ec10, _, _, _⟩ := hua_k_core k hk0
    have hk_ne : k ≠ gPos := fun h => by subst h; exact hx0_ne_id ec1
    have hmem_w : st.groups[k]'hk0 ∈ st.groups.set gPos gw :=
      List.mem_of_getElem (i := k) (h := by simp [hk0]) (by simp [List.getElem_set_ne (Ne.symm hk_ne)])
    obtain ⟨_, _, _, _, _, c6, _, c8, c9, c10, _, _, _, _⟩ := hcore (groups_ua[k]'hk_u)
    have hstr : (upd (groups_ua[k]'hk_u)).stride = (st.groups[k]'hk0).stride := by
      simp [GroupDesc.stride, c6, c8, c9, ec6, ec8, ec9]
    exact ⟨st.groups[k]'hk0, hmem_w, c8.trans ec8, c10.trans ec10, c6.trans ec6, c9.trans ec9, hstr⟩
  have hinv_sw' : MallocngStateInv sw' := by
    refine ⟨h1, h2, h3, h4, husage_len, h6, h7, har_len, h9', h10, h11, h12, h13, h14, h15,
      h16, h17, h18, h19, h20, h21, h22, h23,
      by rw [hm_gid_sw]; exact eraseAt_nodup hgid_nd gPos,
      by rw [hm_ma_sw]; exact eraseAt_nodup hmeta_nd gPos,
      fun m hm => by
        rw [hm_ma_sw]
        have h := h26 m hm
        rw [map_set_eq_of_eq GroupDesc.metaAddr st.groups gPos hgPos gw rfl] at h
        exact fun hin => h ((eraseAt_sublist _ gPos).subset hin),
      hsw_wf, hsw_parent, ?_,
      ⟨hsw_ua_nd, nestedErase_nonring_inv ⟨hgPos, hidx, hdr3, req, off, hsl_free, hinv_w0⟩
        (pPos := pPos0) (pidx := pidx0) (poff := poff) (hpPos := hpPos0) hp0_ne_g hopt usage'⟩,
      hphys_bound,
      ⟨h32.1,
        fun gx hgx hsc0 => by
          obtain ⟨gw0, hgw0, es, ea, el, _, _⟩ := hgeom_sw' gx hgx
          rw [ea, el]; exact h32.2.1 gw0 hgw0 (es ▸ hsc0),
        fun gx hgx h48 hl0 hmp0 => by
          obtain ⟨gw0, hgw0, es, _, el, em, _⟩ := hgeom_sw' gx hgx
          rw [es, em]; exact h32.2.2.1 gw0 hgw0 (es ▸ h48) (el ▸ hl0) (em ▸ hmp0),
        fun gx hgx h48 => by
          obtain ⟨gw0, hgw0, es, _, _, _, estr⟩ := hgeom_sw' gx hgx
          rw [estr]; exact h32.2.2.2 gw0 hgw0 (es ▸ h48)⟩⟩
    · intro sc' hsc'
      have hsc'_0 : sc' < st.activeRings.length := by rw [har_len] at hsc'; omega
      have hfind_sw' : ∀ gid0, gid0 ≠ g.groupId →
          (match (sw'.groups).find? (fun x => x.groupId == gid0) with | some x => x.metaAddr | none => 0#64) =
          (match st.groups.find? (fun x => x.groupId == gid0) with | some x => x.metaAddr | none => 0#64) := by
        intro gid0 hne
        have hne_u : gid0 ≠ (groups_ua[gPos]'hgPos_u).groupId := by rw [hua_g_eq]; exact hne
        exact (find_map_upd_metaAddr (eraseAt groups_ua gPos) upd
          (fun x => ⟨(hcore x).1, (hcore x).2.1⟩) gid0).trans
          ((find_eraseAt_metaAddr groups_ua gPos hgPos_u gid0 hne_u).trans
            (find_set_metaAddr_pub st.groups pPos0 hpPos0 pg_ua rfl rfl gid0))
      cases optRIdx with
      | none =>
        dsimp only [sw', activeRings', nestedActiveRings, upd, nestedDequeueUpd]; simp only [List.map_id]
        obtain ⟨rn1, rn2, rn3, rn4⟩ := h29 sc' hsc'_0
        have hdisj_g : ∀ gid0 ∈ st.activeRings[sc']'hsc'_0, gid0 ≠ g.groupId := by
          intro gid0 hid heq; subst heq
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
          subst hsc_eq; exact hopt hsc'_0 hid
        refine ⟨rn1, ?_, ?_, ?_⟩
        · intro gid hgid
          obtain ⟨gx, hgx, e1, e2⟩ := rn2 gid hgid
          obtain ⟨m, hm_w, rfl⟩ := List.getElem_of_mem hgx
          have hm0 : m < st.groups.length := by simpa using hm_w
          have hmg : m ≠ gPos := fun h => by
            subst h; simp [gw, g] at e1; exact hdisj_g gid hgid e1.symm
          simp only [List.getElem_set_ne (Ne.symm hmg)] at e1 e2
          have hm_u : m < groups_ua.length := by simp [groups_ua, hm0]
          exact ⟨groups_ua[m]'hm_u, herase_get_gid m hm_u hmg,
            (hua_k_core m hm0).1.trans e1, (hua_k_core m hm0).2.2.2.2.2.2.2.1.trans e2⟩
        · intro gid hgid gx hgx hgid_eq
          obtain ⟨hx_mem, hx_ne⟩ := herase_mem_gid gx hgx
          obtain ⟨k, hk_u, rfl⟩ := List.getElem_of_mem hx_mem
          have hk0 : k < st.groups.length := by simpa [groups_ua] using hk_u
          have hk_ne : k ≠ gPos := fun h => by subst h; exact hx_ne ((hua_k_core k hk0).1)
          have hmem_w : st.groups[k]'hk0 ∈ st.groups.set gPos gw :=
            List.mem_of_getElem (i := k) (h := by simp [hk0]) (by simp [List.getElem_set_ne (Ne.symm hk_ne)])
          rw [(hua_k_core k hk0).1] at hgid_eq
          rw [(hua_k_core k hk0).2.2.2.1, (hua_k_core k hk0).2.2.2.2.1]
          exact rn3 gid hgid _ hmem_w hgid_eq
        · intro i hi gx hgx hgid_eq
          obtain ⟨hx_mem, hx_ne⟩ := herase_mem_gid gx hgx
          obtain ⟨k, hk_u, rfl⟩ := List.getElem_of_mem hx_mem
          have hk0 : k < st.groups.length := by simpa [groups_ua] using hk_u
          have hk_ne : k ≠ gPos := fun h => by subst h; exact hx_ne ((hua_k_core k hk0).1)
          have hmem_w : st.groups[k]'hk0 ∈ st.groups.set gPos gw :=
            List.mem_of_getElem (i := k) (h := by simp [hk0]) (by simp [List.getElem_set_ne (Ne.symm hk_ne)])
          rw [(hua_k_core k hk0).1] at hgid_eq
          have hprev_eq : (groups_ua[k]'hk_u).prevMeta = (st.groups[k]'hk0).prevMeta ∧
              (groups_ua[k]'hk_u).nextMeta = (st.groups[k]'hk0).nextMeta := by
            by_cases hkp : k = pPos0
            · subst hkp; simp [groups_ua, pg_ua, pg]
            · simp [groups_ua, List.getElem_set_ne (Ne.symm hkp)]
          have hmap_eq : (st.activeRings[sc']'hsc'_0).map (fun gid =>
              match (eraseAt groups_ua gPos).find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64) =
              (st.activeRings[sc']'hsc'_0).map (fun gid =>
              match (st.groups.set gPos gw).find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64) := by
            apply List.map_congr_left; intro gid0 hid
            have hne_u : gid0 ≠ (groups_ua[gPos]'hgPos_u).groupId := by
              rw [hua_g_eq]; exact hdisj_g gid0 hid
            exact ((find_eraseAt_metaAddr groups_ua gPos hgPos_u gid0 hne_u).trans
              (find_set_metaAddr_pub st.groups pPos0 hpPos0 pg_ua rfl rfl gid0)).trans
              (find_set_metaAddr_pub st.groups gPos hgPos gw rfl rfl gid0).symm
          change (groups_ua[k]'hk_u).prevMeta =
              ringPrev ((st.activeRings[sc']'hsc'_0).map (fun gid =>
                match (eraseAt groups_ua gPos).find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64)) i ∧
            (groups_ua[k]'hk_u).nextMeta =
              ringNext ((st.activeRings[sc']'hsc'_0).map (fun gid =>
                match (eraseAt groups_ua gPos).find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64)) i
          rw [hprev_eq.1, hprev_eq.2, hmap_eq]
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
          dsimp only [sw', activeRings', nestedActiveRings]; simp only [List.getElem_set_self, hgetD_ring]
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
            have hm_u : m < groups_ua.length := by simp [groups_ua, hm0]
            exact ⟨upd (groups_ua[m]'hm_u), List.mem_map_of_mem (herase_get_gid m hm_u hmg),
              (hcore _).1.trans ((hua_k_core m hm0).1.trans e1),
              (hcore _).2.2.2.2.2.2.2.1.trans ((hua_k_core m hm0).2.2.2.2.2.2.2.1.trans e2)⟩
          · intro gid hgid gx hgx hgid_eq
            obtain ⟨x0, hx0_er, rfl⟩ := List.mem_map.mp hgx
            obtain ⟨hx0_mem, hx0_ne⟩ := herase_mem_gid x0 hx0_er
            obtain ⟨k, hk_u, rfl⟩ := List.getElem_of_mem hx0_mem
            have hk0 : k < st.groups.length := by simpa [groups_ua] using hk_u
            have hk_ne : k ≠ gPos := fun h => by subst h; exact hx0_ne ((hua_k_core k hk0).1)
            have hmem_w : st.groups[k]'hk0 ∈ st.groups.set gPos gw :=
              List.mem_of_getElem (i := k) (h := by simp [hk0]) (by simp [List.getElem_set_ne (Ne.symm hk_ne)])
            rw [(hcore _).1, (hua_k_core k hk0).1] at hgid_eq
            rw [(hcore _).2.2.2.1, (hcore _).2.2.2.2.1,
                (hua_k_core k hk0).2.2.2.1, (hua_k_core k hk0).2.2.2.2.1]
            exact rn3_g gid (drop_one_eraseAt_mem hgid) _ hmem_w hgid_eq
          · intro i hi gx hgx hgid_eq
            obtain ⟨x0, hx0_er, rfl⟩ := List.mem_map.mp hgx
            obtain ⟨hx0_mem, hx0_ne⟩ := herase_mem_gid x0 hx0_er
            obtain ⟨k, hk_u, rfl⟩ := List.getElem_of_mem hx0_mem
            rw [(hcore _).1] at hgid_eq
            have hmap_eq : rest.map (fun gid =>
                match (sw'.groups).find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64) =
                restAddrs := by
              apply List.map_congr_left; intro gid0 hid
              have hid_ne : gid0 ≠ g.groupId := by
                have h := (hrest_mem gid0 hid).2
                dsimp only [ring, g] at h ⊢; rwa [hring_r] at h
              exact hfind_sw' gid0 hid_ne
            change (upd (groups_ua[k]'hk_u)).prevMeta =
                ringPrev (rest.map (fun gid =>
                  match (sw'.groups).find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64)) i ∧
              (upd (groups_ua[k]'hk_u)).nextMeta =
                ringNext (rest.map (fun gid =>
                  match (sw'.groups).find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64)) i
            rw [hmap_eq]
            have hidxOf : rest.idxOf? (groups_ua[k]'hk_u).groupId = some i := by
              rw [hgid_eq, List.idxOf?_eq_some_iff]
              refine ⟨hi, rfl, fun j hj heqj => ?_⟩
              have hnd_id : (rest.map (fun x => x)).Nodup := by simpa using hrest_nd
              have hji : j = i := nodup_map_getElem_eq hnd_id (Nat.lt_trans hj hi) hi (by simpa using heqj)
              omega
            have hrest_eq : eraseAt (st.activeRings.getD g.sc []) rIdx = rest := by rw [hgetD_ring]
            have hupd_eq : upd (groups_ua[k]'hk_u) =
                { (groups_ua[k]'hk_u) with prevMeta := ringPrev restAddrs i, nextMeta := ringNext restAddrs i } := by
              dsimp only [upd, nestedDequeueUpd, dequeueGroupMap]
              rw [beq_false_of_ne hx0_ne]
              change (let ra := (eraseAt (st.activeRings.getD g.sc []) rIdx).map fun gid =>
                  match st.groups.find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64
                match (eraseAt (st.activeRings.getD g.sc []) rIdx).idxOf? (groups_ua[k]'hk_u).groupId with
                | some j => { (groups_ua[k]'hk_u) with prevMeta := ringPrev ra j, nextMeta := ringNext ra j }
                | none => groups_ua[k]'hk_u) = _
              rw [hrest_eq, hidxOf]
            rw [hupd_eq]
            exact ⟨rfl, rfl⟩
        · dsimp only [sw', activeRings', nestedActiveRings, g] at hsc' hsc_eq ⊢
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
            have hm_u : m < groups_ua.length := by simp [groups_ua, hm0]
            exact ⟨upd (groups_ua[m]'hm_u), List.mem_map_of_mem (herase_get_gid m hm_u hmg),
              (hcore _).1.trans ((hua_k_core m hm0).1.trans e1),
              (hcore _).2.2.2.2.2.2.2.1.trans ((hua_k_core m hm0).2.2.2.2.2.2.2.1.trans e2)⟩
          · intro gid hgid gx hgx hgid_eq
            obtain ⟨x0, hx0_er, rfl⟩ := List.mem_map.mp hgx
            obtain ⟨hx0_mem, hx0_ne⟩ := herase_mem_gid x0 hx0_er
            obtain ⟨k, hk_u, rfl⟩ := List.getElem_of_mem hx0_mem
            have hk0 : k < st.groups.length := by simpa [groups_ua] using hk_u
            have hk_ne : k ≠ gPos := fun h => by subst h; exact hx0_ne ((hua_k_core k hk0).1)
            have hmem_w : st.groups[k]'hk0 ∈ st.groups.set gPos gw :=
              List.mem_of_getElem (i := k) (h := by simp [hk0]) (by simp [List.getElem_set_ne (Ne.symm hk_ne)])
            rw [(hcore _).1, (hua_k_core k hk0).1] at hgid_eq
            rw [(hcore _).2.2.2.1, (hcore _).2.2.2.2.1,
                (hua_k_core k hk0).2.2.2.1, (hua_k_core k hk0).2.2.2.2.1]
            exact rn3 gid hgid _ hmem_w hgid_eq
          · intro i hi gx hgx hgid_eq
            obtain ⟨x0, hx0_er, rfl⟩ := List.mem_map.mp hgx
            obtain ⟨hx0_mem, hx0_ne⟩ := herase_mem_gid x0 hx0_er
            obtain ⟨k, hk_u, rfl⟩ := List.getElem_of_mem hx0_mem
            have hk0 : k < st.groups.length := by simpa [groups_ua] using hk_u
            have hk_ne : k ≠ gPos := fun h => by subst h; exact hx0_ne ((hua_k_core k hk0).1)
            rw [(hcore _).1] at hgid_eq
            obtain ⟨hne_g, hnot_r⟩ := hdisj_sc' (groups_ua[k]'hk_u).groupId (hgid_eq ▸ List.getElem_mem hi)
            have hidx_none : rest.idxOf? (groups_ua[k]'hk_u).groupId = none :=
              List.idxOf?_eq_none_iff.mpr hnot_r
            have hupd_id : upd (groups_ua[k]'hk_u) = groups_ua[k]'hk_u := by
              dsimp only [upd, nestedDequeueUpd, dequeueGroupMap]
              rw [hgetD_ring, beq_false_of_ne hne_g]
              change (match rest.idxOf? (groups_ua[k]'hk_u).groupId with
                | some j => _ | none => groups_ua[k]'hk_u) = groups_ua[k]'hk_u
              rw [hidx_none]
            rw [hupd_id]
            have hprev_eq : (groups_ua[k]'hk_u).prevMeta = (st.groups[k]'hk0).prevMeta ∧
                (groups_ua[k]'hk_u).nextMeta = (st.groups[k]'hk0).nextMeta := by
              by_cases hkp : k = pPos0
              · subst hkp; simp [groups_ua, pg_ua, pg]
              · simp [groups_ua, List.getElem_set_ne (Ne.symm hkp)]
            have hmap_eq : (st.activeRings[sc']'hsc'_0).map (fun gid =>
                match ((eraseAt groups_ua gPos).map upd).find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64) =
                (st.activeRings[sc']'hsc'_0).map (fun gid =>
                match (st.groups.set gPos gw).find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64) := by
              apply List.map_congr_left; intro gid0 hid
              exact (hfind_sw' gid0 (hdisj_sc' gid0 hid).1).trans
                (find_set_metaAddr_pub st.groups gPos hgPos gw rfl rfl gid0).symm
            change (groups_ua[k]'hk_u).prevMeta =
                ringPrev ((st.activeRings[sc']'hsc'_0).map (fun gid =>
                  match ((eraseAt groups_ua gPos).map upd).find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64)) i ∧
              (groups_ua[k]'hk_u).nextMeta =
                ringNext ((st.activeRings[sc']'hsc'_0).map (fun gid =>
                  match ((eraseAt groups_ua gPos).map upd).find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64)) i
            rw [hprev_eq.1, hprev_eq.2, hmap_eq]
            have hmem_w : st.groups[k]'hk0 ∈ st.groups.set gPos gw :=
              List.mem_of_getElem (i := k) (h := by simp [hk0]) (by simp [List.getElem_set_ne (Ne.symm hk_ne)])
            rw [(hua_k_core k hk0).1] at hgid_eq
            exact rn4 i hi _ hmem_w hgid_eq
  have hma_p : (st'.groups[pPos']'hp'_lt).metaAddr = pg.metaAddr := by
    rw [hst'_p, (hcore pg_free).2.1]
  have hsc_p : (st'.groups[pPos']'hp'_lt).sc = pg.sc := by
    rw [hst'_p, (hcore pg_free).2.2.2.2.2.2.2.1]
  exact ⟨⟨hp'_lt, hpidx_p', phdr3, 0, poff, hsl_p'_free, hwd_st' ▸ hinv_sw'⟩,
    ⟨hp'_lt, hma_p, hsc_p, hsc_p ▸ hsc_lt, hsc_p ▸ hpg_sc48⟩,
    hm_tab,
    by change st'.metaAreas = _; rw [hst'_eq],
    by change st'.freeMetaRing = _; rw [hst'_eq],
    by change g.metaAddr ∉ st'.freeMetaRing; rw [hst'_eq]; exact hg_notin_fmr,
    hg_notin_ma',
    by change ∃ ma ∈ st'.metaAreas, _; rw [hst'_eq]; exact hgw_wf.2.2.1,
    hgw_wf.2.1,
    hm_phys_st'⟩

end VerifiedLibraries.Mallocng.Pure

end
