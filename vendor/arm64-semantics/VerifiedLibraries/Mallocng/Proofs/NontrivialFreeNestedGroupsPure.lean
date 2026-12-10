/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeNestedPure

/-!
# Pure Nested-Group Erasure: `GroupWf`, Parent & `userAllocIds` (`NontrivialFreeNestedGroupsPure`)

Defines `unlinkAndEraseNestedGroupState` and proves `nestedErase_groupsWf_and_parent` (`GroupWf`,
nested-parent witnesses, and `userAllocIds` nodup after replacing `(pPos, pidx)` with a dummy
`.userAlloc` and erasing nested group `g`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.Mallocng.Pure

private theorem getElem_of_eq {α : Type} {l1 l2 : List α} (h : l1 = l2)
    {i : Nat} {h1 : i < l1.length} {h2 : i < l2.length} :
    l1[i]'h1 = l2[i]'h2 := by
  subst h; rfl

/-- Pure state after unlinking and erasing nested group `g = st.groups[gPos]` (`g.mapPages = 0`)
    and setting parent slot `(pPos, pidx)` (`pPos ≠ gPos`) to `.free (some phdr3)`. -/
def unlinkAndEraseNestedGroupState (st : MallocngState) (gPos pPos pidx : Nat)
    (phdr3 : BitVec 8 × BitVec 16) (optRIdx : Option Nat) (usage' : List (BitVec 64)) : MallocngState :=
  match st.groups[gPos]?, st.groups[pPos]? with
  | some g, some pg =>
      let pg' : GroupDesc := { pg with slots := pg.slots.set pidx (.free (some phdr3)) }
      let groups1 := st.groups.set pPos pg'
      match optRIdx with
      | none =>
          { st with
            usageByClass := usage'
            groups := eraseAt groups1 gPos }
      | some rIdx =>
          let ring := st.activeRings.getD g.sc []
          let rest := eraseAt ring rIdx
          let restAddrs := rest.map fun gid =>
            match st.groups.find? (fun x => x.groupId == gid) with
            | some x => x.metaAddr | none => 0#64
          { st with
            usageByClass := usage'
            groups := (eraseAt groups1 gPos).map (dequeueGroupMap g.groupId restAddrs rest)
            activeRings := st.activeRings.set g.sc rest }
  | _, _ => st

theorem nestedErase_groupsWf_and_parent {st : MallocngState} {gPos idx : Nat}
    (hvac : VacatedSlotState st gPos idx)
    (hall : (1#32 <<< idx) +
      ((st.groups[gPos]'hvac.1).freedMask ||| (st.groups[gPos]'hvac.1).availMask) =
      fullSlotMask32 (st.groups[gPos]'hvac.1).lastIdx)
    (hmap0 : (st.groups[gPos]'hvac.1).mapPages = 0)
    {pPos pidx poff : Nat} {hpPos : pPos < st.groups.length}
    {hpidx : pidx < (st.groups[pPos]'hpPos).slots.length}
    (hp_ne_g : pPos ≠ gPos)
    (hpg_sl : (st.groups[pPos]'hpPos).slots[pidx]'hpidx =
      .nestedGroup (st.groups[gPos]'hvac.1).groupId (st.groups[gPos]'hvac.1).nestedBytes poff)
    (hpoff255 : poff ≤ 255)
    (hpoff_str : 16 * poff + (st.groups[gPos]'hvac.1).nestedBytes + 4 ≤ (st.groups[pPos]'hpPos).stride)
    (hpg_sc48 : (st.groups[pPos]'hpPos).sc < 48)
    (hpidx_le_act : pidx ≤ (st.groups[pPos]'hpPos).activeIdx)
    (hbit_or_f : ((st.groups[pPos]'hpPos).availMask ||| (st.groups[pPos]'hpPos).freedMask).getLsbD pidx = false)
    (huniq_parent : ∀ (k : Nat) (hk : k < st.groups.length), k ≠ gPos →
      ∀ (j : Nat) (hj : j < (st.groups[k]'hk).slots.length) (r' o' : Nat),
        (st.groups[k]'hk).slots[j]'hj = .nestedGroup (st.groups[gPos]'hvac.1).groupId r' o' →
        k = pPos ∧ j = pidx)
    (upd : GroupDesc → GroupDesc)
    (hcore : ∀ x,
      (upd x).groupId = x.groupId ∧ (upd x).metaAddr = x.metaAddr ∧
      (upd x).groupAddr = x.groupAddr ∧ (upd x).availMask = x.availMask ∧
      (upd x).freedMask = x.freedMask ∧ (upd x).lastIdx = x.lastIdx ∧
      (upd x).freeable = x.freeable ∧ (upd x).sc = x.sc ∧
      (upd x).mapPages = x.mapPages ∧ (upd x).activeIdx = x.activeIdx ∧
      (upd x).parentSlot = x.parentSlot ∧ (upd x).nestedBytes = x.nestedBytes ∧
      (upd x).nestingDepth = x.nestingDepth ∧ (upd x).slots = x.slots)
    (usage' : List (BitVec 64))
    (activeRings' : List (List Nat)) :
    let pg := st.groups[pPos]'hpPos
    let pg_ua : GroupDesc := { pg with slots := pg.slots.set pidx (.userAlloc st.nextAllocId 0 poff) }
    let groups_ua := st.groups.set pPos pg_ua
    let sw' : MallocngState :=
      { st with
        nextAllocId := st.nextAllocId + 1
        usageByClass := usage'
        groups := (eraseAt groups_ua gPos).map upd
        activeRings := activeRings' }
    (sw'.groups.flatMap userAllocIds).Nodup ∧
    (∀ gx ∈ sw'.groups, GroupWf sw' gx) ∧
    (∀ gx ∈ sw'.groups, ∀ pid c_pidx, gx.parentSlot = some (pid, c_pidx) →
      ∃ pg' ∈ sw'.groups, pg'.groupId = pid ∧
        ∃ (hc : c_pidx < pg'.slots.length) (preq' poff' : Nat),
          pg'.slots[c_pidx]'hc = .nestedGroup gx.groupId preq' poff') := by
  dsimp only
  have hnd_all_st : (st.groups.flatMap userAllocIds).Nodup := vacated_flatMap_nodup hvac
  obtain ⟨_, hua_g_empty, _, hno_child⟩ := vacated_all_slots_free hvac hall
  obtain ⟨hgPos, hidx, hdr3, req, off, hsl_free, hinv_w⟩ := hvac
  let g := st.groups[gPos]'hgPos
  let gw : GroupDesc := { g with slots := g.slots.set idx (.userAlloc st.nextAllocId req off) }
  have hwd : withDummyUserAlloc st gPos idx req off =
      { st with nextAllocId := st.nextAllocId + 1, groups := st.groups.set gPos gw } := by
    unfold withDummyUserAlloc; simp [List.getElem?_eq_getElem hgPos, gw, g]
  rw [hwd] at hinv_w
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, h24, _, _, h27, h28, _, ⟨h30a, _⟩, _, _⟩ := hinv_w
  dsimp only at h24 h27 h28 h30a
  have hgid_nd : (st.groups.map GroupDesc.groupId).Nodup := by
    rwa [map_set_eq_of_eq GroupDesc.groupId st.groups gPos hgPos gw rfl] at h24
  let pg := st.groups[pPos]'hpPos
  let pg_ua : GroupDesc := { pg with slots := pg.slots.set pidx (.userAlloc st.nextAllocId 0 poff) }
  let groups_ua := st.groups.set pPos pg_ua
  let sw' : MallocngState :=
    { st with
      nextAllocId := st.nextAllocId + 1
      usageByClass := usage'
      groups := (eraseAt groups_ua gPos).map upd
      activeRings := activeRings' }
  have hgPos_u : gPos < groups_ua.length := by simp [groups_ua, hgPos]
  have hua_map_gid : groups_ua.map GroupDesc.groupId = st.groups.map GroupDesc.groupId :=
    map_set_eq_of_eq GroupDesc.groupId st.groups pPos hpPos pg_ua rfl
  have hua_gid_nd : (groups_ua.map GroupDesc.groupId).Nodup := hua_map_gid.symm ▸ hgid_nd
  have hua_g_eq : groups_ua[gPos]'hgPos_u = g := by
    simp [groups_ua, List.getElem_set_ne hp_ne_g, g]
  obtain ⟨herase_mem_gid0, herase_get_gid⟩ := mem_eraseAt_of_nodup_map hua_gid_nd hgPos_u
  have herase_mem_gid : ∀ y ∈ eraseAt groups_ua gPos, y ∈ groups_ua ∧ y.groupId ≠ g.groupId := by
    intro y hy; simpa [hua_g_eq] using herase_mem_gid0 y hy
  -- 1. `(sw'.groups.flatMap userAllocIds).Nodup`:
  have hfresh_aid : st.nextAllocId ∉ st.groups.flatMap userAllocIds := by
    intro hin
    obtain ⟨gx, hgx, haid_in⟩ := List.mem_flatMap.mp hin
    obtain ⟨k, hk0, rfl⟩ := List.getElem_of_mem hgx
    by_cases hkg : k = gPos
    · subst hkg; rw [hua_g_empty] at haid_in; nomatch haid_in
    · unfold userAllocIds at haid_in
      obtain ⟨sl, hsl_m, hsl_eq⟩ := List.mem_filterMap.mp haid_in
      obtain ⟨j, hj0, rfl⟩ := List.getElem_of_mem hsl_m
      cases hsl : (st.groups[k]'hk0).slots[j] with
      | free _ => simp [hsl] at hsl_eq
      | nestedGroup _ _ _ => simp [hsl] at hsl_eq
      | userAlloc aid0 r0 o0 =>
        rw [hsl] at hsl_eq; injection hsl_eq with heq_a; subst heq_a
        have hk_w : st.groups[k]'hk0 ∈ st.groups.set gPos gw :=
          List.mem_of_getElem (i := k) (h := by simp [hk0]) (by simp [List.getElem_set_ne (Ne.symm hkg)])
        have hlt_w : st.nextAllocId < st.nextAllocId + 1 :=
          (h27 _ hk_w).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 j hj0 |> fun h => by
            rw [hsl] at h; exact h.2.1
        have hlt := vacated_other_aid_lt hgPos hidx h30a hk0 hj0
          (fun _ _ _ h => by rw [hsl_free] at h; cases h) hsl hlt_w
        omega
  have hpg_ua_nd : (userAllocIds pg_ua).Nodup := by
    have hpg_nd : (userAllocIds pg).Nodup := by
      obtain ⟨l1, l2, hl⟩ := List.append_of_mem (List.getElem_mem hpPos)
      have hs := hnd_all_st
      rw [hl, List.flatMap_append, List.flatMap_cons, List.nodup_append] at hs
      exact (List.nodup_append.mp hs.2.1).1
    have hfresh_pg : st.nextAllocId ∉ userAllocIds pg := fun hin =>
      hfresh_aid (List.mem_flatMap.mpr ⟨pg, List.getElem_mem hpPos, hin⟩)
    exact filterMap_set_nodup _ pg.slots pidx hpidx (.userAlloc st.nextAllocId 0 poff)
      st.nextAllocId hpg_nd (by dsimp only [pg]; rw [hpg_sl]) rfl hfresh_pg
  have hgua_ua_nd : (groups_ua.flatMap userAllocIds).Nodup :=
    flatMap_set_nodup userAllocIds st.groups pPos hpPos pg_ua st.nextAllocId hnd_all_st
      (fun y hy => (filterMap_set_mem_sub _ pg.slots pidx _ hy).imp id (fun h => Option.some.inj h.symm))
      hpg_ua_nd hfresh_aid
  have hm_ua_sw : sw'.groups.flatMap userAllocIds = (eraseAt groups_ua gPos).flatMap userAllocIds := by
    dsimp only [sw']; rw [List.flatMap_map]
    congr 1; funext x; simp [userAllocIds, (hcore x).2.2.2.2.2.2.2.2.2.2.2.2.2]
  have hua_k_core : ∀ (k : Nat) (hk : k < st.groups.length),
      let u := groups_ua[k]'(by simp [groups_ua, hk])
      let s := st.groups[k]'hk
      u.groupId = s.groupId ∧ u.metaAddr = s.metaAddr ∧ u.groupAddr = s.groupAddr ∧
      u.availMask = s.availMask ∧ u.freedMask = s.freedMask ∧ u.lastIdx = s.lastIdx ∧
      u.freeable = s.freeable ∧ u.sc = s.sc ∧ u.mapPages = s.mapPages ∧
      u.activeIdx = s.activeIdx ∧ u.parentSlot = s.parentSlot ∧
      u.nestedBytes = s.nestedBytes ∧ u.nestingDepth = s.nestingDepth := by
    intro k hk
    by_cases hkp : k = pPos
    · subst hkp; simp [groups_ua, pg_ua, pg]
    · simp [groups_ua, List.getElem_set_ne (Ne.symm hkp)]
  refine ⟨by rw [hm_ua_sw]; exact hgua_ua_nd.sublist (flatMap_eraseAt_sublist _ _ _), ?_, ?_⟩
  · -- 2. `GroupWf sw' gx`:
    intro gx hgx
    obtain ⟨x0, hx0_er, rfl⟩ := List.mem_map.mp hgx
    obtain ⟨hx0_mem, hx0_ne_id⟩ := herase_mem_gid x0 hx0_er
    obtain ⟨k, hk_u, rfl⟩ := List.getElem_of_mem hx0_mem
    have hk0 : k < st.groups.length := by simpa [groups_ua] using hk_u
    have hk_ne : k ≠ gPos := fun h => by
      subst h; exact hx0_ne_id ((hua_k_core k hk0).1)
    have hmem_w : st.groups[k]'hk0 ∈ st.groups.set gPos gw :=
      List.mem_of_getElem (i := k) (h := by simp [hk0]) (by simp [List.getElem_set_ne (Ne.symm hk_ne)])
    have hwf0 := h27 _ hmem_w
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := hcore (groups_ua[k]'hk_u)
    obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13⟩ := hua_k_core k hk0
    have hstride_eq : (upd (groups_ua[k]'hk_u)).stride = (st.groups[k]'hk0).stride := by
      simp [GroupDesc.stride, c6, c8, c9, u6, u8, u9]
    have hslotAddr_eq : ∀ j, (upd (groups_ua[k]'hk_u)).slotAddr j = (st.groups[k]'hk0).slotAddr j := by
      intro j; simp [GroupDesc.slotAddr, c3, u3, hstride_eq]
    have hsl_len_eq : (groups_ua[k]'hk_u).slots.length = (st.groups[k]'hk0).slots.length := by
      by_cases hkp : k = pPos
      · subst hkp; simp [groups_ua, pg_ua, pg]
      · simp [groups_ua, List.getElem_set_ne (Ne.symm hkp)]
    unfold GroupWf at hwf0 ⊢
    dsimp only [sw'] at hwf0 ⊢
    rw [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13,
        u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, hstride_eq]
    obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17,
      w18, w19, w20, w21, w22, w23, w24⟩ := hwf0
    refine ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16,
      (congrArg List.length c14).trans (hsl_len_eq.trans w17),
      w18, w19, w20, w21, w22, ?_, ?_⟩
    · intro hsc_x hact_x g2 hg2 hsc2 hact2
      obtain ⟨y0, hy0_er, rfl⟩ := List.mem_map.mp hg2
      obtain ⟨hy0_mem, hy0_ne_id⟩ := herase_mem_gid y0 hy0_er
      obtain ⟨m, hm_u, rfl⟩ := List.getElem_of_mem hy0_mem
      have hm0 : m < st.groups.length := by simpa [groups_ua] using hm_u
      have hm_ne : m ≠ gPos := fun h => by
        subst h; exact hy0_ne_id ((hua_k_core m hm0).1)
      have hmy_w : st.groups[m]'hm0 ∈ st.groups.set gPos gw :=
        List.mem_of_getElem (i := m) (h := by simp [hm0]) (by simp [List.getElem_set_ne (Ne.symm hm_ne)])
      rw [(hcore _).2.2.2.2.2.2.2.1, (hua_k_core m hm0).2.2.2.2.2.2.2.1] at hsc2
      rw [(hcore _).2.2.2.2.2.2.2.2.2.1, (hcore _).2.2.2.2.2.1,
          (hua_k_core m hm0).2.2.2.2.2.2.2.2.2.1, (hua_k_core m hm0).2.2.2.2.2.1] at hact2
      rw [(hcore _).1, (hua_k_core m hm0).1]
      exact w23 hsc_x hact_x _ hmy_w hsc2 hact2
    · intro j hj
      have hj_u : j < (groups_ua[k]'hk_u).slots.length := c14 ▸ hj
      have hj0 : j < (st.groups[k]'hk0).slots.length := hsl_len_eq ▸ hj_u
      rw [getElem_of_eq c14 (h2 := hj_u)]
      by_cases hkj_p : k = pPos ∧ j = pidx
      · rcases hkj_p with ⟨rfl, rfl⟩
        have hsl_p : (groups_ua[k]'hk_u).slots[j]'hj_u = .userAlloc st.nextAllocId 0 poff := by
          simp [groups_ua, pg_ua]
        rw [hsl_p]
        refine ⟨by simp [hbit_or_f]; omega, Nat.lt_succ_self _, hpoff255, by omega,
          fun hge => by simp [MMAP_THRESHOLD] at hge,
          fun h63 => by rw [h63, MMAP_SC] at hpg_sc48; omega⟩
      · have hsl_same : (groups_ua[k]'hk_u).slots[j]'hj_u = (st.groups[k]'hk0).slots[j]'hj0 := by
          by_cases hkp : k = pPos
          · subst hkp
            have hjp : j ≠ pidx := fun h => hkj_p ⟨rfl, h⟩
            simp [groups_ua, pg_ua, pg, List.getElem_set_ne (Ne.symm hjp)]
          · simp [groups_ua, List.getElem_set_ne (Ne.symm hkp)]
        rw [hsl_same]
        have hsj := w24 j hj0
        cases hsl_eq : (st.groups[k]'hk0).slots[j]'hj0 with
        | free h3 => rw [hsl_eq] at hsj; exact hsj
        | userAlloc aid r' o' => rw [hsl_eq] at hsj; exact hsj
        | nestedGroup cgid preq' poff' =>
          rw [hsl_eq] at hsj
          obtain ⟨hb, hsc_k, ho, hr, cg, hcg_mem, cg1, cg2, cg3, cg4, cg5, cg6, cg7⟩ := hsj
          obtain ⟨m, hm_w, rfl⟩ := List.getElem_of_mem hcg_mem
          have hm0 : m < st.groups.length := by simpa using hm_w
          have hm_ne : m ≠ gPos := by
            intro hmg; subst hmg
            simp only [List.getElem_set_self, gw, g] at cg1
            subst cg1
            exact hkj_p (huniq_parent k hk0 hk_ne j hj0 preq' poff' hsl_eq)
          simp only [List.getElem_set_ne (Ne.symm hm_ne)] at cg1 cg2 cg3 cg4 cg5 cg6 cg7
          have hm_u : m < groups_ua.length := by simp [groups_ua, hm0]
          have hcg_er : groups_ua[m]'hm_u ∈ eraseAt groups_ua gPos := herase_get_gid m hm_u hm_ne
          obtain ⟨d1, _, d3, _, _, _, _, d8, d9, _, d11, d12, d13, _⟩ := hcore (groups_ua[m]'hm_u)
          obtain ⟨v1, _, v3, _, _, _, _, v8, v9, _, v11, v12, v13⟩ := hua_k_core m hm0
          refine ⟨hb, hsc_k, ho, hr, upd (groups_ua[m]'hm_u), List.mem_map_of_mem hcg_er,
            d1.trans (v1.trans cg1), (d8.trans v8).symm ▸ cg2, d9.trans (v9.trans cg3),
            d11.trans (v11.trans cg4), d13.trans (v13.trans cg5), ?_,
            cg7.trans (d12.trans v12).symm⟩
          rw [d3, v3, hslotAddr_eq j]
          exact cg6
  · -- 3. `h28`: parent witness for nested groups in `sw'.groups`:
    intro gx hgx pid c_pidx hp
    obtain ⟨x0, hx0_er, rfl⟩ := List.mem_map.mp hgx
    obtain ⟨hx0_mem, hx0_ne_id⟩ := herase_mem_gid x0 hx0_er
    obtain ⟨k, hk_u, rfl⟩ := List.getElem_of_mem hx0_mem
    have hk0 : k < st.groups.length := by simpa [groups_ua] using hk_u
    have hk_ne : k ≠ gPos := fun h => by
      subst h; exact hx0_ne_id ((hua_k_core k hk0).1)
    have hmem_w : st.groups[k]'hk0 ∈ st.groups.set gPos gw :=
      List.mem_of_getElem (i := k) (h := by simp [hk0]) (by simp [List.getElem_set_ne (Ne.symm hk_ne)])
    rw [(hcore _).2.2.2.2.2.2.2.2.2.2.1, (hua_k_core k hk0).2.2.2.2.2.2.2.2.2.2.1] at hp
    obtain ⟨pg_w, hpg_w, hpg_id, hpidx_lt, preq', poff', hpg_sl_w⟩ := h28 _ hmem_w pid c_pidx hp
    obtain ⟨m, hm_w, rfl⟩ := List.getElem_of_mem hpg_w
    have hm0 : m < st.groups.length := by simpa using hm_w
    have hm_ne : m ≠ gPos := by
      intro hmg; subst hmg
      simp only [List.getElem_set_self, gw, g] at hpg_id
      subst hpg_id
      exact hno_child (st.groups[k]'hk0) (List.getElem_mem hk0) c_pidx hp
    simp only [List.getElem_set_ne (Ne.symm hm_ne)] at hpg_id hpidx_lt hpg_sl_w
    have hne_mp : ¬(m = pPos ∧ c_pidx = pidx) := by
      rintro ⟨rfl, rfl⟩
      rw [hpg_sl] at hpg_sl_w
      injection hpg_sl_w with hid_eq _ _
      exact hk_ne (nodup_map_getElem_eq hgid_nd hk0 hgPos hid_eq.symm)
    have hm_u : m < groups_ua.length := by simp [groups_ua, hm0]
    have hpg_er : groups_ua[m]'hm_u ∈ eraseAt groups_ua gPos := herase_get_gid m hm_u hm_ne
    have hc_sl := (hcore (groups_ua[m]'hm_u)).2.2.2.2.2.2.2.2.2.2.2.2.2
    have hu_len : (groups_ua[m]'hm_u).slots.length = (st.groups[m]'hm0).slots.length := by
      by_cases hmp : m = pPos
      · subst hmp; simp [groups_ua, pg_ua, pg]
      · simp [groups_ua, List.getElem_set_ne (Ne.symm hmp)]
    have hlen_upd : (upd (groups_ua[m]'hm_u)).slots.length = (st.groups[m]'hm0).slots.length :=
      (congrArg List.length hc_sl).trans hu_len
    refine ⟨upd (groups_ua[m]'hm_u), List.mem_map_of_mem hpg_er,
      (hcore _).1.trans ((hua_k_core m hm0).1.trans hpg_id),
      hlen_upd.symm ▸ hpidx_lt, preq', poff', ?_⟩
    rw [getElem_of_eq hc_sl (h2 := hu_len.symm ▸ hpidx_lt),
        (hcore (groups_ua[k]'hk_u)).1, (hua_k_core k hk0).1]
    have hsl_m_eq : (groups_ua[m]'hm_u).slots[c_pidx]'(hu_len.symm ▸ hpidx_lt) =
        (st.groups[m]'hm0).slots[c_pidx]'hpidx_lt := by
      by_cases hmp : m = pPos
      · subst hmp
        have hcp : c_pidx ≠ pidx := fun h => hne_mp ⟨rfl, h⟩
        simp [groups_ua, pg_ua, pg, List.getElem_set_ne (Ne.symm hcp)]
      · simp [groups_ua, List.getElem_set_ne (Ne.symm hmp)]
    rw [hsl_m_eq]; exact hpg_sl_w

/-- Helper map function for nested-group ring unlinking. -/
def nestedDequeueUpd (st : MallocngState) (g : GroupDesc) : Option Nat → GroupDesc → GroupDesc
  | none => id
  | some rIdx =>
      let ring := st.activeRings.getD g.sc []
      let rest := eraseAt ring rIdx
      let restAddrs := rest.map fun gid =>
        match st.groups.find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64
      dequeueGroupMap g.groupId restAddrs rest

/-- Helper `activeRings` update for nested-group ring unlinking. -/
def nestedActiveRings (st : MallocngState) (g : GroupDesc) : Option Nat → List (List Nat)
  | none => st.activeRings
  | some rIdx => st.activeRings.set g.sc (eraseAt (st.activeRings.getD g.sc []) rIdx)

theorem nestedErase_nonring_inv {st : MallocngState} {gPos idx : Nat}
    (hvac : VacatedSlotState st gPos idx)
    {pPos pidx poff : Nat} {hpPos : pPos < st.groups.length}
    (hp_ne_g : pPos ≠ gPos)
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
    (usage' : List (BitVec 64)) :
    let g := st.groups[gPos]'hvac.1
    let pg := st.groups[pPos]'hpPos
    let pg_ua : GroupDesc := { pg with slots := pg.slots.set pidx (.userAlloc st.nextAllocId 0 poff) }
    let groups_ua := st.groups.set pPos pg_ua
    let upd := nestedDequeueUpd st g optRIdx
    let activeRings' := nestedActiveRings st g optRIdx
    let sw' : MallocngState :=
      { st with
        nextAllocId := st.nextAllocId + 1
        usageByClass := usage'
        groups := (eraseAt groups_ua gPos).map upd
        activeRings := activeRings' }
    ∀ gx ∈ sw'.groups,
      (gx.sc ≥ 48 ∨ ∀ (hsc : gx.sc < sw'.activeRings.length), gx.groupId ∉ sw'.activeRings[gx.sc]'hsc) →
      gx.prevMeta = 0#64 ∧ gx.nextMeta = 0#64 ∧
      (gx.sc < 48 → gx.availMask = 0#32 ∧ gx.freedMask = 0#32) := by
  dsimp only
  obtain ⟨hgPos, hidx, hdr3, req, off, hsl_free, hinv_w⟩ := hvac
  let g := st.groups[gPos]'hgPos
  let gw : GroupDesc := { g with slots := g.slots.set idx (.userAlloc st.nextAllocId req off) }
  have hwd : withDummyUserAlloc st gPos idx req off =
      { st with nextAllocId := st.nextAllocId + 1, groups := st.groups.set gPos gw } := by
    unfold withDummyUserAlloc; simp [List.getElem?_eq_getElem hgPos, gw, g]
  rw [hwd] at hinv_w
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, h24, _, _, _, _, h29, ⟨_, h30b⟩, _, _⟩ := hinv_w
  dsimp only at h24 h29 h30b
  have hgid_nd : (st.groups.map GroupDesc.groupId).Nodup := by
    rwa [map_set_eq_of_eq GroupDesc.groupId st.groups gPos hgPos gw rfl] at h24
  let pg := st.groups[pPos]'hpPos
  let pg_ua : GroupDesc := { pg with slots := pg.slots.set pidx (.userAlloc st.nextAllocId 0 poff) }
  let groups_ua := st.groups.set pPos pg_ua
  let upd := nestedDequeueUpd st g optRIdx
  let activeRings' := nestedActiveRings st g optRIdx
  let sw' : MallocngState :=
    { st with
      nextAllocId := st.nextAllocId + 1
      usageByClass := usage'
      groups := (eraseAt groups_ua gPos).map upd
      activeRings := activeRings' }
  have hcore : ∀ x,
      (upd x).groupId = x.groupId ∧ (upd x).availMask = x.availMask ∧
      (upd x).freedMask = x.freedMask ∧ (upd x).sc = x.sc := by
    intro x
    cases optRIdx with
    | none => simp [upd, nestedDequeueUpd]
    | some rIdx =>
      dsimp only [upd, nestedDequeueUpd, dequeueGroupMap]; split
      · simp
      · split <;> simp
  have hgPos_u : gPos < groups_ua.length := by simp [groups_ua, hgPos]
  have hua_map_gid : groups_ua.map GroupDesc.groupId = st.groups.map GroupDesc.groupId :=
    map_set_eq_of_eq GroupDesc.groupId st.groups pPos hpPos pg_ua rfl
  have hua_gid_nd : (groups_ua.map GroupDesc.groupId).Nodup := hua_map_gid.symm ▸ hgid_nd
  have hua_g_eq : groups_ua[gPos]'hgPos_u = g := by simp [groups_ua, List.getElem_set_ne hp_ne_g, g]
  obtain ⟨herase_mem_gid0, _⟩ := mem_eraseAt_of_nodup_map hua_gid_nd hgPos_u
  have herase_mem_gid : ∀ y ∈ eraseAt groups_ua gPos, y ∈ groups_ua ∧ y.groupId ≠ g.groupId := by
    intro y hy; simpa [hua_g_eq] using herase_mem_gid0 y hy
  have hua_k_core : ∀ (k : Nat) (hk : k < st.groups.length),
      let u := groups_ua[k]'(by simp [groups_ua, hk])
      let s := st.groups[k]'hk
      u.groupId = s.groupId ∧ u.availMask = s.availMask ∧
      u.freedMask = s.freedMask ∧ u.sc = s.sc := by
    intro k hk
    by_cases hkp : k = pPos
    · subst hkp; simp [groups_ua, pg_ua, pg]
    · simp [groups_ua, List.getElem_set_ne (Ne.symm hkp)]
  intro gx hgx hcond
  obtain ⟨x0, hx0_er, rfl⟩ := List.mem_map.mp hgx
  obtain ⟨hx0_mem, hx0_ne⟩ := herase_mem_gid x0 hx0_er
  obtain ⟨k, hk_u, rfl⟩ := List.getElem_of_mem hx0_mem
  have hk0 : k < st.groups.length := by simpa [groups_ua] using hk_u
  have hk_ne : k ≠ gPos := fun h => by subst h; exact hx0_ne ((hua_k_core k hk0).1)
  have hmem_w : st.groups[k]'hk0 ∈ st.groups.set gPos gw :=
    List.mem_of_getElem (i := k) (h := by simp [hk0]) (by simp [List.getElem_set_ne (Ne.symm hk_ne)])
  have hprev_eq : (groups_ua[k]'hk_u).prevMeta = (st.groups[k]'hk0).prevMeta ∧
      (groups_ua[k]'hk_u).nextMeta = (st.groups[k]'hk0).nextMeta := by
    by_cases hkp : k = pPos
    · subst hkp; simp [groups_ua, pg_ua, pg]
    · simp [groups_ua, List.getElem_set_ne (Ne.symm hkp)]
  rw [(hcore _).1, (hcore _).2.2.2, (hua_k_core k hk0).1, (hua_k_core k hk0).2.2.2] at hcond
  rw [(hcore _).2.1, (hcore _).2.2.1, (hcore _).2.2.2,
      (hua_k_core k hk0).2.1, (hua_k_core k hk0).2.2.1, (hua_k_core k hk0).2.2.2]
  cases optRIdx with
  | none =>
    dsimp only [nestedDequeueUpd, id]
    rw [hprev_eq.1, hprev_eq.2]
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
        have hsc'_lt : (st.groups[k]'hk0).sc < (nestedActiveRings st g (some rIdx)).length := by
          dsimp only [nestedActiveRings]; simp [hsc0]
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
            subst h; exact hx0_ne ((hua_k_core k hk0).1.trans (hget_g.symm.trans hring_r))
          have hin_rest : (st.groups[k]'hk0).groupId ∈ rest :=
            hget_g ▸ hrest_get r hr_g hr_ne
          have hnot_sw' := hnotin hsc'_lt
          dsimp only [nestedActiveRings, g] at hnot_sw' hgetD_ring hsc_eq
          simp only [hsc_eq, List.getElem_set_self, hgetD_ring] at hnot_sw'
          exact hnot_sw' hin_rest
        · have hsc_set : (st.groups[k]'hk0).sc <
              (st.activeRings.set (st.groups[gPos]'hgPos).sc
                (eraseAt (st.activeRings.getD (st.groups[gPos]'hgPos).sc []) rIdx)).length := by
            simp [hsc0]
          have hnot_sw' : (st.groups[k]'hk0).groupId ∉
              (st.activeRings.set (st.groups[gPos]'hgPos).sc
                (eraseAt (st.activeRings.getD (st.groups[gPos]'hgPos).sc []) rIdx))[(st.groups[k]'hk0).sc]'hsc_set :=
            hnotin hsc_set
          rw [List.getElem_set_ne (by dsimp only [g] at hsc_eq; exact Ne.symm hsc_eq)] at hnot_sw'
          exact hnot_sw' hin0
    have hnot_rest : (groups_ua[k]'hk_u).groupId ∉ rest := by
      rw [(hua_k_core k hk0).1]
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
    have hidx_none : rest.idxOf? (groups_ua[k]'hk_u).groupId = none :=
      List.idxOf?_eq_none_iff.mpr hnot_rest
    have hupd_id : nestedDequeueUpd st g (some rIdx) (groups_ua[k]'hk_u) = groups_ua[k]'hk_u := by
      dsimp only [nestedDequeueUpd, dequeueGroupMap]
      rw [hgetD_ring, beq_false_of_ne hx0_ne]
      change (match rest.idxOf? (groups_ua[k]'hk_u).groupId with
        | some j => _ | none => groups_ua[k]'hk_u) = groups_ua[k]'hk_u
      rw [hidx_none]
    change (nestedDequeueUpd st g (some rIdx) (groups_ua[k]'hk_u)).prevMeta = 0#64 ∧
      (nestedDequeueUpd st g (some rIdx) (groups_ua[k]'hk_u)).nextMeta = 0#64 ∧ _
    rw [hupd_id, hprev_eq.1, hprev_eq.2]
    exact h30b _ hmem_w hcond0

end VerifiedLibraries.Mallocng.Pure

end
