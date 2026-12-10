/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeErasePure

/-!
# Pure Nested-Group Parent Witness & Vacated Head-Activation (`NontrivialFreeNestedPure`)

Proves:
1. `getElem_eraseAt_lt` / `getElem_eraseAt_gt`: exact index mapping across `eraseAt`,
2. `vacated_nested_parent_wit`: for an all-free vacated group `g` with `g.mapPages = 0`,
   extracts its unique parent `(pPos, pidx)` (`pPos ≠ gPos`, `g.sc < pg.sc < 48`) and proves
   no other group/slot references `g.groupId`,
3. `activateNewHead_vacated`: lifts `activateNewHead_inv` across `VacatedSlotState` when
   the activated head group's size class differs from the vacated group's size class (`sc ≠ pg.sc`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.Mallocng.Pure

/-! ## 1. Index Mapping Across `eraseAt` -/

theorem getElem_eraseAt_lt {α : Type} (xs : List α) {p i : Nat}
    (hp : p < xs.length) (hi : i < xs.length) (hlt : p < i)
    (hp' : p < (eraseAt xs i).length) :
    (eraseAt xs i)[p]'hp' = xs[p]'hp := by
  induction xs generalizing p i with
  | nil => nomatch hp
  | cons x rest ih =>
    cases i with
    | zero => omega
    | succ i =>
      cases p with
      | zero => simp [eraseAt_succ]
      | succ p =>
        simp only [eraseAt_succ, List.getElem_cons_succ]
        exact ih (Nat.lt_of_succ_lt_succ hp) (Nat.lt_of_succ_lt_succ hi)
          (Nat.lt_of_succ_lt_succ hlt) _

theorem getElem_eraseAt_gt {α : Type} (xs : List α) {p i : Nat}
    (hp : p < xs.length) (hi : i < xs.length) (hgt : i < p)
    (hp' : p - 1 < (eraseAt xs i).length) :
    (eraseAt xs i)[p - 1]'hp' = xs[p]'hp := by
  induction xs generalizing p i with
  | nil => nomatch hp
  | cons x rest ih =>
    cases i with
    | zero =>
      cases p with
      | zero => omega
      | succ p => simp [eraseAt_zero]
    | succ i =>
      cases p with
      | zero => omega
      | succ p =>
        have hp0 : p < rest.length := Nat.lt_of_succ_lt_succ hp
        have hi0 : i < rest.length := Nat.lt_of_succ_lt_succ hi
        have hgt0 : i < p := Nat.lt_of_succ_lt_succ hgt
        have heq := ih hp0 hi0 hgt0 (by rw [eraseAt_length hi0]; omega)
        cases p with
        | zero => omega
        | succ p' =>
          simp only [eraseAt_succ, Nat.add_sub_cancel, List.getElem_cons_succ] at heq ⊢
          exact heq

theorem eraseAt_set_comm {α : Type} (xs : List α) {p i : Nat}
    (hp : p < xs.length) (hi : i < xs.length) (hne : p ≠ i) (a b : α) :
    (eraseAt (xs.set p a) i).set (if p < i then p else p - 1) b =
      eraseAt (xs.set p b) i := by
  have hi_a : i < (xs.set p a).length := by simp [hi]
  have hi_b : i < (xs.set p b).length := by simp [hi]
  apply List.ext_getElem
  · simp [eraseAt_length hi_a, eraseAt_length hi_b]
  · intro n hn1 hn2
    by_cases hlt : p < i
    · by_cases hnp : n = p
      · subst hnp
        have hn_er : n < (eraseAt (xs.set n a) i).length := by simpa using hn1
        have e1 : ((eraseAt (xs.set n a) i).set (if n < i then n else n - 1) b)[n]'hn1 = b := by
          simp [hlt]
        have e2 := getElem_eraseAt_lt (xs.set n b) (by simp [hp]) hi_b hlt hn2
        rw [e1, e2]; simp
      · have hn_ne : (if p < i then p else p - 1) ≠ n := by simp [hlt]; exact Ne.symm hnp
        rw [List.getElem_set_ne hn_ne]
        have hn_er1 : n < (eraseAt (xs.set p a) i).length := by simpa using hn1
        by_cases hng : n < i
        · rw [getElem_eraseAt_lt (xs.set p a) (by simp; omega) hi_a hng hn_er1,
              getElem_eraseAt_lt (xs.set p b) (by simp; omega) hi_b hng hn2]
          simp [List.getElem_set_ne (Ne.symm hnp)]
        · have hng' : i < n + 1 := by omega
          have hn1_lt : n + 1 < xs.length := by
            rw [eraseAt_length hi_b] at hn2; simp at hn2; omega
          have e1 := getElem_eraseAt_gt (xs.set p a) (p := n + 1) (by simp [hn1_lt]) hi_a hng'
            (by simpa using hn_er1)
          have e2 := getElem_eraseAt_gt (xs.set p b) (p := n + 1) (by simp [hn1_lt]) hi_b hng'
            (by simpa using hn2)
          simp only [Nat.add_sub_cancel] at e1 e2
          rw [e1, e2]
          have hnp1 : p ≠ n + 1 := by omega
          simp [List.getElem_set_ne hnp1]
    · have hgt : i < p := by omega
      by_cases hnp : n = p - 1
      · subst hnp
        have e1 : ((eraseAt (xs.set p a) i).set (if p < i then p else p - 1) b)[p - 1]'hn1 = b := by
          simp [hlt]
        have e2 := getElem_eraseAt_gt (xs.set p b) (by simp [hp]) hi_b hgt hn2
        rw [e1, e2]; simp
      · have hn_ne : (if p < i then p else p - 1) ≠ n := by simp [hlt]; exact Ne.symm hnp
        rw [List.getElem_set_ne hn_ne]
        have hn_er1 : n < (eraseAt (xs.set p a) i).length := by simpa using hn1
        by_cases hng : n < i
        · rw [getElem_eraseAt_lt (xs.set p a) (by simp; omega) hi_a hng hn_er1,
              getElem_eraseAt_lt (xs.set p b) (by simp; omega) hi_b hng hn2]
          have hnp0 : p ≠ n := by omega
          simp [List.getElem_set_ne hnp0]
        · have hng' : i < n + 1 := by omega
          have hn1_lt : n + 1 < xs.length := by
            rw [eraseAt_length hi_b] at hn2; simp at hn2; omega
          have e1 := getElem_eraseAt_gt (xs.set p a) (p := n + 1) (by simp [hn1_lt]) hi_a hng'
            (by simpa using hn_er1)
          have e2 := getElem_eraseAt_gt (xs.set p b) (p := n + 1) (by simp [hn1_lt]) hi_b hng'
            (by simpa using hn2)
          simp only [Nat.add_sub_cancel] at e1 e2
          rw [e1, e2]
          have hnp1 : p ≠ n + 1 := by omega
          simp [List.getElem_set_ne hnp1]

/-! ## 2. Unique Parent Witness for Nested Groups (`g.mapPages = 0`) -/

theorem vacated_nested_parent_wit {st : MallocngState} {gPos idx : Nat}
    (hvac : VacatedSlotState st gPos idx)
    (hall : (1#32 <<< idx) +
      ((st.groups[gPos]'hvac.1).freedMask ||| (st.groups[gPos]'hvac.1).availMask) =
      fullSlotMask32 (st.groups[gPos]'hvac.1).lastIdx)
    (hmap0 : (st.groups[gPos]'hvac.1).mapPages = 0) :
    let g := st.groups[gPos]'hvac.1
    ∃ (pPos pidx : Nat) (hpPos : pPos < st.groups.length),
      let pg := st.groups[pPos]'hpPos
      ∃ (hpidx : pidx < pg.slots.length),
        pPos ≠ gPos ∧
        g.parentSlot = some (pg.groupId, pidx) ∧
        (∃ poff : Nat,
          pg.slots[pidx]'hpidx = .nestedGroup g.groupId g.nestedBytes poff ∧
          poff ≤ 255 ∧
          16 * poff + g.nestedBytes + 4 ≤ pg.stride ∧
          g.sc < pg.sc ∧
          pg.sc < 48 ∧
          pidx ≤ pg.activeIdx ∧
          (pg.availMask ||| pg.freedMask).getLsbD pidx = false ∧
          g.groupAddr = pg.slotAddr pidx + BitVec.ofNat 64 (16 * poff) ∧
          (∀ (k : Nat) (hk : k < st.groups.length), k ≠ gPos →
            ∀ (j : Nat) (hj : j < (st.groups[k]'hk).slots.length) (r' o' : Nat),
              (st.groups[k]'hk).slots[j]'hj = .nestedGroup g.groupId r' o' →
              k = pPos ∧ j = pidx)) := by
  obtain ⟨hslots_free, _, _, _⟩ := vacated_all_slots_free hvac hall
  obtain ⟨hgPos, hidx, hdr3, req, off, hsl_free, hinv_w⟩ := hvac
  let g := st.groups[gPos]'hgPos
  let gw : GroupDesc := { g with slots := g.slots.set idx (.userAlloc st.nextAllocId req off) }
  have hwd : withDummyUserAlloc st gPos idx req off =
      { st with nextAllocId := st.nextAllocId + 1, groups := st.groups.set gPos gw } := by
    unfold withDummyUserAlloc; simp [List.getElem?_eq_getElem hgPos, gw, g]
  rw [hwd] at hinv_w
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    h24, _, _, h27, h28, _, _, _, _⟩ := hinv_w
  dsimp only at h24 h27 h28
  have hgid_nd : (st.groups.map GroupDesc.groupId).Nodup := by
    rwa [map_set_eq_of_eq GroupDesc.groupId st.groups gPos hgPos gw rfl] at h24
  have hgw_mem : gw ∈ st.groups.set gPos gw :=
    List.mem_of_getElem (i := gPos) (h := by simp [hgPos]) (by simp)
  have hgw_wf := h27 gw hgw_mem
  have hps_ne_none : g.parentSlot ≠ none := by
    intro hnone
    have hpos : 0 < gw.mapPages := hgw_wf.2.2.2.2.2.2.2.2.2.2.1.mp hnone
    dsimp only [gw, g] at hpos; omega
  cases hps : g.parentSlot with
  | none => exact absurd hps hps_ne_none
  | some pair =>
    obtain ⟨pid, pidx⟩ := pair
    obtain ⟨pg_w, hpg_w_mem, hpg_id, hpidx_lt, preq, poff, hpg_sl⟩ :=
      h28 gw hgw_mem pid pidx hps
    obtain ⟨pPos, hpPos_w, rfl⟩ := List.getElem_of_mem hpg_w_mem
    have hpPos : pPos < st.groups.length := by simpa using hpPos_w
    have hp_ne_g : pPos ≠ gPos := by
      intro hpe; subst hpe
      simp only [List.getElem_set_self] at hpidx_lt hpg_sl
      by_cases hpi : pidx = idx
      · subst hpi; simp [gw] at hpg_sl
      · simp only [gw, List.getElem_set_ne (Ne.symm hpi)] at hpg_sl
        obtain ⟨h3, hfree⟩ := hslots_free pidx (by simpa [gw] using hpidx_lt)
        rw [hfree] at hpg_sl; cases hpg_sl
    simp only [List.getElem_set_ne (Ne.symm hp_ne_g)] at hpg_id hpidx_lt hpg_sl
    subst hpg_id
    let pg := st.groups[pPos]'hpPos
    have hpg_wf := h27 pg (List.mem_of_getElem (i := pPos) (h := by simp [hpPos])
      (by simp [List.getElem_set_ne (Ne.symm hp_ne_g), pg]))
    have hp_slot_wf := hpg_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 pidx hpidx_lt
    dsimp only [pg, gw] at hpg_sl
    rw [hpg_sl] at hp_slot_wf
    obtain ⟨hbit_f, hpg_sc48, hpoff255, hpoff_str, cg, hcg_w, cg1, cg2, _, _, _, cg6, cg7⟩ := hp_slot_wf
    obtain ⟨m, hm_w, rfl⟩ := List.getElem_of_mem hcg_w
    have hm0 : m < st.groups.length := by simpa using hm_w
    have hmg : m = gPos := by
      by_cases h : m = gPos
      · exact h
      · exact nodup_map_getElem_eq hgid_nd hm0 hgPos
          (by simpa [List.getElem_set_ne (Ne.symm h)] using cg1)
    cases hmg
    simp only [List.getElem_set_self, gw] at cg2 cg6 cg7
    subst cg7
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hbit_f
    have hpidx_le_act : pidx ≤ pg.activeIdx := by omega
    refine ⟨pPos, pidx, hpPos, hpidx_lt, hp_ne_g, hps, poff, hpg_sl, hpoff255,
      hpoff_str, cg2, hpg_sc48, hpidx_le_act, hbit_f.1, cg6, ?_⟩
    intro k hk hk_ne j hj r' o' hsl_kj
    have hk_set : k < (st.groups.set gPos gw).length := by simp [hk]
    have hk_eq_w : (st.groups.set gPos gw)[k]'hk_set = st.groups[k]'hk := by
      simp [List.getElem_set_ne (Ne.symm hk_ne)]
    have hk_mem_w : st.groups[k]'hk ∈ st.groups.set gPos gw :=
      hk_eq_w ▸ List.getElem_mem hk_set
    have hk_wf := h27 _ hk_mem_w
    have hkj_wf := hk_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 j hj
    rw [hsl_kj] at hkj_wf
    obtain ⟨_, _, _, _, cg', hcg'_w, cg'1, _, _, cg'4, _, _, _⟩ := hkj_wf
    obtain ⟨n, hn_w, rfl⟩ := List.getElem_of_mem hcg'_w
    have hn0 : n < st.groups.length := by simpa using hn_w
    have hng : n = gPos := by
      by_cases h : n = gPos
      · exact h
      · exact nodup_map_getElem_eq hgid_nd hn0 hgPos
          (by simpa [List.getElem_set_ne (Ne.symm h)] using cg'1)
    cases hng
    simp only [List.getElem_set_self, gw, g] at cg'4
    have heq_ps : some ((st.groups[k]'hk).groupId, j) = some (pg.groupId, pidx) :=
      cg'4.symm.trans hps
    injection heq_ps with hpair
    have hid_eq : (st.groups[k]'hk).groupId = pg.groupId := congrArg Prod.fst hpair
    have hj_eq : j = pidx := congrArg Prod.snd hpair
    exact ⟨nodup_map_getElem_eq hgid_nd hk hpPos hid_eq, hj_eq⟩

private theorem findSome_set_groupAllocHit (gs : List GroupDesc) (i : Nat)
    (hi : i < gs.length) (g' : GroupDesc)
    (hhit : ∀ aid, groupAllocHit g' aid = groupAllocHit (gs[i]'hi) aid) (aid : Nat) :
    (gs.set i g').findSome? (groupAllocHit · aid) = gs.findSome? (groupAllocHit · aid) := by
  induction gs generalizing i with
  | nil => nomatch hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.findSome?_cons]
      have h0 : groupAllocHit g' aid = groupAllocHit x aid := hhit aid
      rw [h0]
    | succ i =>
      simp only [List.set_cons_succ, List.findSome?_cons]
      rw [ih i (Nat.lt_of_succ_lt_succ hi) hhit]

private theorem list_set_comm {α : Type} (xs : List α) {i j : Nat} (hne : i ≠ j) (x y : α) :
    (xs.set i x).set j y = (xs.set j y).set i x := by
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    by_cases hkj : k = j
    · subst hkj
      rw [List.getElem_set_self, List.getElem_set_ne hne, List.getElem_set_self]
    · rw [List.getElem_set_ne (Ne.symm hkj)]
      by_cases hki : k = i
      · subst hki; simp
      · simp [List.getElem_set_ne (Ne.symm hki), List.getElem_set_ne (Ne.symm hkj)]

theorem activateNewHead_vacated {st : MallocngState} {pPos pidx : Nat}
    (hvac : VacatedSlotState st pPos pidx)
    {sc hPos : Nat}
    (hsc : sc < 48)
    (hhPos : hPos < st.groups.length)
    (hne_pos : hPos ≠ pPos)
    {gid : Nat} {rest : List Nat}
    (hring : st.activeRings[sc]? = some (gid :: rest))
    (hgid : (st.groups[hPos]'hhPos).groupId = gid)
    (hav0 : (st.groups[hPos]'hhPos).availMask = 0#32) :
    let hg := st.groups[hPos]'hhPos
    let st' := activateHeadGroupState st hPos hg.activeIdx
    VacatedSlotState st' pPos pidx ∧
    (∃ (hp' : pPos < st'.groups.length), st'.groups[pPos]'hp' = st.groups[pPos]'hvac.1) ∧
    st'.allocTable = st.allocTable ∧
    st'.metaAreas = st.metaAreas ∧
    st'.freeMetaRing = st.freeMetaRing ∧
    st'.groups.map GroupDesc.metaAddr = st.groups.map GroupDesc.metaAddr ∧
    (st'.groups.map GroupDesc.physBytes).sum = (st.groups.map GroupDesc.physBytes).sum := by
  dsimp only
  obtain ⟨hpPos, hpidx, hdr3, req, off, hsl_free, hinv_w⟩ := hvac
  let hg := st.groups[hPos]'hhPos
  let pg := st.groups[pPos]'hpPos
  let pw : GroupDesc := { pg with slots := pg.slots.set pidx (.userAlloc st.nextAllocId req off) }
  let sw := withDummyUserAlloc st pPos pidx req off
  have hsw_eq : sw = { st with nextAllocId := st.nextAllocId + 1, groups := st.groups.set pPos pw } := by
    unfold sw withDummyUserAlloc; simp [List.getElem?_eq_getElem hpPos, pw, pg]
  have hhPos_sw : hPos < sw.groups.length := by rw [hsw_eq]; simp [hhPos]
  have hsw_h : sw.groups[hPos]'hhPos_sw = hg := by
    simp [hsw_eq, List.getElem_set_ne (Ne.symm hne_pos), hg]
  have hring_sw : sw.activeRings[sc]? = some (gid :: rest) := by rw [hsw_eq]; exact hring
  have hgid_sw : (sw.groups[hPos]'hhPos_sw).groupId = gid := by rw [hsw_h]; exact hgid
  have hav0_sw : (sw.groups[hPos]'hhPos_sw).availMask = 0#32 := by rw [hsw_h]; exact hav0
  obtain ⟨hinv_act, _, _, _, _, _⟩ :=
    activateNewHead_inv hinv_w hsc hhPos_sw hring_sw hgid_sw hav0_sw
  let st' := activateHeadGroupState st hPos hg.activeIdx
  let hg' : GroupDesc :=
    { hg with
      activeIdx := hg.activeIdx
      availMask := fullSlotMask32 hg.activeIdx &&& hg.freedMask
      freedMask := hg.freedMask &&& (0#32 - (2#32 <<< BitVec.ofNat 32 hg.activeIdx)) }
  have hst'_eq : st' = { st with groups := st.groups.set hPos hg' } := by
    unfold st' activateHeadGroupState; simp [List.getElem?_eq_getElem hhPos, hg', hg]
  have hp'_lt : pPos < st'.groups.length := by rw [hst'_eq]; simp [hpPos]
  have hst'_p : st'.groups[pPos]'hp'_lt = pg := by
    simp [hst'_eq, List.getElem_set_ne hne_pos, pg]
  have hpidx' : pidx < (st'.groups[pPos]'hp'_lt).slots.length := by rw [hst'_p]; exact hpidx
  have hsl_free' : (st'.groups[pPos]'hp'_lt).slots[pidx]'hpidx' = .free (some hdr3) := by
    simpa [hst'_p] using hsl_free
  have hcomm : withDummyUserAlloc st' pPos pidx req off =
      activateHeadGroupState sw hPos (sw.groups[hPos]'hhPos_sw).activeIdx := by
    rw [hsw_h]
    unfold withDummyUserAlloc activateHeadGroupState
    rw [List.getElem?_eq_getElem hp'_lt, hst'_p, hsw_eq]
    dsimp only
    rw [List.getElem?_eq_getElem (by simp [hhPos] : hPos < (st.groups.set pPos pw).length)]
    simp only [List.getElem_set_ne (Ne.symm hne_pos), hst'_eq]
    congr 1
    exact list_set_comm st.groups hne_pos hg' pw
  have hinv_st'_w : MallocngStateInv (withDummyUserAlloc st' pPos pidx req off) := by
    rw [hcomm]; exact hinv_act
  have hmeta : st'.groups.map GroupDesc.metaAddr = st.groups.map GroupDesc.metaAddr := by
    rw [hst'_eq]; exact map_set_eq_of_eq GroupDesc.metaAddr st.groups hPos hhPos hg' rfl
  have hphys : (st'.groups.map GroupDesc.physBytes).sum = (st.groups.map GroupDesc.physBytes).sum := by
    rw [hst'_eq]; exact congrArg List.sum (map_set_eq_of_eq GroupDesc.physBytes st.groups hPos hhPos hg' rfl)
  have htab : st'.allocTable = st.allocTable := by
    funext aid
    rw [hst'_eq]; unfold MallocngState.allocTable; dsimp only
    rw [findSome_set_groupAllocHit st.groups hPos hhPos hg' (fun _ => rfl) aid]
  exact ⟨⟨hp'_lt, hpidx', hdr3, req, off, hsl_free', hinv_st'_w⟩,
    ⟨hp'_lt, hst'_p⟩,
    htab,
    by change st'.metaAreas = _; rw [hst'_eq],
    by change st'.freeMetaRing = _; rw [hst'_eq],
    hmeta,
    hphys⟩

end VerifiedLibraries.Mallocng.Pure

end
