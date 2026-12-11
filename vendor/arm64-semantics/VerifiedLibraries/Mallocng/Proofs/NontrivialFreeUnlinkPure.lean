/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeSlotPure

/-!
# Pure `eraseAt`, All-Free Slot & Ring-Membership Lemmas (`NontrivialFreeUnlinkPure`)

Proves:
1. `eraseAt` (`xs.take i ++ xs.drop (i + 1)`, matching `sepList_extract` definitionally) and
   structural sublist / `Nodup` / `find?` / `sum` lemmas,
2. `vacated_all_slots_free`: when `(1#32 <<< idx) + (g.freedMask ||| g.availMask) = fullSlotMask32 g.lastIdx`
   under `VacatedSlotState st gPos idx`, every slot of `g` is `.free _`, `userAllocIds g = []`,
   `groupAllocHit g aid = none`, and no child group has `parentSlot = some (g.groupId, _)`,
3. Ring-membership characterization (`vacated_ring_cases`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.Mallocng.Pure

/-! ## 1. `eraseAt` (`xs.take i ++ xs.drop (i + 1)`) Helpers -/

def eraseAt {α : Type} (xs : List α) (i : Nat) : List α :=
  xs.take i ++ xs.drop (i + 1)

@[simp] theorem eraseAt_nil {α : Type} (i : Nat) : eraseAt ([] : List α) i = [] := by
  simp [eraseAt]

@[simp] theorem eraseAt_zero {α : Type} (x : α) (xs : List α) :
    eraseAt (x :: xs) 0 = xs := by
  simp [eraseAt]

@[simp] theorem eraseAt_succ {α : Type} (x : α) (xs : List α) (i : Nat) :
    eraseAt (x :: xs) (i + 1) = x :: eraseAt xs i := by
  simp [eraseAt]

theorem eraseAt_sublist {α : Type} (xs : List α) (i : Nat) :
    (eraseAt xs i).Sublist xs := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp [List.Sublist.cons _ (List.Sublist.refl xs)]
    | succ i =>
      rw [eraseAt_succ]
      exact List.Sublist.cons_cons x (ih i)

theorem eraseAt_nodup {α : Type} {xs : List α} (hnd : xs.Nodup) (i : Nat) :
    (eraseAt xs i).Nodup :=
  hnd.sublist (eraseAt_sublist xs i)

theorem flatMap_eraseAt_sublist {α β : Type} (f : α → List β) (xs : List α) (i : Nat) :
    ((eraseAt xs i).flatMap f).Sublist (xs.flatMap f) := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [eraseAt_zero, List.flatMap_cons]
      exact List.sublist_append_right (f x) (xs.flatMap f)
    | succ i =>
      simp only [eraseAt_succ, List.flatMap_cons]
      exact List.Sublist.append (List.Sublist.refl (f x)) (ih i)

theorem eraseAt_map {α β : Type} (f : α → β) (xs : List α) (i : Nat) :
    (eraseAt xs i).map f = eraseAt (xs.map f) i := by
  simp [eraseAt, List.map_take, List.map_drop]

theorem eraseAt_length {α : Type} {xs : List α} {i : Nat} (hi : i < xs.length) :
    (eraseAt xs i).length = xs.length - 1 := by
  simp [eraseAt]; omega

theorem eraseAt_sum {α : Type} (f : α → Nat) {xs : List α} {i : Nat} (hi : i < xs.length) :
    ((eraseAt xs i).map f).sum + f (xs[i]'hi) = (xs.map f).sum := by
  induction xs generalizing i with
  | nil => nomatch hi
  | cons x xs ih =>
    cases i with
    | zero => simp [Nat.add_comm]
    | succ i =>
      have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
      simp only [eraseAt_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
      have h := ih hi'
      omega

theorem mem_eraseAt_of_nodup_map {α β : Type} {f : α → β} {xs : List α}
    (hnd : (xs.map f).Nodup) {i : Nat} (hi : i < xs.length) :
    (∀ y ∈ eraseAt xs i, y ∈ xs ∧ f y ≠ f (xs[i]'hi)) ∧
    (∀ (k : Nat) (hk : k < xs.length), k ≠ i → xs[k]'hk ∈ eraseAt xs i) := by
  induction xs generalizing i with
  | nil => nomatch hi
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hx_not, hnd_xs⟩ := hnd
    cases i with
    | zero =>
      simp only [eraseAt_zero, List.getElem_cons_zero]
      refine ⟨fun y hy => ⟨List.mem_cons_of_mem x hy, fun heq => hx_not (heq ▸ List.mem_map_of_mem hy)⟩, ?_⟩
      intro k hk hne
      cases k with
      | zero => exact absurd rfl hne
      | succ k => exact List.getElem_mem (Nat.lt_of_succ_lt_succ hk)
    | succ i =>
      have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
      obtain ⟨ih1, ih2⟩ := ih hnd_xs hi'
      simp only [eraseAt_succ, List.getElem_cons_succ]
      refine ⟨?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact ⟨List.mem_cons_self, fun heq => hx_not (heq ▸ List.mem_map_of_mem (List.getElem_mem hi'))⟩
        · obtain ⟨hm, hne⟩ := ih1 y hy'
          exact ⟨List.mem_cons_of_mem x hm, hne⟩
      · intro k hk hne
        cases k with
        | zero => simp
        | succ k =>
          have hk' : k < xs.length := Nat.lt_of_succ_lt_succ hk
          have hne' : k ≠ i := fun h => hne (congrArg Nat.succ h)
          exact List.mem_cons_of_mem x (ih2 k hk' hne')

theorem drop_one_eraseAt_mem {α : Type} {xs : List α} {i : Nat}
    {elem : α} (hm : elem ∈ (eraseAt xs i).drop 1) :
    elem ∈ xs.drop 1 := by
  cases xs with
  | nil => simp at hm
  | cons a rest =>
    cases i with
    | zero =>
      simp only [eraseAt_zero] at hm
      exact List.mem_of_mem_drop hm
    | succ i =>
      simp only [eraseAt_succ, List.drop_succ_cons, List.drop_zero] at hm ⊢
      exact (eraseAt_sublist rest i).subset hm

theorem find_set_metaAddr_pub (groups : List GroupDesc) (gPos : Nat) (hgPos : gPos < groups.length)
    (gw : GroupDesc) (hid : gw.groupId = (groups[gPos]'hgPos).groupId)
    (hma : gw.metaAddr = (groups[gPos]'hgPos).metaAddr) (id : Nat) :
    (match (groups.set gPos gw).find? (fun x => x.groupId == id) with
     | some x => x.metaAddr | none => 0#64) =
    (match groups.find? (fun x => x.groupId == id) with
     | some x => x.metaAddr | none => 0#64) := by
  induction groups generalizing gPos with
  | nil => nomatch hgPos
  | cons x xs ih =>
    cases gPos with
    | zero =>
      simp only [List.getElem_cons_zero] at hid hma
      simp only [List.set_cons_zero, List.find?_cons, hid]
      cases x.groupId == id
      · rfl
      · exact hma
    | succ gPos =>
      simp only [List.set_cons_succ, List.find?_cons]
      cases x.groupId == id
      · exact ih gPos (Nat.lt_of_succ_lt_succ hgPos) hid hma
      · rfl

theorem find_eraseAt_metaAddr (groups : List GroupDesc) (gPos : Nat) (hgPos : gPos < groups.length)
    (id : Nat) (hne : id ≠ (groups[gPos]'hgPos).groupId) :
    (match (eraseAt groups gPos).find? (fun x => x.groupId == id) with
     | some x => x.metaAddr | none => 0#64) =
    (match groups.find? (fun x => x.groupId == id) with
     | some x => x.metaAddr | none => 0#64) := by
  induction groups generalizing gPos with
  | nil => nomatch hgPos
  | cons x xs ih =>
    cases gPos with
    | zero =>
      simp only [eraseAt_zero, List.find?_cons]
      have hne' : (x.groupId == id) = false := beq_false_of_ne (Ne.symm hne)
      rw [hne']
    | succ gPos =>
      have hgPos' : gPos < xs.length := Nat.lt_of_succ_lt_succ hgPos
      simp only [eraseAt_succ, List.find?_cons]
      cases x.groupId == id
      · exact ih gPos hgPos' hne
      · rfl

theorem find_map_upd_metaAddr (groups : List GroupDesc) (upd : GroupDesc → GroupDesc)
    (hpreserve : ∀ x, (upd x).groupId = x.groupId ∧ (upd x).metaAddr = x.metaAddr) (id : Nat) :
    (match (groups.map upd).find? (fun x => x.groupId == id) with
     | some x => x.metaAddr | none => 0#64) =
    (match groups.find? (fun x => x.groupId == id) with
     | some x => x.metaAddr | none => 0#64) := by
  induction groups with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.find?_cons, (hpreserve x).1]
    cases x.groupId == id
    · exact ih
    · exact (hpreserve x).2

theorem findSome_eraseAt_eq {α β : Type} (f : α → Option β) (xs : List α)
    (i : Nat) (hi : i < xs.length) (hnone : f (xs[i]'hi) = none) :
    (eraseAt xs i).findSome? f = xs.findSome? f := by
  induction xs generalizing i with
  | nil => nomatch hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hnone
      simp only [eraseAt_zero, List.findSome?_cons, hnone]
    | succ i =>
      have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
      simp only [eraseAt_succ, List.findSome?_cons]
      cases f x with
      | none => exact ih i hi' hnone
      | some v => rfl

/-! ## 2. All-Free Characterization (`vacated_all_slots_free`) & Ring Membership -/

theorem add_eq_or_one_shift32 {idx : Nat} {m : BitVec 32}
    (hidx : idx < 32) (hfalse : m.getLsbD idx = false) :
    (1#32 <<< idx) + m = (1#32 <<< idx) ||| m := by
  apply BitVec.add_eq_or_of_and_eq_zero
  apply BitVec.eq_of_getLsbD_eq
  intro i _hi
  simp only [BitVec.getLsbD_and, getLsbD_one_shift32 hidx i, BitVec.getLsbD_zero]
  by_cases heq : i = idx
  · subst heq; simp [hfalse]
  · simp [heq]

theorem vacated_all_slots_free {st : MallocngState} {gPos idx : Nat}
    (hvac : VacatedSlotState st gPos idx)
    (hall : (1#32 <<< idx) +
      ((st.groups[gPos]'hvac.1).freedMask ||| (st.groups[gPos]'hvac.1).availMask) =
      fullSlotMask32 (st.groups[gPos]'hvac.1).lastIdx) :
    let g := st.groups[gPos]'hvac.1
    (∀ (j : Nat) (hj : j < g.slots.length), ∃ h3, g.slots[j]'hj = .free h3) ∧
    userAllocIds g = [] ∧
    (∀ aid, groupAllocHit g aid = none) ∧
    (∀ cg ∈ st.groups, ∀ j, cg.parentSlot ≠ some (g.groupId, j)) := by
  obtain ⟨hgPos, hidx, hdr3, req, off, hsl_free, hinv_w⟩ := hvac
  obtain ⟨_, _, _, _, _, hidx_le_act, hact_le_last, hlast32, hsl_len, hav_f, hfm_f, _⟩ :=
    VacatedSlotState.groupWf_wit ⟨hgPos, hidx, hdr3, req, off, hsl_free, hinv_w⟩
  let g := st.groups[gPos]'hgPos
  let gw : GroupDesc := { g with slots := g.slots.set idx (.userAlloc st.nextAllocId req off) }
  have hwd : withDummyUserAlloc st gPos idx req off =
      { st with nextAllocId := st.nextAllocId + 1, groups := st.groups.set gPos gw } := by
    unfold withDummyUserAlloc; simp [List.getElem?_eq_getElem hgPos, gw, g]
  rw [hwd] at hinv_w
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hgid_nd_w, _, _, h27, h28, _, _, _, _⟩ := hinv_w
  dsimp only at hgid_nd_w h27 h28
  have hgid_nd : (st.groups.map GroupDesc.groupId).Nodup := by
    rwa [map_set_eq_of_eq GroupDesc.groupId st.groups gPos hgPos gw rfl] at hgid_nd_w
  have hgw_mem : gw ∈ st.groups.set gPos gw :=
    List.mem_of_getElem (i := gPos) (h := by simp [hgPos]) (by simp)
  have hgw_wf := h27 gw hgw_mem
  have hor_comm : g.freedMask ||| g.availMask = g.availMask ||| g.freedMask := BitVec.or_comm _ _
  have hor_false : (g.availMask ||| g.freedMask).getLsbD idx = false := by
    dsimp only [g]; rw [BitVec.getLsbD_or, hav_f, hfm_f]; rfl
  have hidx32 : idx < 32 := by omega
  have hor_full : (1#32 <<< idx) ||| (g.availMask ||| g.freedMask) = fullSlotMask32 g.lastIdx := by
    rw [← add_eq_or_one_shift32 hidx32 hor_false, ← hor_comm]
    exact hall
  have hslots_free : ∀ (j : Nat) (hj : j < g.slots.length), ∃ h3, g.slots[j]'hj = .free h3 := by
    intro j hj
    by_cases hji : j = idx
    · subst hji; exact ⟨some hdr3, hsl_free⟩
    · have hj_le : j ≤ g.lastIdx := by dsimp only [g] at hj ⊢; omega
      have hlast32_g : g.lastIdx < 32 := hlast32
      have hbit_full : (fullSlotMask32 g.lastIdx).getLsbD j = true := by
        rw [fullSlotMask32_getLsbD hlast32_g j, decide_eq_true_eq]
        exact hj_le
      rw [← hor_full, BitVec.getLsbD_or, getLsbD_one_shift32 hidx32 j] at hbit_full
      simp only [hji, decide_false, Bool.false_or] at hbit_full
      have hj_gw : j < gw.slots.length := by simpa [gw, g] using hj
      have hsl_spec := hgw_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 j hj_gw
      have hgw_j : gw.slots[j]'hj_gw = g.slots[j]'hj := by
        simp [gw, g, List.getElem_set_ne (Ne.symm hji)]
      rw [hgw_j] at hsl_spec
      dsimp only [gw] at hsl_spec
      cases hsl_eq : g.slots[j]'hj with
      | free h3 => exact ⟨h3, rfl⟩
      | userAlloc _ _ _ =>
        rw [hsl_eq] at hsl_spec
        simp [hbit_full] at hsl_spec
      | nestedGroup _ _ _ =>
        rw [hsl_eq] at hsl_spec
        simp [hbit_full] at hsl_spec
  have hua_nil : userAllocIds g = [] := by
    unfold userAllocIds
    rw [List.filterMap_eq_nil_iff]
    intro sl hsl
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsl
    obtain ⟨h3, heq⟩ := hslots_free j hj
    rw [heq]
  have hhit_none : ∀ aid, groupAllocHit g aid = none := by
    intro aid
    unfold groupAllocHit
    rw [List.findSome?_eq_none_iff]
    intro ⟨sl, i⟩ hmem_z
    rw [List.mem_zipIdx_iff_getElem?] at hmem_z
    obtain ⟨hi_lt, hget⟩ := List.getElem?_eq_some_iff.mp hmem_z
    obtain ⟨h3, hfree⟩ := hslots_free i hi_lt
    rw [hfree] at hget; cases hget
    rfl
  have hno_child : ∀ cg ∈ st.groups, ∀ j, cg.parentSlot ≠ some (g.groupId, j) := by
    intro cg hcg j hp
    obtain ⟨cIdx, hcIdx, rfl⟩ := List.getElem_of_mem hcg
    have hc_mem_w : (if cIdx = gPos then gw else st.groups[cIdx]'hcIdx) ∈ st.groups.set gPos gw := by
      by_cases hce : cIdx = gPos
      · subst hce; simp [hgw_mem]
      · exact List.mem_of_getElem (i := cIdx) (h := by simp [hcIdx])
          (by simp [List.getElem_set_ne (Ne.symm hce), hce])
    have hp_w : (if cIdx = gPos then gw else st.groups[cIdx]'hcIdx).parentSlot = some (g.groupId, j) := by
      split <;> subst_vars <;> exact hp
    obtain ⟨pg, hpg_w, hpg_id, hj_lt, preq, poff, hpg_sl⟩ := h28 _ hc_mem_w g.groupId j hp_w
    obtain ⟨pPos, hpPos_w, rfl⟩ := List.getElem_of_mem hpg_w
    have hpPos : pPos < st.groups.length := by simpa using hpPos_w
    have hp_eq_g : pPos = gPos := by
      by_cases hpe : pPos = gPos
      · exact hpe
      · have hid : (st.groups[pPos]'hpPos).groupId = g.groupId := by
          simpa [List.getElem_set_ne (Ne.symm hpe)] using hpg_id
        exact nodup_map_getElem_eq hgid_nd hpPos hgPos hid
    subst hp_eq_g
    simp only [List.getElem_set_self] at hj_lt hpg_sl
    by_cases hji : j = idx
    · subst hji; simp [gw] at hpg_sl
    · simp only [gw, List.getElem_set_ne (Ne.symm hji)] at hpg_sl
      obtain ⟨h3, hfree⟩ := hslots_free j (by simpa [gw] using hj_lt)
      dsimp only [g] at hfree
      rw [hfree] at hpg_sl; cases hpg_sl
  exact ⟨hslots_free, hua_nil, hhit_none, hno_child⟩

theorem vacated_ring_cases {st : MallocngState} {gPos idx : Nat}
    (hvac : VacatedSlotState st gPos idx)
    (hsc : (st.groups[gPos]'hvac.1).sc < 48) :
    let g := st.groups[gPos]'hvac.1
    ∃ (hsc_len : g.sc < st.activeRings.length),
      let ring := st.activeRings[g.sc]'hsc_len
      let ringAddrs := ring.map fun gid =>
        match st.groups.find? (fun x => x.groupId == gid) with
        | some x => x.metaAddr | none => 0#64
      (∀ (i : Nat) (hi : i < ringAddrs.length), ringAddrs[i]'hi ≠ 0#64) ∧
      (g.nextMeta = 0#64 → g.prevMeta = 0#64 ∧ g.groupId ∉ ring) ∧
      (g.nextMeta ≠ 0#64 →
        ∃ (rIdx : Nat) (hrIdx : rIdx < ring.length),
          ring[rIdx]'hrIdx = g.groupId ∧
          g.prevMeta = ringPrev ringAddrs rIdx ∧
          g.nextMeta = ringNext ringAddrs rIdx ∧
          (g.nextMeta = g.metaAddr → ring = [g.groupId] ∧ rIdx = 0)) := by
  obtain ⟨hgPos, hidx, hdr3, req, off, hsl_free, hinv_w⟩ := hvac
  let g := st.groups[gPos]'hgPos
  let gw : GroupDesc := { g with slots := g.slots.set idx (.userAlloc st.nextAllocId req off) }
  have hwd : withDummyUserAlloc st gPos idx req off =
      { st with nextAllocId := st.nextAllocId + 1, groups := st.groups.set gPos gw } := by
    unfold withDummyUserAlloc; simp [List.getElem?_eq_getElem hgPos, gw, g]
  rw [hwd] at hinv_w
  obtain ⟨_, _, _, _, _, _, _, h8, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    h24, h25, _, h27, _, h29, ⟨_, h30b⟩, _, _⟩ := hinv_w
  dsimp only at h8 h24 h25 h27 h29 h30b
  have hgid_nd : (st.groups.map GroupDesc.groupId).Nodup := by
    rwa [map_set_eq_of_eq GroupDesc.groupId st.groups gPos hgPos gw rfl] at h24
  have hmeta_nd : (st.groups.map GroupDesc.metaAddr).Nodup := by
    rwa [map_set_eq_of_eq GroupDesc.metaAddr st.groups gPos hgPos gw rfl] at h25
  have hsc_len : g.sc < st.activeRings.length := by dsimp only [g]; omega
  refine ⟨hsc_len, ?_⟩
  let ring := st.activeRings[g.sc]'hsc_len
  let ringAddrs := ring.map fun gid =>
    match st.groups.find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64
  obtain ⟨rn1, rn2, _, rn4⟩ := h29 g.sc hsc_len
  have hgw_mem : gw ∈ st.groups.set gPos gw :=
    List.mem_of_getElem (i := gPos) (h := by simp [hgPos]) (by simp)
  have hfind_eq : ring.map (fun gid =>
      match (st.groups.set gPos gw).find? (fun x => x.groupId == gid) with
      | some x => x.metaAddr | none => 0#64) = ringAddrs := by
    apply List.map_congr_left; intro id _
    exact find_set_metaAddr_pub st.groups gPos hgPos gw rfl rfl id
  have hr_lookup : ∀ (i : Nat) (hi : i < ring.length),
      ∃ (k : Nat) (hk : k < st.groups.length),
        (st.groups[k]'hk).groupId = ring[i]'hi ∧
        ringAddrs[i]'(by simp [ringAddrs, hi]) = (st.groups[k]'hk).metaAddr ∧
        (st.groups[k]'hk).metaAddr ≠ 0#64 := by
    intro i hi
    obtain ⟨gx, hgx, e1, _⟩ := rn2 (ring[i]'hi) (List.getElem_mem hi)
    obtain ⟨k, hk_w, rfl⟩ := List.getElem_of_mem hgx
    have hk : k < st.groups.length := by simpa using hk_w
    have he1 : (st.groups[k]'hk).groupId = ring[i]'hi := by
      by_cases hkg : k = gPos
      · subst hkg; simpa [gw, g] using e1
      · simpa [List.getElem_set_ne (Ne.symm hkg)] using e1
    have hwf_k := h27 _ (List.getElem_mem hk_w)
    have hma_ne : (st.groups[k]'hk).metaAddr ≠ 0#64 := by
      by_cases hkg : k = gPos
      · subst hkg; simpa [gw, g] using hwf_k.2.1
      · simpa [List.getElem_set_ne (Ne.symm hkg)] using hwf_k.2.1
    have hfind_k : st.groups.find? (fun x => x.groupId == ring[i]'hi) = some (st.groups[k]'hk) := by
      rw [List.find?_eq_some_iff_append]
      refine ⟨by simp [he1], st.groups.take k, st.groups.drop (k + 1), ?_, ?_⟩
      · have hsplit := (List.take_append_drop k st.groups).symm
        rw [List.drop_eq_getElem_cons hk] at hsplit
        exact hsplit
      · intro y hy
        rw [Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne]
        intro heq_y
        have hnd_split : ((st.groups.take k ++ st.groups.drop k).map GroupDesc.groupId).Nodup := by
          simpa [List.take_append_drop] using hgid_nd
        rw [List.map_append, List.nodup_append] at hnd_split
        have hin_drop : st.groups[k]'hk ∈ st.groups.drop k := by
          rw [List.drop_eq_getElem_cons hk]; exact List.mem_cons_self
        exact hnd_split.2.2 _ (List.mem_map_of_mem hy) _ (List.mem_map_of_mem hin_drop)
          (heq_y.trans he1.symm)
    exact ⟨k, hk, he1, by simp [ringAddrs, hfind_k], hma_ne⟩
  have hra_ne0 : ∀ (i : Nat) (hi : i < ringAddrs.length), ringAddrs[i]'hi ≠ 0#64 := by
    intro i hi
    obtain ⟨k, hk, _, ema, hne⟩ := hr_lookup i (by simpa [ringAddrs] using hi)
    exact ema ▸ hne
  refine ⟨hra_ne0, ?_, ?_⟩
  · intro hn0
    have hnotin : g.groupId ∉ ring := by
      intro hin
      obtain ⟨rIdx, hrIdx, hget⟩ := List.getElem_of_mem hin
      have ⟨_, hn_eq⟩ := rn4 rIdx hrIdx gw hgw_mem (by simpa [gw, g] using hget.symm)
      change gw.nextMeta = ringNext (ring.map fun gid =>
        match (st.groups.set gPos gw).find? (fun x => x.groupId == gid) with
        | some x => x.metaAddr | none => 0#64) rIdx at hn_eq
      rw [hfind_eq] at hn_eq
      have hrl : ringAddrs.length = ring.length := List.length_map _
      have hpos : 0 < ringAddrs.length := hrl ▸ Nat.zero_lt_of_lt hrIdx
      have hne_emp : ringAddrs.isEmpty = false := by
        cases h : ringAddrs with
        | nil => rw [h] at hpos; cases hpos
        | cons _ _ => rfl
      have hmod : (rIdx + 1) % ringAddrs.length < ringAddrs.length := Nat.mod_lt _ hpos
      have hn_val : g.nextMeta = ringAddrs[(rIdx + 1) % ringAddrs.length]'hmod := by
        simpa [gw, ringNext, hne_emp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmod] using hn_eq
      exact hra_ne0 _ hmod (hn_val.symm.trans hn0)
    exact ⟨(h30b gw hgw_mem (Or.inr fun _ => hnotin)).1, hnotin⟩
  · intro hne0
    have hin : g.groupId ∈ ring := by
      by_cases h : g.groupId ∈ ring
      · exact h
      · exact absurd (h30b gw hgw_mem (Or.inr fun _ => h)).2.1 hne0
    obtain ⟨rIdx, hrIdx, hget⟩ := List.getElem_of_mem hin
    have ⟨hp_eq, hn_eq⟩ := rn4 rIdx hrIdx gw hgw_mem (by simpa [gw, g] using hget.symm)
    change gw.prevMeta = ringPrev (ring.map fun gid =>
      match (st.groups.set gPos gw).find? (fun x => x.groupId == gid) with
      | some x => x.metaAddr | none => 0#64) rIdx at hp_eq
    change gw.nextMeta = ringNext (ring.map fun gid =>
      match (st.groups.set gPos gw).find? (fun x => x.groupId == gid) with
      | some x => x.metaAddr | none => 0#64) rIdx at hn_eq
    rw [hfind_eq] at hp_eq hn_eq
    refine ⟨rIdx, hrIdx, hget, hp_eq, hn_eq, fun hself => ?_⟩
    have hrl : ringAddrs.length = ring.length := List.length_map _
    have hpos : 0 < ringAddrs.length := hrl ▸ Nat.zero_lt_of_lt hrIdx
    have hne_emp : ringAddrs.isEmpty = false := by
      cases h : ringAddrs with
      | nil => rw [h] at hpos; cases hpos
      | cons _ _ => rfl
    have hmod : (rIdx + 1) % ringAddrs.length < ringAddrs.length := Nat.mod_lt _ hpos
    have hmod_r : (rIdx + 1) % ringAddrs.length < ring.length := hrl ▸ hmod
    have hn_val : g.nextMeta = ringAddrs[(rIdx + 1) % ringAddrs.length]'hmod := by
      simpa [gw, ringNext, hne_emp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmod] using hn_eq
    obtain ⟨k1, hk1, eid1, ema1, _⟩ := hr_lookup ((rIdx + 1) % ringAddrs.length) hmod_r
    have hk1_eq : k1 = gPos :=
      nodup_map_getElem_eq hmeta_nd hk1 hgPos (ema1.symm.trans (hn_val.symm.trans hself))
    subst hk1_eq
    have hr_eq : ring[(rIdx + 1) % ringAddrs.length]'hmod_r = ring[rIdx]'hrIdx :=
      eid1.symm.trans hget.symm
    have hnd_r : (ring.map id).Nodup := by simpa using rn1
    have idx_eq : (rIdx + 1) % ringAddrs.length = rIdx :=
      nodup_map_getElem_eq hnd_r hmod_r hrIdx (by simpa using hr_eq)
    have hlen1 : ring.length = 1 := by
      rw [hrl] at idx_eq
      by_cases hlt : rIdx + 1 < ring.length
      · rw [Nat.mod_eq_of_lt hlt] at idx_eq; omega
      · have heq : rIdx + 1 = ring.length := by omega
        rw [heq, Nat.mod_self] at idx_eq; omega
    have hr0 : rIdx = 0 := by omega
    subst hr0
    cases hr_list : ring with
    | nil => simp [hr_list] at hlen1
    | cons a tail =>
      cases tail with
      | nil =>
        have ha : a = g.groupId := by
          have h0 : (a :: []).get ⟨0, by simp⟩ = g.groupId := by simpa [hr_list] using hget
          exact h0
        exact ⟨hr_list.trans (congrArg (· :: []) ha), rfl⟩
      | cons b _ => simp [hr_list] at hlen1

end VerifiedLibraries.Mallocng.Pure

end
