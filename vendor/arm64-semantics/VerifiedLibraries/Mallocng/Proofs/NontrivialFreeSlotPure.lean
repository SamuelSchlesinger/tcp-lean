/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreePure

/-!
# Pure Vacated-Slot Freed-Mask Update (`NontrivialFreeSlotPure`)

Proves `vacated_flatMap_nodup`, shared `GroupWf` / `allocTable` preservation under `groups.map upd`,
and `markVacatedSlotFreed_inv` (`freed_mask |= 1 << idx` on a group in `activeRings[sc]`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.Mallocng.Pure

/-! ## 1. Vacated-Slot `Nodup` & Map Preservation Helpers -/

theorem vacated_flatMap_nodup {st : MallocngState} {gPos idx : Nat}
    (hvac : VacatedSlotState st gPos idx) :
    (st.groups.flatMap userAllocIds).Nodup := by
  obtain ⟨hgPos, _, hdr3, req, off, hsl_free, hinv_w⟩ := hvac
  let g := st.groups[gPos]'hgPos
  let gw : GroupDesc := { g with slots := g.slots.set idx (.userAlloc st.nextAllocId req off) }
  have hwd : withDummyUserAlloc st gPos idx req off =
      { st with groups := st.groups.set gPos gw, nextAllocId := st.nextAllocId + 1 } := by
    simp [withDummyUserAlloc, hgPos, g, gw]
  rw [hwd] at hinv_w
  have h30a : ((st.groups.set gPos gw).flatMap userAllocIds).Nodup :=
    hinv_w.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  have hg_from_gw : st.groups = (st.groups.set gPos gw).set gPos g := by simp [g]
  rw [hg_from_gw]
  have hsub : List.Sublist (userAllocIds g) (userAllocIds gw) := by
    have hg_slots : g.slots = gw.slots.set idx (.free (some hdr3)) := by
      apply List.ext_getElem (by simp [gw])
      intro i hi1 _
      by_cases hij : i = idx
      · subst hij; simp [gw, g, hsl_free]
      · simp [gw, List.getElem_set_ne (Ne.symm hij)]
    unfold userAllocIds; rw [hg_slots]
    have hlem : ∀ (ls : List SlotStatus) (i : Nat),
        List.Sublist ((ls.set i (.free (some hdr3))).filterMap fun sl =>
          match sl with | .userAlloc aid _ _ => some aid | _ => none)
          (ls.filterMap fun sl => match sl with | .userAlloc aid _ _ => some aid | _ => none) := by
      intro ls i; induction ls generalizing i with
      | nil => simp
      | cons x xs ih =>
        cases i with
        | zero =>
          simp only [List.set, List.filterMap]
          cases x <;> simp [List.Sublist.refl]
        | succ i' =>
          simp only [List.set, List.filterMap]
          cases x <;> simp [ih i']
    exact hlem gw.slots idx
  have hsub_all : ∀ (ls : List GroupDesc) (p : Nat) (hp : p < ls.length) (v : GroupDesc),
      List.Sublist (userAllocIds v) (userAllocIds (ls[p]'hp)) →
      List.Sublist ((ls.set p v).flatMap userAllocIds) (ls.flatMap userAllocIds) := by
    intro ls p hp v hv
    induction ls generalizing p with
    | nil => simp at hp
    | cons a rest ih =>
      cases p with
      | zero => simp only [List.set, List.flatMap_cons]; exact List.Sublist.append hv (List.Sublist.refl _)
      | succ p' =>
        simp only [List.set, List.flatMap_cons]
        exact List.Sublist.append (List.Sublist.refl _) (ih p' (by simpa using hp) hv)
  exact (hsub_all (st.groups.set gPos gw) gPos (by simp [hgPos]) g (by simpa using hsub)).nodup h30a

private theorem getElem_of_eq {α : Type} {l1 l2 : List α} (h : l1 = l2)
    {i : Nat} {h1 : i < l1.length} {h2 : i < l2.length} :
    l1[i]'h1 = l2[i]'h2 := by
  subst h; rfl

theorem map_upd_preserves_meta_and_table (st : MallocngState) (upd : GroupDesc → GroupDesc)
    (hcore : ∀ x,
      (upd x).groupId = x.groupId ∧ (upd x).metaAddr = x.metaAddr ∧
      (upd x).groupAddr = x.groupAddr ∧ (upd x).lastIdx = x.lastIdx ∧
      (upd x).sc = x.sc ∧ (upd x).mapPages = x.mapPages ∧ (upd x).slots = x.slots) :
    (st.groups.map upd).map GroupDesc.groupId = st.groups.map GroupDesc.groupId ∧
    (st.groups.map upd).map GroupDesc.metaAddr = st.groups.map GroupDesc.metaAddr ∧
    (st.groups.map upd).map GroupDesc.physBytes = st.groups.map GroupDesc.physBytes ∧
    (st.groups.map upd).flatMap userAllocIds = st.groups.flatMap userAllocIds ∧
    ({ st with groups := st.groups.map upd } : MallocngState).allocTable = st.allocTable ∧
    (∀ id, (match (st.groups.map upd).find? (fun x => x.groupId == id) with
            | some x => x.metaAddr | none => 0#64) =
           (match st.groups.find? (fun x => x.groupId == id) with
            | some x => x.metaAddr | none => 0#64)) := by
  have hm1 : (st.groups.map upd).map GroupDesc.groupId = st.groups.map GroupDesc.groupId := by
    rw [List.map_map]; apply List.map_congr_left; intro x _; exact (hcore x).1
  have hm2 : (st.groups.map upd).map GroupDesc.metaAddr = st.groups.map GroupDesc.metaAddr := by
    rw [List.map_map]; apply List.map_congr_left; intro x _; exact (hcore x).2.1
  have hm3 : (st.groups.map upd).map GroupDesc.physBytes = st.groups.map GroupDesc.physBytes := by
    rw [List.map_map]; apply List.map_congr_left; intro x _
    dsimp only [Function.comp, GroupDesc.physBytes]; rw [(hcore x).2.2.2.2.2.1]
  have hm4 : (st.groups.map upd).flatMap userAllocIds = st.groups.flatMap userAllocIds := by
    induction st.groups with
    | nil => rfl
    | cons x xs ih => simp [List.flatMap_cons, userAllocIds, (hcore x).2.2.2.2.2.2, ih]
  have hhit : ∀ x k', groupAllocHit (upd x) k' = groupAllocHit x k' := by
    intro x k'
    obtain ⟨e1, _, e3, e4, e5, e6, e7⟩ := hcore x
    have hsa : ∀ j, (upd x).slotAddr j = x.slotAddr j := fun j => by
      simp [GroupDesc.slotAddr, GroupDesc.stride, e3, e4, e5, e6]
    unfold groupAllocHit; simp only [e7, e1, e5, e6, hsa]
  have hm5 : ({ st with groups := st.groups.map upd } : MallocngState).allocTable = st.allocTable := by
    funext k'; unfold MallocngState.allocTable; dsimp only
    have hf : (st.groups.map upd).findSome? (groupAllocHit · k') =
        st.groups.findSome? (groupAllocHit · k') := by
      induction st.groups with
      | nil => rfl
      | cons x xs ih => simp [List.findSome?_cons, hhit x k', ih]
    rw [hf]
  have hm6 : ∀ id, (match (st.groups.map upd).find? (fun x => x.groupId == id) with
      | some x => x.metaAddr | none => 0#64) =
      (match st.groups.find? (fun x => x.groupId == id) with
      | some x => x.metaAddr | none => 0#64) := by
    intro id; induction st.groups with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.find?_cons, (hcore x).1]
      cases x.groupId == id
      · exact ih
      · exact (hcore x).2.1
  exact ⟨hm1, hm2, hm3, hm4, hm5, hm6⟩

/-! ## 2. Shared `GroupWf` Preservation Under `groups.map upd` -/

theorem vacated_upd_groups_wf {st st' : MallocngState} {gPos idx : Nat}
    (hvac : VacatedSlotState st gPos idx)
    (hsc_stride : (st.groups[gPos]'hvac.1).sc < 48 →
      sizeClassStride (st.groups[gPos]'hvac.1).sc ≤ (st.groups[gPos]'hvac.1).stride)
    (upd : GroupDesc → GroupDesc)
    (hst'_groups : st'.groups = st.groups.map upd)
    (hst'_nextGrp : st'.nextGroupId = st.nextGroupId)
    (hst'_nextAid : st'.nextAllocId = st.nextAllocId)
    (hst'_metaAreas : st'.metaAreas = st.metaAreas)
    (hupd_core : ∀ x,
      (upd x).groupId = x.groupId ∧
      (upd x).metaAddr = x.metaAddr ∧
      (upd x).groupAddr = x.groupAddr ∧
      (upd x).availMask = x.availMask ∧
      (upd x).lastIdx = x.lastIdx ∧
      (upd x).freeable = x.freeable ∧
      (upd x).sc = x.sc ∧
      (upd x).mapPages = x.mapPages ∧
      (upd x).activeIdx = x.activeIdx ∧
      (upd x).parentSlot = x.parentSlot ∧
      (upd x).nestedBytes = x.nestedBytes ∧
      (upd x).nestingDepth = x.nestingDepth ∧
      (upd x).slots = x.slots)
    (hupd_fm_self : (upd (st.groups[gPos]'hvac.1)).freedMask =
      (st.groups[gPos]'hvac.1).freedMask ||| (1#32 <<< idx))
    (hupd_fm_other : ∀ k (hk : k < st.groups.length), k ≠ gPos →
      (upd (st.groups[k]'hk)).freedMask = (st.groups[k]'hk).freedMask) :
    ∀ gx ∈ st'.groups, GroupWf st' gx := by
  obtain ⟨hgPos, hidx, hdr3, req, off, hsl_free, hinv_w⟩ := hvac
  let g := st.groups[gPos]'hgPos
  let gw : GroupDesc := { g with slots := g.slots.set idx (.userAlloc st.nextAllocId req off) }
  have hwd : withDummyUserAlloc st gPos idx req off =
      { st with groups := st.groups.set gPos gw, nextAllocId := st.nextAllocId + 1 } := by
    simp [withDummyUserAlloc, hgPos, g, gw]
  rw [hwd] at hinv_w
  let stw : MallocngState := { st with groups := st.groups.set gPos gw, nextAllocId := st.nextAllocId + 1 }
  change MallocngStateInv stw at hinv_w
  have h27 : ∀ x ∈ st.groups.set gPos gw, GroupWf stw x :=
    hinv_w.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h30a : ((st.groups.set gPos gw).flatMap userAllocIds).Nodup :=
    hinv_w.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  have hupd_stride : ∀ x, (upd x).stride = x.stride := fun x => by
    obtain ⟨_, _, _, _, e5, _, e7, e8, _⟩ := hupd_core x
    simp [GroupDesc.stride, e5, e7, e8]
  have hupd_slotAddr : ∀ x j, (upd x).slotAddr j = x.slotAddr j := fun x j => by
    obtain ⟨_, _, e3, _⟩ := hupd_core x
    simp [GroupDesc.slotAddr, e3, hupd_stride x]
  have hgw_mem : gw ∈ st.groups.set gPos gw :=
    List.mem_of_getElem (i := gPos) (h := by simp [hgPos]) (by simp)
  have hgw_wf : GroupWf stw gw := h27 gw hgw_mem
  have hlast_lt : g.lastIdx < 32 := hgw_wf.2.2.2.2.2.1
  have hsl_len : (st.groups[gPos]'hgPos).slots.length = g.lastIdx + 1 := by
    simpa [gw, g] using hgw_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hidx_le : idx ≤ g.lastIdx := by omega
  have hw_idx := hgw_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx (by simp [gw, g, hidx])
  simp only [gw, List.getElem_set_self] at hw_idx
  have hav_idx : g.availMask.getLsbD idx = false := by
    have hb := hw_idx.1
    cases ha : g.availMask.getLsbD idx <;> simp [ha, BitVec.getLsbD_or] at hb ⊢
  have hcg_lift : ∀ cg ∈ st.groups.set gPos gw, ∃ cg' ∈ st'.groups,
      cg'.groupId = cg.groupId ∧ cg'.sc = cg.sc ∧ cg'.mapPages = cg.mapPages ∧
      cg'.parentSlot = cg.parentSlot ∧ cg'.nestingDepth = cg.nestingDepth ∧
      cg'.groupAddr = cg.groupAddr ∧ cg'.nestedBytes = cg.nestedBytes := by
    intro cg hcg
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hcg
    have hm0 : m < st.groups.length := by simpa using hm
    refine ⟨upd (st.groups[m]'hm0), ?_, ?_⟩
    · rw [hst'_groups]; exact List.mem_map_of_mem (List.getElem_mem hm0)
    · obtain ⟨c1, _, c3, _, _, _, c7, c8, _, c10, c11, c12, _⟩ := hupd_core (st.groups[m]'hm0)
      by_cases hmg : m = gPos
      · subst hmg; simp [gw, g, c1, c3, c7, c8, c10, c11, c12]
      · simp [List.getElem_set_ne (Ne.symm hmg), c1, c3, c7, c8, c10, c11, c12]
  intro gx hgx
  rw [hst'_groups] at hgx
  obtain ⟨x0, hx0_mem, rfl⟩ := List.mem_map.mp hgx
  obtain ⟨k, hk0, rfl⟩ := List.getElem_of_mem hx0_mem
  let xk := st.groups[k]'hk0
  change GroupWf st' (upd xk)
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ := hupd_core xk
  have hstr_k : (upd xk).stride = xk.stride := hupd_stride xk
  by_cases hk_eq : k = gPos
  · subst hk_eq
    have hxk_eq : xk = g := rfl
    have hfm_self : (upd xk).freedMask = g.freedMask ||| (1#32 <<< idx) := hupd_fm_self
    refine ⟨by rw [c1, hst'_nextGrp]; exact hgw_wf.1,
      by rw [c2]; exact hgw_wf.2.1,
      by rw [c2, hst'_metaAreas]; exact hgw_wf.2.2.1,
      by rw [c3]; exact hgw_wf.2.2.2.1,
      by rw [c3]; exact hgw_wf.2.2.2.2.1,
      by rw [c5]; exact hlast_lt,
      by rw [c9, c5]; exact hgw_wf.2.2.2.2.2.2.1,
      by rw [c6]; exact hgw_wf.2.2.2.2.2.2.2.1,
      by rw [c7]; exact hgw_wf.2.2.2.2.2.2.2.2.1,
      by rw [c7, c5, c8, c10]; exact hgw_wf.2.2.2.2.2.2.2.2.2.1,
      by rw [c10, c8]; exact hgw_wf.2.2.2.2.2.2.2.2.2.2.1,
      by rw [c8, c11, c3, c5, hstr_k]; exact hgw_wf.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [c8, c5, hstr_k, c11, c3]; exact hgw_wf.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [c7, hstr_k]; intro hsc48 _; exact hsc_stride hsc48,
      by rw [c5, hstr_k]; exact hgw_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [c7, c12]; exact hgw_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [c13, c5]; exact hsl_len,
      by rw [c4, hfm_self, hxk_eq]; exact and_or_one_shift_zero (by omega) hgw_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hav_idx,
      by rw [c4, c9]; exact hgw_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [c4, c5]; exact hgw_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [hfm_self, c5, hxk_eq]; exact or_one_shift_lt_pow32 hgw_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hidx_le hlast_lt,
      fun j hj1 hj2 => by
        rw [c9] at hj1; rw [c5] at hj2; rw [hfm_self, BitVec.getLsbD_or]
        rw [hgw_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j hj1 hj2]; simp,
      fun hsc48 hact g2 hg2 hsc2 hact2 => by
        rw [c7] at hsc48 hsc2; rw [c9, c5] at hact; rw [c1]
        rw [hst'_groups] at hg2
        obtain ⟨y0, hy0_mem, rfl⟩ := List.mem_map.mp hg2
        obtain ⟨m, hm0, rfl⟩ := List.getElem_of_mem hy0_mem
        obtain ⟨d1, _, _, _, d5, _, d7, _, d9, _⟩ := hupd_core (st.groups[m]'hm0)
        rw [d1]; rw [d7] at hsc2; rw [d9, d5] at hact2
        by_cases hmk : m = k
        · subst hmk; rfl
        · have hyw_mem : st.groups[m]'hm0 ∈ stw.groups := by
            dsimp only [stw]
            have hm' : m < (st.groups.set k gw).length := by simp [hm0]
            have heq : (st.groups.set k gw)[m]'hm' = st.groups[m]'hm0 := by
              simp [List.getElem_set_ne (Ne.symm hmk)]
            rw [← heq]; exact List.getElem_mem hm'
          exact hgw_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hsc48 hact _ hyw_mem hsc2 hact2,
      ?_⟩
    intro j hj
    have hj0 : j < g.slots.length := by rwa [c13] at hj
    have hsj : (upd xk).slots[j]'hj = g.slots[j]'hj0 := getElem_of_eq c13
    dsimp only; rw [hsj, c1, c12, c4, hfm_self, c9, c7, c8, hstr_k, hupd_slotAddr xk j, hst'_nextAid, hxk_eq]
    by_cases hj_eq : j = idx
    · subst hj_eq
      dsimp only [g]
      rw [hsl_free, BitVec.getLsbD_or, BitVec.getLsbD_or, getLsbD_one_shift32 (by omega)]
      simp
    · have hwj := hgw_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 j (by simp [gw, hj0])
      simp only [gw, List.getElem_set_ne (Ne.symm hj_eq)] at hwj
      have hor_j : (g.availMask ||| (g.freedMask ||| (1#32 <<< idx))).getLsbD j =
          (g.availMask ||| g.freedMask).getLsbD j := by
        rw [BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_or, getLsbD_one_shift32 (by omega)]
        simp [hj_eq]
      cases hslj : g.slots[j]'hj0 with
      | free _ => rw [hslj] at hwj; dsimp only [gw] at hwj ⊢; rwa [hor_j]
      | userAlloc aid r2 o2 =>
        rw [hslj] at hwj
        have haid_lt := vacated_other_aid_lt hk0 hidx h30a hk0 hj0
          (fun a r o h => by rw [hsl_free] at h; nomatch h) hslj hwj.2.1
        exact ⟨by dsimp only [gw] at hwj ⊢; rw [hor_j]; exact hwj.1,
          haid_lt, hwj.2.2.1, hwj.2.2.2.1, hwj.2.2.2.2.1, hwj.2.2.2.2.2⟩
      | nestedGroup cgid preq o2 =>
        rw [hslj] at hwj
        obtain ⟨cg, hcg_mem, hcg_rest⟩ := hwj.2.2.2.2
        obtain ⟨cg', hcg'_mem, e1, e2, e3, e4, e5, e6, e7⟩ := hcg_lift cg hcg_mem
        refine ⟨by dsimp only [gw] at hwj ⊢; rw [hor_j]; exact hwj.1,
          hwj.2.1, hwj.2.2.1, hwj.2.2.2.1, cg', hcg'_mem, ?_⟩
        rw [e1, e2, e3, e4, e5, e6, e7]; exact hcg_rest
  · have hwf_k : GroupWf stw xk := by
      apply h27
      have hk' : k < (st.groups.set gPos gw).length := by simp [hk0]
      have heq : (st.groups.set gPos gw)[k]'hk' = xk := by simp [xk, List.getElem_set_ne (Ne.symm hk_eq)]
      rw [← heq]; exact List.getElem_mem hk'
    have hfm_other : (upd xk).freedMask = xk.freedMask := hupd_fm_other k hk0 hk_eq
    refine ⟨by rw [c1, hst'_nextGrp]; exact hwf_k.1,
      by rw [c2]; exact hwf_k.2.1,
      by rw [c2, hst'_metaAreas]; exact hwf_k.2.2.1,
      by rw [c3]; exact hwf_k.2.2.2.1,
      by rw [c3]; exact hwf_k.2.2.2.2.1,
      by rw [c5]; exact hwf_k.2.2.2.2.2.1,
      by rw [c9, c5]; exact hwf_k.2.2.2.2.2.2.1,
      by rw [c6]; exact hwf_k.2.2.2.2.2.2.2.1,
      by rw [c7]; exact hwf_k.2.2.2.2.2.2.2.2.1,
      by rw [c7, c5, c8, c10]; exact hwf_k.2.2.2.2.2.2.2.2.2.1,
      by rw [c10, c8]; exact hwf_k.2.2.2.2.2.2.2.2.2.2.1,
      by rw [c8, c11, c3, c5, hstr_k]; exact hwf_k.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [c8, c5, hstr_k, c11, c3]; exact hwf_k.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [c7, c4, hfm_other, hstr_k]; exact hwf_k.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [c5, hstr_k]; exact hwf_k.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [c7, c12]; exact hwf_k.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [c13, c5]; exact hwf_k.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [c4, hfm_other]; exact hwf_k.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [c4, c9]; exact hwf_k.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [c4, c5]; exact hwf_k.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [hfm_other, c5]; exact hwf_k.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      fun j hj1 hj2 => by
        rw [c9] at hj1; rw [c5] at hj2; rw [hfm_other]
        exact hwf_k.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j hj1 hj2,
      fun hsc48 hact g2 hg2 hsc2 hact2 => by
        rw [c7] at hsc48 hsc2; rw [c9, c5] at hact; rw [c1]
        rw [hst'_groups] at hg2
        obtain ⟨y0, hy0_mem, rfl⟩ := List.mem_map.mp hg2
        obtain ⟨m, hm0, rfl⟩ := List.getElem_of_mem hy0_mem
        obtain ⟨d1, _, _, _, d5, _, d7, _, d9, _⟩ := hupd_core (st.groups[m]'hm0)
        rw [d1]; rw [d7] at hsc2; rw [d9, d5] at hact2
        by_cases hmg : m = gPos
        · subst hmg
          exact hwf_k.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hsc48 hact gw hgw_mem hsc2 hact2
        · have hyw_mem : st.groups[m]'hm0 ∈ stw.groups := by
            dsimp only [stw]
            have hm' : m < (st.groups.set gPos gw).length := by simp [hm0]
            have heq : (st.groups.set gPos gw)[m]'hm' = st.groups[m]'hm0 := by
              simp [List.getElem_set_ne (Ne.symm hmg)]
            rw [← heq]; exact List.getElem_mem hm'
          exact hwf_k.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hsc48 hact _ hyw_mem hsc2 hact2,
      ?_⟩
    intro j hj
    have hj0 : j < xk.slots.length := by rwa [c13] at hj
    have hsj : (upd xk).slots[j]'hj = xk.slots[j]'hj0 := getElem_of_eq c13
    dsimp only; rw [hsj, c1, c12, c4, hfm_other, c9, c7, c8, hstr_k, hupd_slotAddr xk j, hst'_nextAid]
    have hwj := hwf_k.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 j hj0
    cases hslj : xk.slots[j]'hj0 with
    | free _ => rw [hslj] at hwj; exact hwj
    | userAlloc aid r2 o2 =>
      rw [hslj] at hwj
      have haid_lt := vacated_other_aid_lt hgPos hidx h30a hk0 hj0
        (fun a r o h => by rw [hsl_free] at h; nomatch h) hslj hwj.2.1
      exact ⟨hwj.1, haid_lt, hwj.2.2.1, hwj.2.2.2.1, hwj.2.2.2.2.1, hwj.2.2.2.2.2⟩
    | nestedGroup cgid preq o2 =>
      rw [hslj] at hwj
      obtain ⟨cg, hcg_mem, hcg_rest⟩ := hwj.2.2.2.2
      obtain ⟨cg', hcg'_mem, e1, e2, e3, e4, e5, e6, e7⟩ := hcg_lift cg hcg_mem
      refine ⟨hwj.1, hwj.2.1, hwj.2.2.1, hwj.2.2.2.1, cg', hcg'_mem, ?_⟩
      rw [e1, e2, e3, e4, e5, e6, e7]; exact hcg_rest

/-! ## 3. `markVacatedSlotFreed_inv` -/

def markVacatedSlotFreedState (st : MallocngState) (gPos idx : Nat) : MallocngState :=
  match st.groups[gPos]? with
  | none => st
  | some g =>
      { st with groups := st.groups.set gPos { g with freedMask := g.freedMask ||| (1#32 <<< idx) } }

theorem markVacatedSlotFreed_inv {st : MallocngState} {gPos idx : Nat}
    (hvac : VacatedSlotState st gPos idx)
    (hsc_in_ring : let g := st.groups[gPos]'hvac.1
      g.sc < 48 ∧
      sizeClassStride g.sc ≤ g.stride ∧
      ∀ hsc : g.sc < st.activeRings.length, g.groupId ∈ st.activeRings[g.sc]'hsc) :
    let st' := markVacatedSlotFreedState st gPos idx
    MallocngStateInv st' ∧
    st'.allocTable = st.allocTable ∧
    st'.metaAreas = st.metaAreas ∧
    st'.freeMetaRing = st.freeMetaRing ∧
    st'.groups.map GroupDesc.metaAddr = st.groups.map GroupDesc.metaAddr ∧
    (st'.groups.map GroupDesc.physBytes).sum = (st.groups.map GroupDesc.physBytes).sum := by
  dsimp only at hsc_in_ring ⊢
  have hnd_all := vacated_flatMap_nodup hvac
  obtain ⟨_, _, _, _, _, _, _, hlast32, _, _, _, _⟩ := VacatedSlotState.groupWf_wit hvac
  obtain ⟨hgPos, hidx, hdr3, req, off, hsl_free, hinv_w⟩ := hvac
  have hvac' : VacatedSlotState st gPos idx := ⟨hgPos, hidx, hdr3, req, off, hsl_free, hinv_w⟩
  let g := st.groups[gPos]'hgPos
  let gw : GroupDesc := { g with slots := g.slots.set idx (.userAlloc st.nextAllocId req off) }
  let upd : GroupDesc → GroupDesc := fun x =>
    if x.groupId == g.groupId then { x with freedMask := x.freedMask ||| (1#32 <<< idx) } else x
  have hwd : withDummyUserAlloc st gPos idx req off =
      { st with groups := st.groups.set gPos gw, nextAllocId := st.nextAllocId + 1 } := by
    simp [withDummyUserAlloc, hgPos, g, gw]
  rw [hwd] at hinv_w
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27_w, h28, h29, ⟨_, h30b⟩, h31, h32⟩ := hinv_w
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h28 h29 h30b h31 h32
  have hgid_nodup : (st.groups.map GroupDesc.groupId).Nodup := by
    rwa [map_set_eq_of_eq GroupDesc.groupId st.groups gPos hgPos gw rfl] at h24
  have hmeta_nodup : (st.groups.map GroupDesc.metaAddr).Nodup := by
    rwa [map_set_eq_of_eq GroupDesc.metaAddr st.groups gPos hgPos gw rfl] at h25
  have hset_eq_map : st.groups.set gPos { g with freedMask := g.freedMask ||| (1#32 <<< idx) } =
      st.groups.map upd := by
    apply List.ext_getElem (by simp)
    intro k hk1 _
    have hk0 : k < st.groups.length := by simpa using hk1
    by_cases hk_eq : k = gPos
    · subst hk_eq; simp [upd, g]
    · simp only [List.getElem_set_ne (Ne.symm hk_eq), List.getElem_map]
      have hne_id : (st.groups[k]'hk0).groupId ≠ g.groupId :=
        fun heq => hk_eq (nodup_map_getElem_eq hgid_nodup hk0 hgPos heq)
      simp [upd, hne_id]
  have hst'_eq : markVacatedSlotFreedState st gPos idx = { st with groups := st.groups.map upd } := by
    simp [markVacatedSlotFreedState, hgPos, g, hset_eq_map]
  rw [hst'_eq]
  let st' : MallocngState := { st with groups := st.groups.map upd }
  have hcore : ∀ x,
      (upd x).groupId = x.groupId ∧ (upd x).metaAddr = x.metaAddr ∧
      (upd x).groupAddr = x.groupAddr ∧ (upd x).availMask = x.availMask ∧
      (upd x).lastIdx = x.lastIdx ∧ (upd x).freeable = x.freeable ∧
      (upd x).sc = x.sc ∧ (upd x).mapPages = x.mapPages ∧
      (upd x).activeIdx = x.activeIdx ∧ (upd x).parentSlot = x.parentSlot ∧
      (upd x).nestedBytes = x.nestedBytes ∧ (upd x).nestingDepth = x.nestingDepth ∧
      (upd x).slots = x.slots := by
    intro x; dsimp only [upd]; split <;> simp
  obtain ⟨hm_gid, hm_meta, hm_phys, hm_ua, hm_tab, hm_find⟩ := map_upd_preserves_meta_and_table st upd
    (fun x => by obtain ⟨c1, c2, c3, _, c5, _, c7, c8, _, _, _, _, c13⟩ := hcore x; exact ⟨c1, c2, c3, c5, c7, c8, c13⟩)
  have hwf_all := vacated_upd_groups_wf (st' := st') hvac' (fun _ => hsc_in_ring.2.1) upd
    rfl rfl rfl rfl hcore (by simp [upd, g])
    (fun k hk0 hne => by
      have hne_id : (st.groups[k]'hk0).groupId ≠ g.groupId :=
        fun heq => hne (nodup_map_getElem_eq hgid_nodup hk0 hgPos heq)
      simp [upd, hne_id])
  have hgw_mem : gw ∈ st.groups.set gPos gw :=
    List.mem_of_getElem (i := gPos) (h := by simp [hgPos]) (by simp)
  have hidx_lt32 : idx < 32 := by
    have hgw_wf := h27_w gw hgw_mem
    have : (st.groups[gPos]'hgPos).slots.length = g.lastIdx + 1 := by
      simpa [gw, g] using hgw_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have : g.lastIdx < 32 := hgw_wf.2.2.2.2.2.1
    omega
  have hfm'_ne : (g.freedMask ||| (1#32 <<< idx)) ≠ 0#32 := by
    intro hz
    have hb : (g.freedMask ||| (1#32 <<< idx)).getLsbD idx = true := by
      rw [BitVec.getLsbD_or, getLsbD_one_shift32 hidx_lt32]; simp
    rw [hz] at hb; simp at hb
  have h9' : st'.initDone = 0 →
      st'.freeMetaRing = [] ∧ st'.availMetaCount = 0 ∧ st'.availMetaAreas = 0 ∧
      st'.metaAllocShift = 0 ∧ st'.metaAreas = [] ∧ st'.groups = [] ∧
      st'.activeRings = List.replicate 48 [] := by
    intro h0; obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := h9 h0
    have hgs : st.groups = [] := by cases hs : st.groups with | nil => rfl | cons _ _ => simp [hs] at r6
    exact ⟨r1, r2, r3, r4, r5, by simp [st', hgs], r7⟩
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
  refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9', h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23,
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
        have hs_eq : (upd (st.groups[m]'hm0)).slots[pidx]'hpidx0 = (st.groups[m]'hm0).slots[pidx]'(by rwa [← hc_sl]) :=
          getElem_of_eq hc_sl
        rw [hs_eq]
        simpa [gw, g, List.getElem_set_ne (Ne.symm hne_pidx)] using hpg_sl
      · have hpidx0 : pidx < (upd (st.groups[m]'hm0)).slots.length := by
          rw [hc_sl]; simpa [List.getElem_set_ne (Ne.symm hmg)] using hpidx_lt
        refine ⟨hpidx0, preq, poff, ?_⟩
        have hs_eq : (upd (st.groups[m]'hm0)).slots[pidx]'hpidx0 = (st.groups[m]'hm0).slots[pidx]'(by rwa [← hc_sl]) :=
          getElem_of_eq hc_sl
        rw [hs_eq]
        simpa [List.getElem_set_ne (Ne.symm hmg)] using hpg_sl
  · intro sc hsc
    obtain ⟨rn1, rn2, rn3, rn4⟩ := h29 sc hsc
    refine ⟨rn1, ?_, ?_, ?_⟩
    · intro gid hgid
      obtain ⟨gx, hgx, e1, e2⟩ := rn2 gid hgid
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hgx
      have hm0 : m < st.groups.length := by simpa using hm
      refine ⟨upd (st.groups[m]'hm0), List.mem_map_of_mem (List.getElem_mem hm0), ?_, ?_⟩
      · rw [(hcore _).1]
        by_cases hmg : m = gPos
        · subst hmg; simpa [gw] using e1
        · simpa [List.getElem_set_ne (Ne.symm hmg)] using e1
      · rw [(hcore _).2.2.2.2.2.2.1]
        by_cases hmg : m = gPos
        · subst hmg; simpa [gw] using e2
        · simpa [List.getElem_set_ne (Ne.symm hmg)] using e2
    · intro gid hgid gx hgx hgid_eq
      obtain ⟨x0, hx0_mem, rfl⟩ := List.mem_map.mp hgx
      obtain ⟨k, hk0, rfl⟩ := List.getElem_of_mem hx0_mem
      rw [(hcore _).1] at hgid_eq; rw [(hcore _).2.2.2.1]
      by_cases hk_eq : k = gPos
      · subst hk_eq
        obtain ⟨hav0, _⟩ := rn3 gid hgid gw hgw_mem hgid_eq
        exact ⟨hav0, by simpa [upd, g] using hfm'_ne⟩
      · have hne_id : (st.groups[k]'hk0).groupId ≠ g.groupId :=
          fun heq => hk_eq (nodup_map_getElem_eq hgid_nodup hk0 hgPos heq)
        have hmem_w : st.groups[k]'hk0 ∈ st.groups.set gPos gw := by
          have hk' : k < (st.groups.set gPos gw).length := by simp [hk0]
          have heq : (st.groups.set gPos gw)[k]'hk' = st.groups[k]'hk0 := by
            simp [List.getElem_set_ne (Ne.symm hk_eq)]
          rw [← heq]; exact List.getElem_mem hk'
        simpa [upd, hne_id] using rn3 gid hgid _ hmem_w hgid_eq
    · intro i hi gx hgx hgid_eq
      obtain ⟨x0, hx0_mem, rfl⟩ := List.mem_map.mp hgx
      obtain ⟨k, hk0, rfl⟩ := List.getElem_of_mem hx0_mem
      rw [(hcore _).1] at hgid_eq
      have hprev_next_upd : (upd (st.groups[k]'hk0)).prevMeta = (st.groups[k]'hk0).prevMeta ∧
          (upd (st.groups[k]'hk0)).nextMeta = (st.groups[k]'hk0).nextMeta := by
        dsimp only [upd]; split <;> simp
      rw [hprev_next_upd.1, hprev_next_upd.2]
      have hmap_eq : (st.activeRings[sc]'hsc).map (fun gid =>
          match (st.groups.map upd).find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64) =
          (st.activeRings[sc]'hsc).map (fun gid =>
          match (st.groups.set gPos gw).find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64) := by
        apply List.map_congr_left; intro id _
        rw [hm_find id]
        exact (find_set_metaAddr st.groups gPos hgPos gw rfl rfl id).symm
      dsimp only [st']
      change (st.groups[k]'hk0).prevMeta =
          ringPrev ((st.activeRings[sc]'hsc).map (fun gid =>
            match (st.groups.map upd).find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64)) i ∧
        (st.groups[k]'hk0).nextMeta =
          ringNext ((st.activeRings[sc]'hsc).map (fun gid =>
            match (st.groups.map upd).find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64)) i
      rw [hmap_eq]
      by_cases hk_eq : k = gPos
      · subst hk_eq; exact rn4 i hi gw hgw_mem hgid_eq
      · have hmem_w : st.groups[k]'hk0 ∈ st.groups.set gPos gw :=
          List.mem_of_getElem (i := k) (h := by simp [hk0]) (by simp [List.getElem_set_ne (Ne.symm hk_eq)])
        exact rn4 i hi _ hmem_w hgid_eq
  · intro gx hgx hcond
    obtain ⟨x0, hx0_mem, rfl⟩ := List.mem_map.mp hgx
    obtain ⟨k, hk0, rfl⟩ := List.getElem_of_mem hx0_mem
    by_cases hk_eq : k = gPos
    · subst hk_eq
      rcases hcond with hge | hnotin
      · rw [(hcore _).2.2.2.2.2.2.1] at hge; exact absurd hsc_in_ring.1 (by omega)
      · have hsc_lt : (st.groups[k]'hk0).sc < st.activeRings.length := by have := hsc_in_ring.1; omega
        have hsc_lt' : (upd (st.groups[k]'hk0)).sc < st'.activeRings.length := by
          dsimp only [st']; rw [(hcore _).2.2.2.2.2.2.1]; exact hsc_lt
        have hin' : (upd (st.groups[k]'hk0)).groupId ∈ st'.activeRings[(upd (st.groups[k]'hk0)).sc]'hsc_lt' := by
          dsimp only [st']; simp only [(hcore _).1, (hcore _).2.2.2.2.2.2.1]
          exact hsc_in_ring.2.2 hsc_lt
        exact False.elim (hnotin hsc_lt' hin')
    · have hne_id : (st.groups[k]'hk0).groupId ≠ g.groupId :=
        fun heq => hk_eq (nodup_map_getElem_eq hgid_nodup hk0 hgPos heq)
      have hupd_eq : upd (st.groups[k]'hk0) = st.groups[k]'hk0 := by simp [upd, hne_id]
      rw [hupd_eq] at hcond ⊢
      have hmem_w : st.groups[k]'hk0 ∈ st.groups.set gPos gw :=
        List.mem_of_getElem (i := k) (h := by simp [hk0]) (by simp [List.getElem_set_ne (Ne.symm hk_eq)])
      exact h30b _ hmem_w hcond
  · dsimp only [st']; rw [hm_phys]
    rwa [map_set_eq_of_eq GroupDesc.physBytes st.groups gPos hgPos gw rfl] at h31

end VerifiedLibraries.Mallocng.Pure

end
