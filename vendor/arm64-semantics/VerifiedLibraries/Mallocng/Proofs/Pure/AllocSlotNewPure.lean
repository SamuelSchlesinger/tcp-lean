/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Pure.GroupInsertPure

/-!
# Pure New-Group Transitions for `alloc_slot` (`VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotNewPure`)

Proves bitmask identities and `MallocngStateInv` + `allocTable` preservation for the two group-creation
paths of `alloc_slot(sc, req)` (`sc < 48`, `st.activeRings[sc]? = some []`):
1. `newGroupMask_props`: initial `avail_mask` / `freed_mask` bitmask & `ctz32Pure = 0` properties,
2. `insertRootMmapGroup_inv`: root `mmap`-backed slotted group insertion (`0 < mapPages`),
3. `insertNestedGroup_inv`: nested child group carved inside parent slot `(pPos, ctz32Pure pg.availMask)`
   (`sc < pSc < 48`, `mapPages = 0`, `activeIdx = lastIdx`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.Mallocng.Pure

/-! ## 1. Initial `avail_mask` / `freed_mask` Bitmask Properties (`newGroupMask_props`) -/

theorem flatMap_set_eq_of_eq {α β : Type} (f : α → List β)
    (xs : List α) (i : Nat) (hi : i < xs.length) (v : α)
    (heq : f v = f (xs[i]'hi)) :
    (xs.set i v).flatMap f = xs.flatMap f := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero =>
      have heq0 : f v = f x := heq
      simp only [List.set, List.flatMap_cons, heq0]
    | succ j =>
      have hj : j < rest.length := by simpa using hi
      simp only [List.set, List.flatMap_cons, ih j hj heq]

/-- Bitmask identities for a newly initialized `mallocng` group with `activeIdx ≤ lastIdx < 32`,
    matching the machine sequence at `alloc_slot+0x4b4 .. +0x51c`. -/
theorem newGroupMask_props {activeIdx lastIdx : Nat}
    (hact_le : activeIdx ≤ lastIdx)
    (hlast : lastIdx < 32) :
    let avail := fullSlotMask32 activeIdx
    let freed := fullSlotMask32 lastIdx &&& ~~~fullSlotMask32 activeIdx
    (2#32 <<< BitVec.ofNat 32 lastIdx) + ~~~avail = freed ∧
    avail ≠ 0#32 ∧
    ctz32Pure avail = 0 ∧
    popLowestBit32 avail = avail - 1#32 ∧
    (avail &&& freed) = 0#32 ∧
    (avail ||| freed) = fullSlotMask32 lastIdx ∧
    avail.toNat < 2 ^ (activeIdx + 1) ∧
    avail.toNat < 2 ^ (lastIdx + 1) ∧
    freed.toNat < 2 ^ (lastIdx + 1) ∧
    (∀ idx, activeIdx < idx → idx ≤ lastIdx → freed.getLsbD idx = true) ∧
    (∀ idx, idx ≤ lastIdx → (avail ||| freed).getLsbD idx = true) := by
  dsimp only
  have hact32 : activeIdx < 32 := by omega
  have h1 : ∀ (a b : Fin 32), a.val ≤ b.val →
      (2#32 <<< BitVec.ofNat 32 b.val) + ~~~fullSlotMask32 a.val =
        fullSlotMask32 b.val &&& ~~~fullSlotMask32 a.val := by decide
  have h2 : ∀ (a : Fin 32), ctz32Pure (fullSlotMask32 a.val) = 0 := by decide
  have h3 : ∀ (a : Fin 32), popLowestBit32 (fullSlotMask32 a.val) = fullSlotMask32 a.val - 1#32 := by
    decide
  have h4 : ∀ (a b : Fin 32),
      (fullSlotMask32 a.val &&& (fullSlotMask32 b.val &&& ~~~fullSlotMask32 a.val)) = 0#32 := by
    decide
  have h5 : ∀ (a b : Fin 32), a.val ≤ b.val →
      (fullSlotMask32 a.val ||| (fullSlotMask32 b.val &&& ~~~fullSlotMask32 a.val)) =
        fullSlotMask32 b.val := by decide
  have hav_lt : (fullSlotMask32 activeIdx).toNat < 2 ^ (activeIdx + 1) := by
    rw [fullSlotMask32_toNat hact32]
    have := Nat.two_pow_pos (activeIdx + 1)
    omega
  have hav_last : (fullSlotMask32 activeIdx).toNat < 2 ^ (lastIdx + 1) :=
    Nat.lt_of_lt_of_le hav_lt (Nat.pow_le_pow_right (by omega) (by omega))
  have hfr_last : (fullSlotMask32 lastIdx &&& ~~~fullSlotMask32 activeIdx).toNat < 2 ^ (lastIdx + 1) := by
    apply toNat_lt_pow32_of_getLsbD_false
    intro i hge _
    rw [BitVec.getLsbD_and, fullSlotMask32_getLsbD hlast]
    simp [show ¬ (i ≤ lastIdx) by omega]
  have hor_eq := h5 ⟨activeIdx, hact32⟩ ⟨lastIdx, hlast⟩ hact_le
  refine ⟨h1 ⟨activeIdx, hact32⟩ ⟨lastIdx, hlast⟩ hact_le,
    fullSlotMask32_ne_zero hact32,
    h2 ⟨activeIdx, hact32⟩,
    h3 ⟨activeIdx, hact32⟩,
    h4 ⟨activeIdx, hact32⟩ ⟨lastIdx, hlast⟩,
    hor_eq,
    hav_lt, hav_last, hfr_last, ?_, ?_⟩
  · intro idx hgt hle
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, fullSlotMask32_getLsbD hlast,
      fullSlotMask32_getLsbD hact32]
    simp [hle, show ¬ (idx ≤ activeIdx) by omega, show idx < 32 by omega]
  · intro idx hle
    rw [hor_eq, fullSlotMask32_getLsbD hlast]
    simp [hle]

/-- Special case `activeIdx = lastIdx`: `freedMask` is `0#32`. -/
theorem newGroupMask_freed_zero {lastIdx : Nat} (hlast : lastIdx < 32) :
    (fullSlotMask32 lastIdx &&& ~~~fullSlotMask32 lastIdx) = 0#32 := by
  have h : ∀ (a : Fin 32), (fullSlotMask32 a.val &&& ~~~fullSlotMask32 a.val) = 0#32 := by decide
  exact h ⟨lastIdx, hlast⟩

/-! ## 2. Root `mmap` Slotted Group Insertion (`insertRootMmapGroup_inv`) -/

/-- Newly `mmap`-allocated root slotted group (`sc < 48`, `0 < mapPages`, singleton active ring). -/
def mkRootMmapGroup (st : MallocngState) (metaAddr groupAddr : BitVec 64)
    (sc lastIdx activeIdx mapPages : Nat)
    (hdr3 : Option (BitVec 8 × BitVec 16)) : GroupDesc where
  groupId := st.nextGroupId
  metaAddr := metaAddr
  groupAddr := groupAddr
  prevMeta := metaAddr
  nextMeta := metaAddr
  availMask := fullSlotMask32 activeIdx
  freedMask := fullSlotMask32 lastIdx &&& ~~~fullSlotMask32 activeIdx
  lastIdx := lastIdx
  freeable := true
  sc := sc
  mapPages := mapPages
  activeIdx := activeIdx
  parentSlot := none
  nestedBytes := 0
  nestingDepth := 0
  slots := List.replicate (lastIdx + 1) (SlotStatus.free hdr3)

/-- State update appending `newG` and installing `[newG.groupId]` at `activeRings[sc]`. -/
def insertRootMmapGroupState (st : MallocngState) (sc : Nat) (newG : GroupDesc) : MallocngState :=
  { st with
    groups := st.groups ++ [newG]
    nextGroupId := st.nextGroupId + 1
    activeRings := st.activeRings.set sc [newG.groupId] }

/-- Appending a freshly `mmap`-allocated root slotted group (`sc < 48`, `st.activeRings[sc]? = some []`)
    preserves `MallocngStateInv`, `allocTable`, and all lower size-class rings `k < sc`. -/
theorem insertRootMmapGroup_inv {st : MallocngState}
    {metaAddr groupAddr : BitVec 64}
    {sc lastIdx activeIdx mapPages : Nat}
    {hdr3 : Option (BitVec 8 × BitVec 16)}
    (hinv : MallocngStateInv st)
    (hinit : st.initDone = 1)
    (hsc : sc < 48)
    (hring : st.activeRings[sc]? = some [])
    (hmeta_nz : metaAddr ≠ 0#64)
    (hmeta_carved : ∃ ma ∈ st.metaAreas, ∃ k < ma.carvedSlots,
      metaAddr = ma.base + BitVec.ofNat 64 (24 + 40 * k))
    (hmeta_not_free : metaAddr ∉ st.freeMetaRing)
    (hmeta_fresh : metaAddr ∉ st.groups.map GroupDesc.metaAddr)
    (hgrp_nz : groupAddr ≠ 0#64)
    (hgrp_min : PURE_MMAP_MIN_ADDR ≤ groupAddr.toNat)
    (hgrp_pg : groupAddr.toNat % 4096 = 0)
    (hgrp_va : groupAddr.toNat + mapPages * 4096 ≤ PURE_USER_VA_LIMIT)
    (hmp_pos : 0 < mapPages)
    (hlast : lastIdx < 32)
    (hact_le : activeIdx ≤ lastIdx)
    (hfit : 16 + (lastIdx + 1) * groupStride sc lastIdx mapPages ≤ mapPages * 4096)
    (hoff_bound : (lastIdx + 1) * groupStride sc lastIdx mapPages ≤ 0xfffff ∨ lastIdx = 0)
    (hstride_ge : sizeClassStride sc ≤ groupStride sc lastIdx mapPages)
    (hphys : 4096 * st.metaAreas.length +
      (st.groups.map GroupDesc.physBytes).sum + mapPages * 4096 ≤ MAX_HEAP_PHYS_INIT)
    (hsc0_act : sc = 0 → activeIdx = lastIdx)
    (hlast0_sc : lastIdx = 0 → 28 ≤ sc ∨ (sc = 27 ∧ mapPages = 1))
    (hmp_lt : mapPages * 4096 < 2 ^ 31) :
    let newG := mkRootMmapGroup st metaAddr groupAddr sc lastIdx activeIdx mapPages hdr3
    let st' := insertRootMmapGroupState st sc newG
    MallocngStateInv st' ∧
    st'.allocTable = st.allocTable ∧
    (∀ k, k < sc → st'.activeRings[k]? = st.activeRings[k]?) := by
  intro newG st'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, _, h32⟩ := hinv
  have hsc_len : sc < st.activeRings.length := by omega
  have hring_eq : st.activeRings[sc]'hsc_len = [] := by
    have hget? : st.activeRings[sc]? = some (st.activeRings[sc]'hsc_len) :=
      List.getElem?_eq_getElem hsc_len
    rw [hget?] at hring
    exact Option.some.inj hring
  -- Because `st.activeRings[sc] = []`, no existing `sc`-group has `activeIdx < lastIdx`:
  have hno_bump_sc : ∀ g0 ∈ st.groups, g0.sc = sc → ¬ (g0.activeIdx < g0.lastIdx) := by
    intro g0 hg0 hg0_sc hlt_act
    have hunq_g0 := h30.2 g0 hg0 (Or.inr fun hlt_len => by
      have hsc0 : g0.sc = sc := hg0_sc
      subst hsc0
      rw [hring_eq]
      simp)
    have hfr_zero : g0.freedMask = 0#32 := (hunq_g0.2.2 (by omega)).2
    have hw22_g0 := (h27 g0 hg0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (g0.activeIdx + 1) (by omega) (by omega)
    rw [hfr_zero] at hw22_g0
    simp at hw22_g0
  obtain ⟨_, _, _, _, hdisj, _, hav_lt, hav_last, hfr_last, hvirgin, hor_all⟩ :=
    newGroupMask_props hact_le hlast
  have hnew_wf : GroupWf st' newG := by
    refine ⟨by simp [st', insertRootMmapGroupState, newG, mkRootMmapGroup],
      hmeta_nz, hmeta_carved, hgrp_nz, by dsimp only [newG, mkRootMmapGroup]; omega,
      hlast, hact_le, rfl, Or.inl hsc,
      fun hmm => False.elim (by dsimp only [newG, mkRootMmapGroup, MMAP_SC] at hmm; omega),
      ⟨fun _ => hmp_pos, fun _ => rfl⟩,
      fun _ => ⟨rfl, hgrp_min, hgrp_pg, hfit, hgrp_va⟩,
      fun hz => False.elim (by dsimp only [newG, mkRootMmapGroup] at hz; omega),
      fun _ _ => hstride_ge,
      hoff_bound,
      ⟨fun _ => by dsimp only [newG, mkRootMmapGroup]; omega, by dsimp only [newG, mkRootMmapGroup]; omega⟩,
      by simp [newG, mkRootMmapGroup],
      hdisj, hav_lt, hav_last, hfr_last, hvirgin, ?_, ?_⟩
    · intro _ _ gx hgx_mem hgx_sc hgx_act
      rw [show st'.groups = st.groups ++ [newG] from rfl, List.mem_append, List.mem_singleton] at hgx_mem
      rcases hgx_mem with hgx_old | rfl
      · exfalso
        exact hno_bump_sc gx hgx_old hgx_sc hgx_act
      · rfl
    · intro idx hidx
      have hidx_le : idx ≤ lastIdx := by simp [newG, mkRootMmapGroup] at hidx; omega
      have hsl_eq : newG.slots[idx]'hidx = SlotStatus.free hdr3 := by
        simp [newG, mkRootMmapGroup]
      rw [hsl_eq]
      have hor_i : (newG.availMask ||| newG.freedMask).getLsbD idx = true :=
        hor_all idx hidx_le
      dsimp only
      rw [hor_i]
      rfl
  have h27' : ∀ g2 ∈ st'.groups, GroupWf st' g2 := by
    intro g2 hg2
    rw [show st'.groups = st.groups ++ [newG] from rfl, List.mem_append, List.mem_singleton] at hg2
    rcases hg2 with hg2_old | rfl
    · obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17,
        u18, u19, u20, u21, u22, u23, u24⟩ := h27 g2 hg2_old
      refine ⟨by simp [st', insertRootMmapGroupState]; omega,
        u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17,
        u18, u19, u20, u21, u22, ?_, ?_⟩
      · intro hsc_old hact_old gx hgx_mem hgx_sc hgx_act
        rw [show st'.groups = st.groups ++ [newG] from rfl, List.mem_append, List.mem_singleton] at hgx_mem
        rcases hgx_mem with hgx_old | rfl
        · exact u23 hsc_old hact_old gx hgx_old hgx_sc hgx_act
        · exfalso
          exact hno_bump_sc g2 hg2_old hgx_sc.symm hact_old
      · intro j hj
        have uj := u24 j hj
        dsimp only at uj ⊢
        cases hsl : g2.slots[j]'hj with
        | free _ => rw [hsl] at uj; exact uj
        | userAlloc aid0 req0 off0 => rw [hsl] at uj; exact uj
        | nestedGroup cgid0 preq0 off0 =>
          rw [hsl] at uj
          obtain ⟨hb0, hsc0, hoff0, hfit0, cg, hcg_mem, hcg_rest⟩ := uj
          exact ⟨hb0, hsc0, hoff0, hfit0, cg, List.mem_append_left [newG] hcg_mem, hcg_rest⟩
    · exact hnew_wf
  have hall_gid_lt : ∀ g0 ∈ st.groups, g0.groupId < newG.groupId :=
    fun g0 hg0 => (h27 g0 hg0).1
  have hinv' : MallocngStateInv st' := by
    refine ⟨h1, h2, h3, h4, h5, h6, h7, by simp [st', insertRootMmapGroupState, h8],
      fun hz => False.elim (by simp [st', insertRootMmapGroupState, hinit] at hz),
      h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22, h23, ?_, ?_, ?_, h27', ?_, ?_, ?_, ?_,
      ⟨h32.1,
        fun g2 hg2 hsc0 => by
          rw [show st'.groups = st.groups ++ [newG] from rfl, List.mem_append, List.mem_singleton] at hg2
          rcases hg2 with hg2_old | rfl
          · exact h32.2.1 g2 hg2_old hsc0
          · exact hsc0_act hsc0,
        fun g2 hg2 h48 hl0 hmp0 => by
          rw [show st'.groups = st.groups ++ [newG] from rfl, List.mem_append, List.mem_singleton] at hg2
          rcases hg2 with hg2_old | rfl
          · exact h32.2.2.1 g2 hg2_old h48 hl0 hmp0
          · exact hlast0_sc hl0,
        fun g2 hg2 h48 => by
          rw [show st'.groups = st.groups ++ [newG] from rfl, List.mem_append, List.mem_singleton] at hg2
          rcases hg2 with hg2_old | rfl
          · exact h32.2.2.2 g2 hg2_old h48
          · dsimp only [newG, mkRootMmapGroup, GroupDesc.stride]
            unfold groupStride
            split
            · split
              · omega
              · have := (sizeClassStride_bounds hsc).2; omega
            · omega⟩⟩
    · change ((st.groups ++ [newG]).map GroupDesc.groupId).Nodup
      rw [List.map_append, List.map_singleton, List.nodup_append]
      refine ⟨h24, by simp, ?_⟩
      intro x hx y hy hxy
      subst hxy
      rw [List.mem_singleton] at hy
      rw [List.mem_map] at hx
      obtain ⟨g0, hg0, rfl⟩ := hx
      have hlt := hall_gid_lt g0 hg0
      omega
    · change ((st.groups ++ [newG]).map GroupDesc.metaAddr).Nodup
      rw [List.map_append, List.map_singleton, List.nodup_append]
      refine ⟨h25, by simp, ?_⟩
      intro x hx y hy hxy
      subst hxy
      rw [List.mem_singleton] at hy; subst hy
      exact hmeta_fresh hx
    · intro m hm hmem
      change m ∈ (st.groups ++ [newG]).map GroupDesc.metaAddr at hmem
      rw [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with h_old | rfl
      · exact h26 m hm h_old
      · exact hmeta_not_free hm
    · intro cg hcg pid pidx hp
      rw [show st'.groups = st.groups ++ [newG] from rfl, List.mem_append, List.mem_singleton] at hcg
      rcases hcg with hcg_old | rfl
      · obtain ⟨pg, hpg_mem, hpg_id, hpidx_lt, preq0, off0, hpg_slot⟩ := h28 cg hcg_old pid pidx hp
        exact ⟨pg, List.mem_append_left [newG] hpg_mem, hpg_id, hpidx_lt, preq0, off0, hpg_slot⟩
      · simp [newG, mkRootMmapGroup] at hp
    · -- `activeRings`:
      intro sc0 hsc0
      have hsc0_st : sc0 < st.activeRings.length := by
        simpa [st', insertRootMmapGroupState] using hsc0
      by_cases hsc_eq : sc0 = sc
      · subst hsc_eq
        have hr_set : st'.activeRings[sc0]'hsc0 = [newG.groupId] := by
          simp [st', insertRootMmapGroupState]
        dsimp only
        rw [hr_set]
        refine ⟨by simp, ?_, by simp, ?_⟩
        · intro gid hgid
          rw [List.mem_singleton] at hgid; subst hgid
          exact ⟨newG, List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl, rfl⟩
        · intro i hi gx hgx_mem hgx_id
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          rw [show st'.groups = st.groups ++ [newG] from rfl, List.mem_append, List.mem_singleton] at hgx_mem
          rcases hgx_mem with hgx_old | rfl
          · exfalso
            have hlt := hall_gid_lt gx hgx_old
            simp only [List.getElem_cons_zero] at hgx_id
            omega
          · let rAddrs' := List.map (fun gid => match st'.groups.find? (fun x => x.groupId == gid) with
              | some x => x.metaAddr | none => 0#64) [newG.groupId]
            change newG.prevMeta = ringPrev rAddrs' 0 ∧ newG.nextMeta = ringNext rAddrs' 0
            have hf_new : st'.groups.find? (fun x => x.groupId == newG.groupId) = some newG :=
              find_append_new hall_gid_lt
            have hr_eq : rAddrs' = [metaAddr] := by
              dsimp only [rAddrs', List.map]
              rw [hf_new]
              rfl
            rw [hr_eq]
            simp [ringPrev, ringNext, newG, mkRootMmapGroup]
      · have hr_ne : st'.activeRings[sc0]'hsc0 = st.activeRings[sc0]'hsc0_st := by
          simp [st', insertRootMmapGroupState, List.getElem_set_ne (Ne.symm hsc_eq)]
        have hr0 := h29 sc0 hsc0_st
        dsimp only at hr0 ⊢
        rw [hr_ne]
        refine ⟨hr0.1, ?_, ?_, ?_⟩
        · intro gid hgid
          obtain ⟨gx, hgx_mem, hgx_id, hgx_sc⟩ := hr0.2.1 gid hgid
          exact ⟨gx, List.mem_append_left [newG] hgx_mem, hgx_id, hgx_sc⟩
        · intro gid hgid gx hgx_mem hgx_id
          rw [show st'.groups = st.groups ++ [newG] from rfl, List.mem_append, List.mem_singleton] at hgx_mem
          rcases hgx_mem with hgx_old | rfl
          · exact hr0.2.2.1 gid hgid gx hgx_old hgx_id
          · obtain ⟨g0, hg0_mem, hg0_id, _⟩ := hr0.2.1 gid (List.mem_of_mem_drop hgid)
            have hlt := hall_gid_lt g0 hg0_mem
            omega
        · intro i hi gx hgx_mem hgx_id
          rw [show st'.groups = st.groups ++ [newG] from rfl, List.mem_append, List.mem_singleton] at hgx_mem
          rcases hgx_mem with hgx_old | rfl
          · have hlinks := hr0.2.2.2 i hi gx hgx_old hgx_id
            have hmap_eq :
                List.map (fun gid => match (st.groups ++ [newG]).find? (fun x => x.groupId == gid) with
                  | some x => x.metaAddr | none => 0#64) (st.activeRings[sc0]'hsc0_st) =
                List.map (fun gid => match st.groups.find? (fun x => x.groupId == gid) with
                  | some x => x.metaAddr | none => 0#64) (st.activeRings[sc0]'hsc0_st) := by
              apply List.map_congr_left
              intro gid hgid
              obtain ⟨g0, hg0_mem, rfl, _⟩ := hr0.2.1 gid hgid
              rw [find_append_of_lt hall_gid_lt (hall_gid_lt g0 hg0_mem)]
            let rAddrs' := List.map (fun gid => match st'.groups.find? (fun x => x.groupId == gid) with
              | some x => x.metaAddr | none => 0#64) (st.activeRings[sc0]'hsc0_st)
            change gx.prevMeta = ringPrev rAddrs' i ∧ gx.nextMeta = ringNext rAddrs' i
            dsimp only [rAddrs', st', insertRootMmapGroupState]
            rw [hmap_eq]
            exact hlinks
          · obtain ⟨g0, hg0_mem, hg0_id, _⟩ :=
              hr0.2.1 ((st.activeRings[sc0]'hsc0_st)[i]'hi) (List.getElem_mem hi)
            have hlt := hall_gid_lt g0 hg0_mem
            have heq_id : g0.groupId = newG.groupId := hg0_id.trans hgx_id.symm
            omega
    · -- `hunq`:
      refine ⟨?_, ?_⟩
      · change ((st.groups ++ [newG]).flatMap userAllocIds).Nodup
        have hnew_ids : userAllocIds newG = [] := by
          unfold userAllocIds
          exact filterMap_replicate_none _ (lastIdx + 1) (SlotStatus.free hdr3) rfl
        rw [List.flatMap_append, List.flatMap_singleton, hnew_ids, List.append_nil]
        exact h30.1
      · intro gx hgx_mem hunq_gx
        rw [show st'.groups = st.groups ++ [newG] from rfl, List.mem_append, List.mem_singleton] at hgx_mem
        rcases hgx_mem with hgx_old | rfl
        · apply h30.2 gx hgx_old
          rcases hunq_gx with hge | hnot_in
          · exact Or.inl hge
          · right
            intro hlt_st
            have hlt_st' : gx.sc < st'.activeRings.length := by
              simpa [st', insertRootMmapGroupState] using hlt_st
            by_cases hsc_gx : gx.sc = sc
            · subst hsc_gx
              rw [hring_eq]
              simp
            · have hr_ne : st'.activeRings[gx.sc]'hlt_st' = st.activeRings[gx.sc]'hlt_st := by
                simp [st', insertRootMmapGroupState, List.getElem_set_ne (Ne.symm hsc_gx)]
              rw [← hr_ne]
              exact hnot_in hlt_st'
        · exfalso
          rcases hunq_gx with hge | hnot_in
          · dsimp only [newG, mkRootMmapGroup] at hge; omega
          · have hlt_new : newG.sc < st'.activeRings.length := by
              simp [st', insertRootMmapGroupState, newG, mkRootMmapGroup, h8, hsc]
            have hin_new : newG.groupId ∈ st'.activeRings[newG.sc]'hlt_new := by
              simp [st', insertRootMmapGroupState, newG, mkRootMmapGroup]
            exact hnot_in hlt_new hin_new
    · change 4096 * st.metaAreas.length + ((st.groups ++ [newG]).map GroupDesc.physBytes).sum ≤ MAX_HEAP_PHYS_INIT
      rw [List.map_append, List.map_singleton, List.sum_append, List.sum_cons, List.sum_nil]
      dsimp only [newG, mkRootMmapGroup, GroupDesc.physBytes]
      omega
  refine ⟨hinv', ?_, ?_⟩
  · funext aid
    have hmiss : groupAllocHit newG aid = none := by
      unfold groupAllocHit
      exact zipIdx_findSome_replicate_none _ (lastIdx + 1) 0 (SlotStatus.free hdr3) (fun _ => rfl)
    have hfind_eq : st'.groups.findSome? (groupAllocHit · aid) =
        st.groups.findSome? (groupAllocHit · aid) := by
      dsimp only [st', insertRootMmapGroupState]
      rw [List.findSome?_append]
      simp [hmiss]
    unfold MallocngState.allocTable
    rw [hfind_eq]
    rfl
  · intro k hk
    have hk_ne : sc ≠ k := by omega
    simp [st', insertRootMmapGroupState, List.getElem?_set_ne hk_ne]

/-! ## 3. Nested Slotted Child Group Insertion (`insertNestedGroup_inv`) -/

/-- Newly carved nested slotted child group (`sc < pSc < 48`, `mapPages = 0`, `activeIdx = lastIdx`). -/
def mkNestedChildGroup (st : MallocngState) (pg : GroupDesc) (pIdx pOff : Nat)
    (childMeta : BitVec 64) (sc lastIdx parentReq : Nat) : GroupDesc where
  groupId := st.nextGroupId
  metaAddr := childMeta
  groupAddr := pg.slotAddr pIdx + BitVec.ofNat 64 (16 * pOff)
  prevMeta := childMeta
  nextMeta := childMeta
  availMask := fullSlotMask32 lastIdx
  freedMask := 0#32
  lastIdx := lastIdx
  freeable := true
  sc := sc
  mapPages := 0
  activeIdx := lastIdx
  parentSlot := some (pg.groupId, pIdx)
  nestedBytes := parentReq
  nestingDepth := pg.nestingDepth + 1
  slots := List.replicate (lastIdx + 1) (SlotStatus.free none)

/-- State update committing parent slot `(pPos, pIdx)` to `.nestedGroup` and appending `childG`
    onto empty `activeRings[sc]`. -/
def insertNestedGroupState (st : MallocngState) (pPos : Nat) (pg' : GroupDesc)
    (sc : Nat) (childG : GroupDesc) : MallocngState :=
  { st with
    groups := (st.groups.set pPos pg') ++ [childG]
    nextGroupId := st.nextGroupId + 1
    activeRings := st.activeRings.set sc [childG.groupId] }

/-- Committing parent slot `pIdx = ctz32Pure pg.availMask` (`sc < pg.sc < 48`) to `.nestedGroup`
    and appending the freshly carved child group onto `activeRings[sc] = []` preserves
    `MallocngStateInv`, `allocTable`, and all lower size-class rings `k < sc`. -/
theorem insertNestedGroup_inv {st : MallocngState}
    {pPos pOff sc lastIdx parentReq : Nat}
    {childMeta : BitVec 64}
    (hinv : MallocngStateInv st)
    (hpPos : pPos < st.groups.length)
    (hsc_lt_p : sc < (st.groups[pPos]'hpPos).sc)
    (hpSc : (st.groups[pPos]'hpPos).sc < 48)
    (hpmask_ne : (st.groups[pPos]'hpPos).availMask ≠ 0#32)
    (hring : st.activeRings[sc]? = some [])
    (hmeta_nz : childMeta ≠ 0#64)
    (hmeta_carved : ∃ ma ∈ st.metaAreas, ∃ k < ma.carvedSlots,
      childMeta = ma.base + BitVec.ofNat 64 (24 + 40 * k))
    (hmeta_not_free : childMeta ∉ st.freeMetaRing)
    (hmeta_fresh : childMeta ∉ st.groups.map GroupDesc.metaAddr)
    (hlast : lastIdx < 32)
    (hpOff_le : pOff ≤ 255)
    (hpFit : 16 * pOff + parentReq + 4 ≤ (st.groups[pPos]'hpPos).stride)
    (hcgrp_nz : ((st.groups[pPos]'hpPos).slotAddr (ctz32Pure (st.groups[pPos]'hpPos).availMask) +
      BitVec.ofNat 64 (16 * pOff)) ≠ 0#64)
    (hcgrp_align : ((st.groups[pPos]'hpPos).slotAddr (ctz32Pure (st.groups[pPos]'hpPos).availMask) +
      BitVec.ofNat 64 (16 * pOff)).toNat % 16 = 0)
    (hcgrp_va : ((st.groups[pPos]'hpPos).slotAddr (ctz32Pure (st.groups[pPos]'hpPos).availMask) +
      BitVec.ofNat 64 (16 * pOff)).toNat + parentReq < PURE_USER_VA_LIMIT)
    (hcSmall : (lastIdx + 1) * groupStride sc lastIdx 0 ≤ 0xfffff)
    (hcFit : 12 + (lastIdx + 1) * groupStride sc lastIdx 0 ≤ parentReq)
    (hcStride_ge : sizeClassStride sc ≤ groupStride sc lastIdx 0) :
    let pg := st.groups[pPos]'hpPos
    let pIdx := ctz32Pure pg.availMask
    let pg' : GroupDesc := { pg with
      availMask := popLowestBit32 pg.availMask
      slots := pg.slots.set pIdx (SlotStatus.nestedGroup st.nextGroupId parentReq pOff) }
    let childG := mkNestedChildGroup st pg pIdx pOff childMeta sc lastIdx parentReq
    let st' := insertNestedGroupState st pPos pg' sc childG
    ∃ (hpIdx : pIdx < pg.slots.length) (pHdr3 : Option (BitVec 8 × BitVec 16)),
      pg.slots[pIdx]'hpIdx = .free pHdr3 ∧
      MallocngStateInv st' ∧
      st'.allocTable = st.allocTable ∧
      (∀ k, k < sc → st'.activeRings[k]? = st.activeRings[k]?) := by
  intro pg pIdx pg' childG st'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩ := hinv
  have hsc : sc < 48 := by omega
  have hsc_len : sc < st.activeRings.length := by omega
  have hring_eq : st.activeRings[sc]'hsc_len = [] := by
    have hget? : st.activeRings[sc]? = some (st.activeRings[sc]'hsc_len) :=
      List.getElem?_eq_getElem hsc_len
    rw [hget?] at hring
    exact Option.some.inj hring
  have hpg_wf : GroupWf st pg := h27 pg (List.getElem_mem hpPos)
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17,
    w18, w19, w20, w21, w22, w23, w24⟩ := hpg_wf
  obtain ⟨hpIdx_act, hpIdx_last, _, hbit_p, _, hdisj_p, hlt_act_p, hlt_last_p, hor_p_idx, hor_p_other⟩ :=
    popLowestBit32_props hpmask_ne w7 w6 w19 w18
  have hpIdx_len : pIdx < pg.slots.length := by
    rw [w17]; dsimp only [pIdx, pg] at hpIdx_last ⊢; omega
  have hpFree : ∃ pHdr3, pg.slots[pIdx]'hpIdx_len = .free pHdr3 := by
    have hw_p := w24 pIdx hpIdx_len
    have hbs_true : (((pg.availMask ||| pg.freedMask).getLsbD pIdx) || decide (pg.activeIdx < pIdx)) = true := by
      rw [BitVec.getLsbD_or]
      dsimp only [pIdx, pg] at hbit_p ⊢
      rw [hbit_p]; simp
    cases hsl : pg.slots[pIdx] with
    | free hdr3 => exact ⟨hdr3, rfl⟩
    | userAlloc _ _ _ =>
      rw [hsl] at hw_p; exact False.elim (by rw [hbs_true] at hw_p; exact Bool.noConfusion hw_p.1)
    | nestedGroup _ _ _ =>
      rw [hsl] at hw_p; exact False.elim (by rw [hbs_true] at hw_p; exact Bool.noConfusion hw_p.1)
  obtain ⟨pHdr3, hpSlot_eq⟩ := hpFree
  -- Geometry preservation across `st.groups.set pPos pg' ++ [childG]`:
  have hcg_lift : ∀ cg ∈ st.groups, ∃ cg' ∈ st'.groups,
      cg'.groupId = cg.groupId ∧ cg'.sc = cg.sc ∧ cg'.mapPages = cg.mapPages ∧
      cg'.parentSlot = cg.parentSlot ∧ cg'.nestingDepth = cg.nestingDepth ∧
      cg'.groupAddr = cg.groupAddr ∧ cg'.nestedBytes = cg.nestedBytes := by
    intro cg hcg
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hcg
    have hk_set : k < (st.groups.set pPos pg').length := by simp [hk]
    by_cases hk_eq : k = pPos
    · subst hk_eq
      have hmem_k : (st.groups.set k pg')[k]'hk_set ∈ st.groups.set k pg' :=
        List.getElem_mem hk_set
      have hget : (st.groups.set k pg')[k]'hk_set = pg' := by simp
      rw [hget] at hmem_k
      exact ⟨pg', List.mem_append_left [childG] hmem_k,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have hmem_k : (st.groups.set pPos pg')[k]'hk_set ∈ st.groups.set pPos pg' :=
        List.getElem_mem hk_set
      have hget : (st.groups.set pPos pg')[k]'hk_set = st.groups[k]'hk := by
        simp [List.getElem_set_ne (Ne.symm hk_eq)]
      rw [hget] at hmem_k
      exact ⟨st.groups[k]'hk, List.mem_append_left [childG] hmem_k,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  -- `w23` active-bump uniqueness transfers to `st'.groups` (note `childG.activeIdx = childG.lastIdx`!):
  have hw23_lift : ∀ g0 ∈ st.groups, g0.sc < 48 → g0.activeIdx < g0.lastIdx →
      ∀ g2 ∈ st'.groups, g2.sc = g0.sc → g2.activeIdx < g2.lastIdx → g2.groupId = g0.groupId := by
    intro g0 hg0 hsc0 hact0 g2 hg2 hsc2 hact2
    rw [show st'.groups = (st.groups.set pPos pg') ++ [childG] from rfl,
      List.mem_append, List.mem_singleton] at hg2
    rcases hg2 with hg2_set | rfl
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg2_set
      have hk_st : k < st.groups.length := by simpa using hk
      have hw0 := (h27 g0 hg0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hsc0 hact0
      by_cases hk_eq : k = pPos
      · subst hk_eq
        have hget : (st.groups.set k pg')[k]'hk = pg' := by simp
        rw [hget] at hsc2 hact2 ⊢
        exact hw0 pg (List.getElem_mem hk_st) hsc2 hact2
      · have hget : (st.groups.set pPos pg')[k]'hk = st.groups[k]'hk_st := by
          simp [List.getElem_set_ne (Ne.symm hk_eq)]
        rw [hget] at hsc2 hact2 ⊢
        exact hw0 (st.groups[k]'hk_st) (List.getElem_mem hk_st) hsc2 hact2
    · exfalso
      dsimp only [childG, mkNestedChildGroup] at hact2
      omega
  -- `GroupWf st' childG`:
  obtain ⟨_, _, _, _, _, _, hc_av_lt, hc_av_last, _, _, _⟩ :=
    newGroupMask_props (Nat.le_refl lastIdx) hlast
  have hchild_wf : GroupWf st' childG := by
    have hpDepth := w16.1 hpSc
    refine ⟨by simp [st', insertNestedGroupState, childG, mkNestedChildGroup],
      hmeta_nz, hmeta_carved, hcgrp_nz, hcgrp_align,
      hlast, Nat.le_refl _, rfl, Or.inl hsc,
      fun hmm => False.elim (by dsimp only [childG, mkNestedChildGroup, MMAP_SC] at hmm; omega),
      ⟨fun hnone => False.elim (by simp [childG, mkNestedChildGroup] at hnone),
        fun hpos => False.elim (by dsimp only [childG, mkNestedChildGroup] at hpos; omega)⟩,
      fun hpos => False.elim (by dsimp only [childG, mkNestedChildGroup] at hpos; omega),
      fun _ => ⟨hcSmall, hcFit, hcgrp_va⟩,
      fun _ _ => hcStride_ge,
      Or.inl hcSmall,
      ⟨fun _ => by dsimp only [childG, mkNestedChildGroup, pg] at hsc_lt_p hpDepth ⊢; omega,
        by dsimp only [childG, mkNestedChildGroup, pg] at hpDepth ⊢; omega⟩,
      by simp [childG, mkNestedChildGroup],
      by simp [childG, mkNestedChildGroup],
      hc_av_lt, hc_av_last,
      by simp [childG, mkNestedChildGroup]; exact Nat.two_pow_pos (lastIdx + 1),
      fun _ hgt hle => False.elim (by dsimp only [childG, mkNestedChildGroup] at hgt hle; omega),
      fun _ hact => False.elim (by dsimp only [childG, mkNestedChildGroup] at hact; omega),
      ?_⟩
    intro idx hidx
    have hidx_le : idx ≤ lastIdx := by simp [childG, mkNestedChildGroup] at hidx; omega
    have hsl_eq : childG.slots[idx]'hidx = SlotStatus.free none := by
      simp [childG, mkNestedChildGroup]
    rw [hsl_eq]
    dsimp only [childG, mkNestedChildGroup]
    rw [BitVec.or_zero, fullSlotMask32_getLsbD hlast]
    simp [hidx_le]
  -- `GroupWf st' pg'`:
  have hpg'_wf : GroupWf st' pg' := by
    have hpStride_ge : sizeClassStride pg.sc ≤ pg.stride := w14 hpSc (Or.inl hpmask_ne)
    refine ⟨by dsimp only [st', insertNestedGroupState, pg', pg] at w1 ⊢; omega,
      w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13,
      fun _ _ => hpStride_ge, w15, w16, by simp [pg', w17],
      hdisj_p, hlt_act_p, hlt_last_p, w21, w22,
      fun hsc' hact' => hw23_lift pg (List.getElem_mem hpPos) hsc' hact', ?_⟩
    intro j hj
    have hj_old : j < pg.slots.length := by simpa [pg'] using hj
    by_cases hj_eq : j = pIdx
    · subst hj_eq
      have hget_set : pg'.slots[pIdx]'hj = SlotStatus.nestedGroup st.nextGroupId parentReq pOff := by
        simp [pg']
      rw [hget_set]
      have hbs_false : (((pg'.availMask ||| pg'.freedMask).getLsbD pIdx) || decide (pg'.activeIdx < pIdx)) = false := by
        change (((popLowestBit32 pg.availMask ||| pg.freedMask).getLsbD pIdx) || decide (pg.activeIdx < pIdx)) = false
        dsimp only [pIdx, pg] at hor_p_idx hpIdx_act ⊢
        rw [hor_p_idx]
        simp [show ¬ (st.groups[pPos].activeIdx < ctz32Pure st.groups[pPos].availMask) by omega]
      exact ⟨hbs_false, hpSc, hpOff_le, hpFit, childG,
        List.mem_append_right _ (List.mem_singleton.mpr rfl),
        rfl, hsc_lt_p, rfl, rfl, rfl, rfl, rfl⟩
    · have hget_set : pg'.slots[j]'hj = pg.slots[j]'hj_old := by
        simp [pg', List.getElem_set_ne (Ne.symm hj_eq)]
      rw [hget_set]
      have hor_j : (pg'.availMask ||| pg'.freedMask).getLsbD j = (pg.availMask ||| pg.freedMask).getLsbD j :=
        hor_p_other j (by dsimp only [pIdx, pg] at hj_eq; exact hj_eq)
      have hw_j := w24 j hj_old
      dsimp only at hw_j ⊢
      change (let bitSet := ((pg'.availMask ||| pg'.freedMask).getLsbD j) || decide (pg.activeIdx < j); _)
      rw [hor_j]
      cases hsl : pg.slots[j]'hj_old with
      | free _ => rw [hsl] at hw_j; exact hw_j
      | userAlloc aid0 req0 off0 => rw [hsl] at hw_j; exact hw_j
      | nestedGroup cgid0 preq0 off0 =>
        rw [hsl] at hw_j
        obtain ⟨hb0, hsc0, hoff0, hfit0, cg, hcg_mem, hcg1, hcg2, hcg3, hcg4, hcg5, hcg6, hcg7⟩ := hw_j
        obtain ⟨cg', hcg'_mem, e1, e2, e3, e4, e5, e6, e7⟩ := hcg_lift cg hcg_mem
        exact ⟨hb0, hsc0, hoff0, hfit0, cg', hcg'_mem,
          e1.trans hcg1, by rw [e2]; exact hcg2, e3.trans hcg3, e4.trans hcg4,
          e5.trans hcg5, e6.trans hcg6, hcg7.trans e7.symm⟩
  -- `GroupWf st' g2` for all `g2 ∈ st'.groups`:
  have h27' : ∀ g2 ∈ st'.groups, GroupWf st' g2 := by
    intro g2 hg2
    rw [show st'.groups = (st.groups.set pPos pg') ++ [childG] from rfl,
      List.mem_append, List.mem_singleton] at hg2
    rcases hg2 with hg2_set | rfl
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg2_set
      have hk_st : k < st.groups.length := by simpa using hk
      by_cases hk_eq : k = pPos
      · subst hk_eq
        have hget : (st.groups.set k pg')[k]'hk = pg' := by simp
        rw [hget]
        exact hpg'_wf
      · have hget : (st.groups.set pPos pg')[k]'hk = st.groups[k]'hk_st := by
          simp [List.getElem_set_ne (Ne.symm hk_eq)]
        rw [hget]
        let gk := st.groups[k]'hk_st
        obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17,
          u18, u19, u20, u21, u22, _, u24⟩ := h27 gk (List.getElem_mem hk_st)
        refine ⟨by dsimp only [st', insertNestedGroupState, gk] at u1 ⊢; omega,
          u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17,
          u18, u19, u20, u21, u22,
          fun hsc_k hact_k => hw23_lift gk (List.getElem_mem hk_st) hsc_k hact_k, ?_⟩
        intro j hj
        have uj := u24 j hj
        dsimp only at uj ⊢
        cases hsl : gk.slots[j]'hj with
        | free _ => rw [hsl] at uj; exact uj
        | userAlloc aid0 req0 off0 => rw [hsl] at uj; exact uj
        | nestedGroup cgid0 preq0 off0 =>
          rw [hsl] at uj
          obtain ⟨hb0, hsc0, hoff0, hfit0, cg, hcg_mem, hcg1, hcg2, hcg3, hcg4, hcg5, hcg6, hcg7⟩ := uj
          obtain ⟨cg', hcg'_mem, e1, e2, e3, e4, e5, e6, e7⟩ := hcg_lift cg hcg_mem
          exact ⟨hb0, hsc0, hoff0, hfit0, cg', hcg'_mem,
            e1.trans hcg1, by rw [e2]; exact hcg2, e3.trans hcg3, e4.trans hcg4,
            e5.trans hcg5, e6.trans hcg6, hcg7.trans e7.symm⟩
    · exact hchild_wf
  -- Maps on `st.groups.set pPos pg'`:
  have hgid_set : (st.groups.set pPos pg').map GroupDesc.groupId = st.groups.map GroupDesc.groupId := by
    rw [List.map_set]
    have heq : pg'.groupId = (st.groups.map GroupDesc.groupId)[pPos]'(by simp [hpPos]) := by
      rw [List.getElem_map]
    rw [heq]; exact List.set_getElem_self (by simp [hpPos])
  have hmeta_set : (st.groups.set pPos pg').map GroupDesc.metaAddr = st.groups.map GroupDesc.metaAddr := by
    rw [List.map_set]
    have heq : pg'.metaAddr = (st.groups.map GroupDesc.metaAddr)[pPos]'(by simp [hpPos]) := by
      rw [List.getElem_map]
    rw [heq]; exact List.set_getElem_self (by simp [hpPos])
  have hphys_set : (st.groups.set pPos pg').map GroupDesc.physBytes = st.groups.map GroupDesc.physBytes := by
    rw [List.map_set]
    have heq : pg'.physBytes = (st.groups.map GroupDesc.physBytes)[pPos]'(by simp [hpPos]) := by
      rw [List.getElem_map]; rfl
    rw [heq]; exact List.set_getElem_self (by simp [hpPos])
  have hall_set_lt : ∀ g0 ∈ st.groups.set pPos pg', g0.groupId < childG.groupId := by
    intro g0 hg0
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg0
    have hk_st : k < st.groups.length := by simpa using hk
    by_cases hk_eq : k = pPos
    · subst hk_eq; simp only [List.getElem_set_self]; exact w1
    · simp only [List.getElem_set_ne (Ne.symm hk_eq)]
      exact (h27 (st.groups[k]'hk_st) (List.getElem_mem hk_st)).1
  have hgeom_new : ∀ g2 ∈ st'.groups,
      (∃ g0 ∈ st.groups, g2.sc = g0.sc ∧ g2.activeIdx = g0.activeIdx ∧
        g2.lastIdx = g0.lastIdx ∧ g2.mapPages = g0.mapPages ∧ g2.stride = g0.stride) ∨
      g2 = childG := by
    intro g2 hg2
    rw [show st'.groups = (st.groups.set pPos pg') ++ [childG] from rfl,
      List.mem_append, List.mem_singleton] at hg2
    rcases hg2 with hg2_set | rfl
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg2_set
      have hk_st : k < st.groups.length := by simpa using hk
      by_cases hk_eq : k = pPos
      · subst hk_eq; simp only [List.getElem_set_self]
        exact Or.inl ⟨pg, List.getElem_mem hpPos, rfl, rfl, rfl, rfl, rfl⟩
      · simp only [List.getElem_set_ne (Ne.symm hk_eq)]
        exact Or.inl ⟨st.groups[k]'hk_st, List.getElem_mem hk_st, rfl, rfl, rfl, rfl, rfl⟩
    · exact Or.inr rfl
  have hinv' : MallocngStateInv st' := by
    refine ⟨h1, h2, h3, h4, h5, h6, h7, by simp [st', insertNestedGroupState, h8],
      fun hz => False.elim (by have hnil := (h9 hz).2.2.2.2.2.1; rw [hnil] at hpPos; simp at hpPos),
      h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22, h23, ?_, ?_, ?_, h27', ?_, ?_, ?_, ?_,
      ⟨h32.1,
        fun g2 hg2 hsc0 => by
          rcases hgeom_new g2 hg2 with ⟨g0, hg0, es, ea, el, _, _⟩ | rfl
          · rw [ea, el]; exact h32.2.1 g0 hg0 (es ▸ hsc0)
          · rfl,
        fun g2 hg2 h48 hl0 hmp0 => by
          rcases hgeom_new g2 hg2 with ⟨g0, hg0, es, _, el, em, _⟩ | rfl
          · rw [es, em]; exact h32.2.2.1 g0 hg0 (es ▸ h48) (el ▸ hl0) (em ▸ hmp0)
          · simp [childG, mkNestedChildGroup] at hmp0,
        fun g2 hg2 h48 => by
          rcases hgeom_new g2 hg2 with ⟨g0, hg0, es, _, _, _, estr⟩ | rfl
          · rw [estr]; exact h32.2.2.2 g0 hg0 (es ▸ h48)
          · dsimp only [childG, mkNestedChildGroup, GroupDesc.stride]
            rw [groupStride_multi_slot hsc (Or.inr rfl)]
            have := (sizeClassStride_bounds hsc).2; omega⟩⟩
    · change (((st.groups.set pPos pg') ++ [childG]).map GroupDesc.groupId).Nodup
      rw [List.map_append, List.map_singleton, hgid_set, List.nodup_append]
      refine ⟨h24, by simp, ?_⟩
      intro x hx y hy hxy
      subst hxy
      rw [List.mem_singleton] at hy
      rw [List.mem_map] at hx
      obtain ⟨g0, hg0, rfl⟩ := hx
      have hlt : g0.groupId < st.nextGroupId := (h27 g0 hg0).1
      dsimp only [childG, mkNestedChildGroup] at hy
      omega
    · change (((st.groups.set pPos pg') ++ [childG]).map GroupDesc.metaAddr).Nodup
      rw [List.map_append, List.map_singleton, hmeta_set, List.nodup_append]
      refine ⟨h25, by simp, ?_⟩
      intro x hx y hy hxy
      subst hxy
      rw [List.mem_singleton] at hy; subst hy
      exact hmeta_fresh hx
    · intro m hm hmem
      change m ∈ ((st.groups.set pPos pg') ++ [childG]).map GroupDesc.metaAddr at hmem
      rw [List.map_append, List.map_singleton, hmeta_set, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with h_old | rfl
      · exact h26 m hm h_old
      · exact hmeta_not_free hm
    · -- `parentSlot` witness:
      intro cg hcg pid pidx hp
      rw [show st'.groups = (st.groups.set pPos pg') ++ [childG] from rfl,
        List.mem_append, List.mem_singleton] at hcg
      rcases hcg with hcg_set | rfl
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hcg_set
        have hk_st : k < st.groups.length := by simpa using hk
        have hp_st : (st.groups[k]'hk_st).parentSlot = some (pid, pidx) := by
          by_cases hk_eq : k = pPos
          · subst hk_eq; simpa [pg'] using hp
          · simpa [List.getElem_set_ne (Ne.symm hk_eq)] using hp
        have hcid_eq : ((st.groups.set pPos pg')[k]'hk).groupId = (st.groups[k]'hk_st).groupId := by
          by_cases hk_eq : k = pPos
          · subst hk_eq; simp [pg', pg]
          · simp [List.getElem_set_ne (Ne.symm hk_eq)]
        obtain ⟨par0, hpar0_mem, hpar0_id, hpidx_lt, preq0, off0, hpar0_slot⟩ :=
          h28 (st.groups[k]'hk_st) (List.getElem_mem hk_st) pid pidx hp_st
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hpar0_mem
        have hm_set : m < (st.groups.set pPos pg').length := by simp [hm]
        by_cases hm_eq : m = pPos
        · subst hm_eq
          have hpidx_ne : pidx ≠ pIdx := by
            intro heq; subst heq
            dsimp only [pg] at hpSlot_eq
            rw [hpSlot_eq] at hpar0_slot
            exact SlotStatus.noConfusion hpar0_slot
          have hpg'_mem : pg' ∈ st'.groups := by
            have hmem_m : (st.groups.set m pg')[m]'hm_set ∈ st.groups.set m pg' :=
              List.getElem_mem hm_set
            have hget_m : (st.groups.set m pg')[m]'hm_set = pg' := by simp
            rw [hget_m] at hmem_m
            exact List.mem_append_left [childG] hmem_m
          refine ⟨pg', hpg'_mem, hpar0_id, by simpa [pg', pg] using hpidx_lt, preq0, off0, ?_⟩
          simp only [pg', pg, List.getElem_set_ne (Ne.symm hpidx_ne), hcid_eq]
          exact hpar0_slot
        · have hmem_m : (st.groups.set pPos pg')[m]'hm_set ∈ st.groups.set pPos pg' :=
            List.getElem_mem hm_set
          have hget_m : (st.groups.set pPos pg')[m]'hm_set = st.groups[m]'hm := by
            simp [List.getElem_set_ne (Ne.symm hm_eq)]
          rw [hget_m] at hmem_m
          refine ⟨st.groups[m]'hm,
            List.mem_append_left [childG] hmem_m,
            hpar0_id, hpidx_lt, preq0, off0, ?_⟩
          rw [hcid_eq]; exact hpar0_slot
      · -- `cg = childG`: parent is `pg'` at `(pg.groupId, pIdx)`!
        simp only [childG, mkNestedChildGroup, Option.some.injEq, Prod.mk.injEq] at hp
        rcases hp with ⟨rfl, rfl⟩
        have hpg'_mem : pg' ∈ st'.groups := by
          have hp_set : pPos < (st.groups.set pPos pg').length := by simp [hpPos]
          have hmem_p : (st.groups.set pPos pg')[pPos]'hp_set ∈ st.groups.set pPos pg' :=
            List.getElem_mem hp_set
          have hget_p : (st.groups.set pPos pg')[pPos]'hp_set = pg' := by simp
          rw [hget_p] at hmem_p
          exact List.mem_append_left [childG] hmem_p
        refine ⟨pg', hpg'_mem, rfl, by simpa [pg'] using hpIdx_len, parentReq, pOff, ?_⟩
        simp [pg', childG, mkNestedChildGroup]
    · -- `activeRings`:
      intro sc0 hsc0
      have hsc0_st : sc0 < st.activeRings.length := by
        simpa [st', insertNestedGroupState] using hsc0
      by_cases hsc_eq : sc0 = sc
      · subst hsc_eq
        have hr_set : st'.activeRings[sc0]'hsc0 = [childG.groupId] := by
          simp [st', insertNestedGroupState]
        dsimp only
        rw [hr_set]
        refine ⟨by simp, ?_, by simp, ?_⟩
        · intro gid hgid
          rw [List.mem_singleton] at hgid; subst hgid
          exact ⟨childG, List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl, rfl⟩
        · intro i hi gx hgx_mem hgx_id
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          rw [show st'.groups = (st.groups.set pPos pg') ++ [childG] from rfl,
            List.mem_append, List.mem_singleton] at hgx_mem
          rcases hgx_mem with hgx_set | rfl
          · exfalso
            have hlt := hall_set_lt gx hgx_set
            simp only [List.getElem_cons_zero] at hgx_id
            omega
          · let rAddrs' := List.map (fun gid => match st'.groups.find? (fun x => x.groupId == gid) with
              | some x => x.metaAddr | none => 0#64) [childG.groupId]
            change childG.prevMeta = ringPrev rAddrs' 0 ∧ childG.nextMeta = ringNext rAddrs' 0
            have hf_new : st'.groups.find? (fun x => x.groupId == childG.groupId) = some childG :=
              find_append_new hall_set_lt
            have hr_eq : rAddrs' = [childMeta] := by
              dsimp only [rAddrs', List.map]
              rw [hf_new]
              rfl
            rw [hr_eq]
            simp [ringPrev, ringNext, childG, mkNestedChildGroup]
      · have hr_ne : st'.activeRings[sc0]'hsc0 = st.activeRings[sc0]'hsc0_st := by
          simp [st', insertNestedGroupState, List.getElem_set_ne (Ne.symm hsc_eq)]
        have hr0 := h29 sc0 hsc0_st
        dsimp only at hr0 ⊢
        rw [hr_ne]
        refine ⟨hr0.1, ?_, ?_, ?_⟩
        · intro gid hgid
          obtain ⟨gx, hgx_mem, hgx_id, hgx_sc⟩ := hr0.2.1 gid hgid
          obtain ⟨gx', hgx'_mem, e1, e2, _⟩ := hcg_lift gx hgx_mem
          exact ⟨gx', hgx'_mem, e1.trans hgx_id, e2.trans hgx_sc⟩
        · intro gid hgid gx hgx_mem hgx_id
          rw [show st'.groups = (st.groups.set pPos pg') ++ [childG] from rfl,
            List.mem_append, List.mem_singleton] at hgx_mem
          rcases hgx_mem with hgx_set | rfl
          · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hgx_set
            have hk_st : k < st.groups.length := by simpa using hk
            by_cases hk_eq : k = pPos
            · subst hk_eq
              simp only [List.getElem_set_self] at hgx_id
              have hp_zero := (hr0.2.2.1 gid hgid pg (List.getElem_mem hk_st) hgx_id).1
              exact False.elim (hpmask_ne hp_zero)
            · simp only [List.getElem_set_ne (Ne.symm hk_eq)] at hgx_id ⊢
              exact hr0.2.2.1 gid hgid (st.groups[k]'hk_st) (List.getElem_mem hk_st) hgx_id
          · obtain ⟨g0, hg0_mem, hg0_id, _⟩ := hr0.2.1 gid (List.mem_of_mem_drop hgid)
            have hlt : g0.groupId < st.nextGroupId := (h27 g0 hg0_mem).1
            dsimp only [childG, mkNestedChildGroup] at hgx_id
            omega
        · intro i hi gx hgx_mem hgx_id
          rw [show st'.groups = (st.groups.set pPos pg') ++ [childG] from rfl,
            List.mem_append, List.mem_singleton] at hgx_mem
          rcases hgx_mem with hgx_set | rfl
          · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hgx_set
            have hk_st : k < st.groups.length := by simpa using hk
            have hprev_eq : ((st.groups.set pPos pg')[k]'hk).prevMeta = (st.groups[k]'hk_st).prevMeta ∧
                ((st.groups.set pPos pg')[k]'hk).nextMeta = (st.groups[k]'hk_st).nextMeta ∧
                (st.groups[k]'hk_st).groupId = ((st.groups.set pPos pg')[k]'hk).groupId := by
              by_cases hk_eq : k = pPos
              · subst hk_eq; simp [pg', pg]
              · simp [List.getElem_set_ne (Ne.symm hk_eq)]
            have hlinks := hr0.2.2.2 i hi (st.groups[k]'hk_st) (List.getElem_mem hk_st)
              (hprev_eq.2.2.trans hgx_id)
            have hmap_eq :
                List.map (fun gid => match ((st.groups.set pPos pg') ++ [childG]).find?
                  (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64)
                  (st.activeRings[sc0]'hsc0_st) =
                List.map (fun gid => match st.groups.find? (fun x => x.groupId == gid) with
                  | some x => x.metaAddr | none => 0#64) (st.activeRings[sc0]'hsc0_st) := by
              apply List.map_congr_left
              intro gid hgid
              obtain ⟨g0, hg0_mem, rfl, _⟩ := hr0.2.1 gid hgid
              have hlt : g0.groupId < childG.groupId := (h27 g0 hg0_mem).1
              rw [find_append_of_lt hall_set_lt hlt]
              exact find_set_metaAddr st.groups pPos hpPos pg' rfl rfl g0.groupId
            let rAddrs' := List.map (fun gid => match st'.groups.find? (fun x => x.groupId == gid) with
              | some x => x.metaAddr | none => 0#64) (st.activeRings[sc0]'hsc0_st)
            change ((st.groups.set pPos pg')[k]'hk).prevMeta = ringPrev rAddrs' i ∧
              ((st.groups.set pPos pg')[k]'hk).nextMeta = ringNext rAddrs' i
            dsimp only [rAddrs', st', insertNestedGroupState]
            rw [hprev_eq.1, hprev_eq.2.1, hmap_eq]
            exact hlinks
          · obtain ⟨g0, hg0_mem, hg0_id, _⟩ :=
              hr0.2.1 ((st.activeRings[sc0]'hsc0_st)[i]'hi) (List.getElem_mem hi)
            have hlt : g0.groupId < st.nextGroupId := (h27 g0 hg0_mem).1
            have heq_id : g0.groupId = childG.groupId := hg0_id.trans hgx_id.symm
            dsimp only [childG, mkNestedChildGroup] at heq_id
            omega
    · -- `hunq`:
      refine ⟨?_, ?_⟩
      · change (((st.groups.set pPos pg') ++ [childG]).flatMap userAllocIds).Nodup
        have hc_ids : userAllocIds childG = [] := by
          unfold userAllocIds
          exact filterMap_replicate_none _ (lastIdx + 1) (SlotStatus.free none) rfl
        have hp_ids : userAllocIds pg' = userAllocIds pg := by
          unfold userAllocIds
          exact filterMap_set_eq_of_eq _ pg.slots pIdx hpIdx_len
            (SlotStatus.nestedGroup st.nextGroupId parentReq pOff) (by simp [hpSlot_eq])
        rw [List.flatMap_append, List.flatMap_singleton, hc_ids, List.append_nil,
          flatMap_set_eq_of_eq userAllocIds st.groups pPos hpPos pg' hp_ids]
        exact h30.1
      · intro gx hgx_mem hunq_gx
        rw [show st'.groups = (st.groups.set pPos pg') ++ [childG] from rfl,
          List.mem_append, List.mem_singleton] at hgx_mem
        rcases hgx_mem with hgx_set | rfl
        · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hgx_set
          have hk_st : k < st.groups.length := by simpa using hk
          have hunq_st : (st.groups[k]'hk_st).sc ≥ 48 ∨
              ∀ (hsc_k : (st.groups[k]'hk_st).sc < st.activeRings.length),
                (st.groups[k]'hk_st).groupId ∉ st.activeRings[(st.groups[k]'hk_st).sc]'hsc_k := by
            have hsc_eq_k : ((st.groups.set pPos pg')[k]'hk).sc = (st.groups[k]'hk_st).sc ∧
                ((st.groups.set pPos pg')[k]'hk).groupId = (st.groups[k]'hk_st).groupId := by
              by_cases hk_eq : k = pPos
              · subst hk_eq; simp [pg', pg]
              · simp [List.getElem_set_ne (Ne.symm hk_eq)]
            rcases hunq_gx with hge | hnot_in
            · rw [hsc_eq_k.1] at hge; exact Or.inl hge
            · right
              intro hsc_k
              have hsc_k' : ((st.groups.set pPos pg')[k]'hk).sc < st'.activeRings.length := by
                rw [hsc_eq_k.1]; simpa [st', insertNestedGroupState] using hsc_k
              by_cases hsc_eq_sc : (st.groups[k]'hk_st).sc = sc
              · have hget? := List.getElem?_eq_getElem hsc_k
                have hopt : st.activeRings[(st.groups[k]'hk_st).sc]? = some [] := by
                  rw [hsc_eq_sc]; exact hring
                rw [hopt] at hget?
                rw [← Option.some.inj hget?]; simp
              · have hnot' := hnot_in hsc_k'
                have hne' : sc ≠ ((st.groups.set pPos pg')[k]'hk).sc := by
                  rw [hsc_eq_k.1]; exact Ne.symm hsc_eq_sc
                have hget?' := List.getElem?_eq_getElem hsc_k'
                have hget? := List.getElem?_eq_getElem hsc_k
                have hopt_eq : st'.activeRings[((st.groups.set pPos pg')[k]'hk).sc]? =
                    st.activeRings[(st.groups[k]'hk_st).sc]? := by
                  dsimp only [st', insertNestedGroupState]
                  rw [List.getElem?_set_ne hne', hsc_eq_k.1]
                rw [hget?', hget?] at hopt_eq
                rw [Option.some.inj hopt_eq, hsc_eq_k.2] at hnot'; exact hnot'
          by_cases hk_eq : k = pPos
          · subst hk_eq
            have hunq_p := h30.2 pg (List.getElem_mem hk_st) hunq_st
            exact False.elim (hpmask_ne (hunq_p.2.2 hpSc).1)
          · simp only [List.getElem_set_ne (Ne.symm hk_eq)]
            exact h30.2 (st.groups[k]'hk_st) (List.getElem_mem hk_st) hunq_st
        · exfalso
          rcases hunq_gx with hge | hnot_in
          · dsimp only [childG, mkNestedChildGroup] at hge; omega
          · have hlt_new : childG.sc < st'.activeRings.length := by
              simp [st', insertNestedGroupState, childG, mkNestedChildGroup, h8, hsc]
            have hin_new : childG.groupId ∈ st'.activeRings[childG.sc]'hlt_new := by
              simp [st', insertNestedGroupState, childG, mkNestedChildGroup]
            exact hnot_in hlt_new hin_new
    · change 4096 * st.metaAreas.length +
        (((st.groups.set pPos pg') ++ [childG]).map GroupDesc.physBytes).sum ≤ MAX_HEAP_PHYS_INIT
      rw [List.map_append, List.map_singleton, hphys_set, List.sum_append, List.sum_cons, List.sum_nil]
      dsimp only [childG, mkNestedChildGroup, GroupDesc.physBytes]
      omega
  refine ⟨hpIdx_len, pHdr3, hpSlot_eq, hinv', ?_, ?_⟩
  · funext aid
    have hc_miss : groupAllocHit childG aid = none := by
      unfold groupAllocHit
      exact zipIdx_findSome_replicate_none _ (lastIdx + 1) 0 (SlotStatus.free none) (fun _ => rfl)
    have hp_eq : groupAllocHit pg' aid = groupAllocHit pg aid := by
      unfold groupAllocHit
      let fSlot : SlotStatus × Nat → Option (List (BitVec 8)) := fun (sl, sidx) =>
        match sl with
        | .userAlloc aid0 req0 off0 =>
          if aid0 == aid then
            let p := pg.slotAddr sidx + BitVec.ofNat 64 (16 * off0)
            some (encodeBlockInfo {
              ptr := p, reqSize := req0, groupId := pg.groupId,
              slotIdx := sidx, offUnits := off0, sc := pg.sc, mapPages := pg.mapPages })
          else none
        | _ => none
      change ((pg.slots.set pIdx (SlotStatus.nestedGroup st.nextGroupId parentReq pOff)).zipIdx 0).findSome? fSlot =
        (pg.slots.zipIdx 0).findSome? fSlot
      apply zipIdx_findSome_set_eq fSlot pg.slots pIdx 0 hpIdx_len
        (SlotStatus.nestedGroup st.nextGroupId parentReq pOff)
      dsimp only [fSlot]
      rw [hpSlot_eq]
    have hfind_eq : st'.groups.findSome? (groupAllocHit · aid) =
        st.groups.findSome? (groupAllocHit · aid) := by
      dsimp only [st', insertNestedGroupState]
      rw [List.findSome?_append]
      simp [hc_miss, findSome_set_eq (groupAllocHit · aid) st.groups pPos hpPos pg' hp_eq]
    unfold MallocngState.allocTable
    rw [hfind_eq]
    rfl
  · intro k hk
    have hk_ne : sc ≠ k := by omega
    simp [st', insertNestedGroupState, List.getElem?_set_ne hk_ne]

end VerifiedLibraries.Mallocng.Pure

end
