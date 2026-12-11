/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure
public import VerifiedLibraries.Mallocng.Proofs.Pure.Constants
public import VerifiedLibraries.Mallocng.Proofs.Pure.SizeClass
public import VerifiedLibraries.Mallocng.Proofs.Pure.Enframe
public import VerifiedLibraries.Mallocng.Proofs.Pure.Model
public import VerifiedLibraries.Mallocng.Proofs.Pure.GroupInsertPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotNewPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.FreePure
public import VerifiedLibraries.Mallocng.Proofs.Pure.ReallocSlackPure

/-!
# Pure `realloc` / `__libc_realloc` Transitions & Budget Arithmetic (`VerifiedLibraries.Mallocng.Proofs.Pure.ReallocPure`)

Pure state transitions, `MallocngStateInv` preservation, consolidation-invariant preservation,
`get_meta` arithmetic, and physical/`vaSlots` budget inequalities across all three paths of
`__libc_realloc`:
1. In-place slack resize (`inPlaceResizeState` / `inPlaceResize_inv`),
2. `sc = MMAP_SC` (`63`) same-page-count & `mremap(MREMAP_MAYMOVE)` growth
   (`mremapResizeState` / `mremapResize_inv`),
3. Fallback `malloc(newReq) + memcpy + free(ptr)` budget reconciliation.

Imports **only** `ProofLib.Pure` and `VerifiedLibraries.Mallocng.Proofs.Pure.*`
(`pure-import-boundary`).
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng.Pure





/-! ## 3. `MMAP_SC` (`sc = 63`) Same-Page & `mremap` Resize (`mremapResizeState` & `mremapResize_inv`) -/

/-- Updated `MMAP_SC` `GroupDesc` after same-page-count resize or `mremap(MREMAP_MAYMOVE)`. -/
def mremapResizeGroup (g : GroupDesc) (newGroupAddr : BitVec 64)
    (newPages allocId newReq off : Nat) : GroupDesc :=
  { g with
    groupAddr := newGroupAddr
    mapPages := newPages
    slots := [.userAlloc allocId newReq off] }

/-- Pure state transition for `sc = MMAP_SC` (`63`) resize (`__libc_realloc+0x35c..+0x3d0`). -/
def mremapResizeState (st : MallocngState) (gPos : Nat)
    (newGroupAddr : BitVec 64) (newPages allocId newReq off : Nat) : MallocngState :=
  match st.groups[gPos]? with
  | none => st
  | some g =>
      { st with
        groups := st.groups.set gPos
          (mremapResizeGroup g newGroupAddr newPages allocId newReq off) }

private theorem sum_set_nat (xs : List Nat) (i : Nat) (hi : i < xs.length) (v : Nat) :
    (xs.set i v).sum + xs[i]'hi = xs.sum + v := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero => simp [List.set, List.sum_cons]; omega
    | succ j =>
      have hj : j < rest.length := by simpa using hi
      have hrec := ih j hj
      simp only [List.set, List.sum_cons, List.getElem_cons_succ]
      omega

theorem mremapResize_inv {st : MallocngState}
    {gPos allocId oldReq newReq off : Nat}
    {newGroupAddr : BitVec 64} {newPages : Nat}
    (hinv : MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq off)
    (hsc63 : (st.groups[gPos]'hgPos).sc = MMAP_SC)
    (hnew_pg : newPages * 4096 = mmapAllocPageBytes newReq (16 * off))
    (haddr_min : PURE_MMAP_MIN_ADDR ≤ newGroupAddr.toNat)
    (haddr_pg : newGroupAddr.toNat % 4096 = 0)
    (haddr_va : newGroupAddr.toNat + newPages * 4096 ≤ PURE_USER_VA_LIMIT)
    (hcap_new : 4096 * st.metaAreas.length +
      ((st.groups.map GroupDesc.physBytes).sum + newPages * 4096 -
        (st.groups[gPos]'hgPos).mapPages * 4096) ≤ MAX_HEAP_PHYS_INIT) :
    let g := st.groups[gPos]'hgPos
    let g' := mremapResizeGroup g newGroupAddr newPages allocId newReq off
    let st' := mremapResizeState st gPos newGroupAddr newPages allocId newReq off
    let newInfo : BlockInfo := {
      ptr := g'.slotAddr 0 + BitVec.ofNat 64 (16 * off)
      reqSize := newReq
      groupId := g.groupId
      slotIdx := 0
      offUnits := off
      sc := MMAP_SC
      mapPages := newPages
    }
    MallocngStateInv st' ∧
    st'.allocTable = (fun k' => if k' = allocId then some (encodeBlockInfo newInfo) else st.allocTable k') ∧
    st'.metaAreas.length = st.metaAreas.length ∧
    (st'.groups.map GroupDesc.physBytes).sum + g.mapPages * 4096 =
      (st.groups.map GroupDesc.physBytes).sum + newPages * 4096 := by
  intro g g' st' newInfo
  have hst' : st' = { st with groups := st.groups.set gPos g' } := by
    simp [st', mremapResizeState, hgPos, g, g']
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29,
    ⟨h30a, h30b⟩, h31, h32⟩ := hinv
  have hgw : GroupWf st g := h27 g (List.getElem_mem hgPos)
  have hsf := reallocSlotFacts_of_userAlloc hgw hidx0 hsl
  obtain ⟨w1, w2, w3, _, _, w6, w7, w8, w9, w10, _, w12, _, _, _,
    w16, w17, w18, w19, w20, w21, w22, _, _⟩ := hgw
  obtain ⟨hlast0, hmp_old_pos, hps_none⟩ := w10 hsc63
  have hsl_len1 : g.slots.length = 1 := by omega
  have hnp_pos : 0 < newPages := by
    have hge := mmapAllocPageBytes_ge newReq (16 * off)
    omega
  have haddr_nz : newGroupAddr ≠ 0#64 := by
    intro hz; rw [hz] at haddr_min; unfold PURE_MMAP_MIN_ADDR at haddr_min; simp at haddr_min
  have haddr_al16 : newGroupAddr.toNat % 16 = 0 := by omega
  have hstr_new : g'.stride = newPages * 4096 - 16 := by
    unfold GroupDesc.stride; dsimp only [g', mremapResizeGroup, g]; rw [hsc63]; exact groupStride_mmap
  have hfit_new : 16 * off + newReq + 4 ≤ g'.stride := by
    have hge := mmapAllocPageBytes_ge newReq (16 * off)
    omega
  have hslack_lt : (newPages * 4096) - (16 + 16 * off + newReq + 4) < 4096 := by
    have hslk := mmapAllocPageBytes_slack_lt_page newReq (16 * off)
    omega
  have hgid_map : (st'.groups.map GroupDesc.groupId) = (st.groups.map GroupDesc.groupId) := by
    rw [hst']; exact map_set_eq_of_eq GroupDesc.groupId st.groups gPos hgPos g' rfl
  have hmeta_map : (st'.groups.map GroupDesc.metaAddr) = (st.groups.map GroupDesc.metaAddr) := by
    rw [hst']; exact map_set_eq_of_eq GroupDesc.metaAddr st.groups gPos hgPos g' rfl
  have hua_g : userAllocIds g = [allocId] := by
    unfold userAllocIds
    cases hs : g.slots with
    | nil => rw [hs] at hsl_len1; simp at hsl_len1
    | cons s0 rest =>
      have hr : rest = [] := by rw [hs] at hsl_len1; simpa using hsl_len1
      subst hr
      have hs0 : s0 = .userAlloc allocId oldReq off := by simpa [g, hs] using hsl
      subst hs0; rfl
  have hua_eq : userAllocIds g' = userAllocIds g := by
    rw [hua_g]; rfl
  have hflat_eq : (st'.groups.flatMap userAllocIds) = (st.groups.flatMap userAllocIds) := by
    rw [hst']; exact flatMap_set_eq_of_eq userAllocIds st.groups gPos hgPos g' hua_eq
  have hphys_sum : (st'.groups.map GroupDesc.physBytes).sum + g.mapPages * 4096 =
      (st.groups.map GroupDesc.physBytes).sum + newPages * 4096 := by
    rw [hst', List.map_set]
    have hm := sum_set_nat (st.groups.map GroupDesc.physBytes) gPos (by simp [hgPos]) g'.physBytes
    simpa [g', mremapResizeGroup, GroupDesc.physBytes, g] using hm
  have hgw_all : ∀ gx ∈ st'.groups, GroupWf st' gx := by
    rw [hst']
    intro gx hgx_mem
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hgx_mem
    have hk_old : k < st.groups.length := by simpa using hk
    by_cases hkg : k = gPos
    · subst k
      simp only [List.getElem_set_self]
      have hnb0 : g.nestedBytes = 0 := (w12 hmp_old_pos).1
      have hsc63_g : g.sc = MMAP_SC := hsc63
      unfold GroupWf
      dsimp only [g', mremapResizeGroup]
      refine ⟨w1, w2, w3, haddr_nz, haddr_al16, w6, w7, w8, w9,
        fun _ => ⟨hlast0, hnp_pos, hps_none⟩,
        ⟨fun _ => hnp_pos, fun _ => hps_none⟩,
        fun _ => ⟨hnb0, haddr_min, haddr_pg, by change 16 + (g.lastIdx + 1) * g'.stride ≤ newPages * 4096; rw [hlast0, hstr_new]; omega, haddr_va⟩,
        fun h0 => absurd h0 (by omega),
        fun h48 => absurd h48 (by rw [hsc63_g]; unfold MMAP_SC; omega),
        Or.inr hlast0, w16, by simp [hlast0],
        w18, w19, w20, w21, w22,
        fun h48 => absurd h48 (by rw [hsc63_g]; unfold MMAP_SC; omega), ?_⟩
      intro j hj
      have hj0 : j = 0 := by simp at hj; omega
      subst j
      have hbs0 : (((g.availMask ||| g.freedMask).getLsbD 0) || decide (g.activeIdx < 0)) = false := by
        rw [Bool.or_eq_false_iff, BitVec.getLsbD_or, Bool.or_eq_false_iff, decide_eq_false_iff_not]
        exact ⟨⟨hsf.avail_false, hsf.freed_false⟩, by omega⟩
      simp only [List.getElem_cons_zero]
      exact ⟨hbs0, hsf.aid_lt, hsf.off_le255, hfit_new, fun _ => hsc63_g, fun _ => hslack_lt⟩
    · simp only [List.getElem_set_ne (Ne.symm hkg)]
      let gk := st.groups[k]'hk_old
      have hgwk : GroupWf st gk := h27 gk (List.getElem_mem hk_old)
      obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15,
        u16, u17, u18, u19, u20, u21, u22, u23, u24⟩ := hgwk
      unfold GroupWf
      refine ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15,
        u16, u17, u18, u19, u20, u21, u22, ?_, ?_⟩
      · intro hsc_k hact_lt g2 hg2_mem hsc2 hact2
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg2_mem
        have hj_old : j < st.groups.length := by simpa using hj
        by_cases hjg : j = gPos
        · subst j
          simp only [List.getElem_set_self, g', mremapResizeGroup] at hsc2
          have : g.sc < 48 := hsc2 ▸ hsc_k
          rw [hsc63] at this; unfold MMAP_SC at this; omega
        · simp only [List.getElem_set_ne (Ne.symm hjg)] at hsc2 hact2 ⊢
          exact u23 hsc_k hact_lt _ (List.getElem_mem hj_old) hsc2 hact2
      · intro j hj
        have hw_j := u24 j hj
        cases hsl_j : gk.slots[j]'hj with
        | free h3 => rw [hsl_j] at hw_j; exact hw_j
        | userAlloc aid req off2 => rw [hsl_j] at hw_j; exact hw_j
        | nestedGroup cgid preq off2 =>
          rw [hsl_j] at hw_j
          obtain ⟨nb1, nb2, nb3, nb4, cg, hcg_mem, hcg_id, hcg_sc, hcg_mp, hcg_ps, hcg_nd, hcg_ga, hcg_pr⟩ := hw_j
          obtain ⟨ci, hci, rfl⟩ := List.mem_iff_getElem.mp hcg_mem
          have hci_ne : ci ≠ gPos := by
            intro heq; subst ci
            have : g.sc < 48 := Nat.lt_trans hcg_sc nb2
            rw [hsc63] at this; unfold MMAP_SC at this; omega
          refine ⟨nb1, nb2, nb3, nb4, (st.groups.set gPos g')[ci]'(by simpa using hci),
            List.getElem_mem _, ?_⟩
          simp only [List.getElem_set_ne (Ne.symm hci_ne)]
          exact ⟨hcg_id, hcg_sc, hcg_mp, hcg_ps, hcg_nd, hcg_ga, hcg_pr⟩
  have hparent_all : ∀ gx ∈ st'.groups, ∀ pid pidx, gx.parentSlot = some (pid, pidx) →
      ∃ pg ∈ st'.groups, pg.groupId = pid ∧
        ∃ (h : pidx < pg.slots.length) (preq off2 : Nat),
          pg.slots[pidx]'h = .nestedGroup gx.groupId preq off2 := by
    rw [hst']
    intro gx hgx_mem pid pidx hps
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hgx_mem
    have hk_old : k < st.groups.length := by simpa using hk
    have hkg_ne : k ≠ gPos := by
      intro heq; subst k
      simp only [List.getElem_set_self, g', mremapResizeGroup] at hps
      rw [hps_none] at hps; nomatch hps
    simp only [List.getElem_set_ne (Ne.symm hkg_ne)] at hps ⊢
    obtain ⟨pg, hpg_mem, hpg_id, hpidx, preq, off2, hpg_sl⟩ :=
      h28 _ (List.getElem_mem hk_old) pid pidx hps
    obtain ⟨pi, hpi, rfl⟩ := List.mem_iff_getElem.mp hpg_mem
    have hpi_ne : pi ≠ gPos := by
      intro heq; subst pi
      have hp0 : pidx = 0 := by have : pidx < g.slots.length := hpidx; omega
      subst pidx; change g.slots[0]'hidx0 = _ at hpg_sl; rw [hsl] at hpg_sl; nomatch hpg_sl
    refine ⟨(st.groups.set gPos g')[pi]'(by simpa using hpi), List.getElem_mem _, ?_⟩
    simp only [List.getElem_set_ne (Ne.symm hpi_ne)]
    exact ⟨hpg_id, hpidx, preq, off2, hpg_sl⟩
  have hrings_all : ∀ (sc : Nat) (hsc : sc < st'.activeRings.length),
      let ring := st'.activeRings[sc]'hsc
      ring.Nodup ∧
      (∀ gid ∈ ring, ∃ gx ∈ st'.groups, gx.groupId = gid ∧ gx.sc = sc) ∧
      (∀ gid ∈ ring.drop 1, ∀ gx ∈ st'.groups, gx.groupId = gid →
        gx.availMask = 0#32 ∧ gx.freedMask ≠ 0#32) ∧
      (∀ (i : Nat) (hi : i < ring.length), ∀ gx ∈ st'.groups, gx.groupId = ring[i]'hi →
        let ringAddrs := ring.map fun gid =>
          match st'.groups.find? (fun x => x.groupId == gid) with
          | some x => x.metaAddr
          | none => 0#64
        gx.prevMeta = ringPrev ringAddrs i ∧ gx.nextMeta = ringNext ringAddrs i) := by
    rw [hst']
    intro sc hsc
    obtain ⟨r1, r2, r3, r4⟩ := h29 sc hsc
    refine ⟨r1, ?_, ?_, ?_⟩
    · intro gid hgid
      obtain ⟨gx, hgx_m, hgx_id, hgx_sc⟩ := r2 gid hgid
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hgx_m
      refine ⟨(st.groups.set gPos g')[k]'(by simpa using hk), List.getElem_mem _, ?_⟩
      by_cases hkg : k = gPos
      · subst k; simp [g', mremapResizeGroup, g, hgx_id, hgx_sc]
      · simp [List.getElem_set_ne (Ne.symm hkg), hgx_id, hgx_sc]
    · intro gid hgid gx hgx_m hgx_id
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hgx_m
      have hk_old : k < st.groups.length := by simpa using hk
      by_cases hkg : k = gPos
      · subst k; simp only [List.getElem_set_self, g', mremapResizeGroup] at hgx_id ⊢
        exact r3 gid hgid g (List.getElem_mem hgPos) hgx_id
      · simp only [List.getElem_set_ne (Ne.symm hkg)] at hgx_id ⊢
        exact r3 gid hgid _ (List.getElem_mem hk_old) hgx_id
    · intro i hi gx hgx_m hgx_id
      have hmap_eq : (st.activeRings[sc]'hsc).map (fun gid =>
          match (st.groups.set gPos g').find? (fun x => x.groupId == gid) with
          | some x => x.metaAddr | none => 0#64) =
        (st.activeRings[sc]'hsc).map (fun gid =>
          match st.groups.find? (fun x => x.groupId == gid) with
          | some x => x.metaAddr | none => 0#64) := by
        apply List.map_congr_left; intro gid _
        exact find_set_metaAddr st.groups gPos hgPos g' rfl rfl gid
      dsimp only; rw [hmap_eq]
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hgx_m
      have hk_old : k < st.groups.length := by simpa using hk
      by_cases hkg : k = gPos
      · subst k; simp only [List.getElem_set_self, g', mremapResizeGroup] at hgx_id ⊢
        exact r4 i hi g (List.getElem_mem hgPos) hgx_id
      · simp only [List.getElem_set_ne (Ne.symm hkg)] at hgx_id ⊢
        exact r4 i hi _ (List.getElem_mem hk_old) hgx_id
  have hunlinked : ∀ gx ∈ st'.groups,
      (gx.sc ≥ 48 ∨ ∀ (hsc : gx.sc < st'.activeRings.length), gx.groupId ∉ st'.activeRings[gx.sc]'hsc) →
        gx.prevMeta = 0#64 ∧ gx.nextMeta = 0#64 ∧
        (gx.sc < 48 → gx.availMask = 0#32 ∧ gx.freedMask = 0#32) := by
    rw [hst']
    intro gx hgx_m hcond
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hgx_m
    have hk_old : k < st.groups.length := by simpa using hk
    by_cases hkg : k = gPos
    · subst k; simp only [List.getElem_set_self, g', mremapResizeGroup] at hcond ⊢
      exact h30b g (List.getElem_mem hgPos) hcond
    · simp only [List.getElem_set_ne (Ne.symm hkg)] at hcond ⊢
      exact h30b _ (List.getElem_mem hk_old) hcond
  have hle_sum : g.mapPages * 4096 ≤ (st.groups.map GroupDesc.physBytes).sum := by
    have hmem_p : g.physBytes ∈ st.groups.map GroupDesc.physBytes :=
      List.mem_map_of_mem (List.getElem_mem hgPos)
    obtain ⟨l1, l2, heq⟩ := List.append_of_mem hmem_p
    rw [heq, List.sum_append, List.sum_cons]
    unfold GroupDesc.physBytes
    omega
  have hmem_mremap : ∀ gx ∈ st'.groups, gx ∈ st.groups ∨ gx = g' := by
    intro gx hgx; rw [hst'] at hgx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hgx
    have hk_st : k < st.groups.length := by simpa using hk
    by_cases hk_eq : k = gPos
    · subst hk_eq; simp
    · simp only [List.getElem_set_ne (Ne.symm hk_eq)]
      exact Or.inl (List.getElem_mem hk_st)
  have hinv' : MallocngStateInv st' := by
    unfold MallocngStateInv
    refine ⟨by simpa [hst'] using h1, by simpa [hst'] using h2, by simpa [hst'] using h3,
      by simpa [hst'] using h4, by simpa [hst'] using h5, by simpa [hst'] using h6,
      by simpa [hst'] using h7, by simpa [hst'] using h8,
      (fun h0 => by
        have h0_old : st.initDone = 0 := by simpa [hst'] using h0
        have hemp := (h9 h0_old).2.2.2.2.2.1
        have hpos' : gPos < [].length := hemp ▸ hgPos
        nomatch hpos'),
      by simpa [hst'] using h10, by simpa [hst'] using h11, by simpa [hst'] using h12,
      by simpa [hst'] using h13, by simpa [hst'] using h14, by simpa [hst'] using h15,
      by simpa [hst'] using h16, by simpa [hst'] using h17, by simpa [hst'] using h18,
      by simpa [hst'] using h19, by simpa [hst'] using h20, by simpa [hst'] using h21,
      by simpa [hst'] using h22, by simpa [hst'] using h23,
      hgid_map ▸ h24, hmeta_map ▸ h25,
      by rw [hmeta_map]; simpa [hst'] using h26,
      hgw_all, hparent_all, hrings_all, ⟨hflat_eq ▸ h30a, hunlinked⟩,
      by have hma_len : st'.metaAreas.length = st.metaAreas.length := by simp [hst']
         change 4096 * st.metaAreas.length +
           ((st.groups.map GroupDesc.physBytes).sum + newPages * 4096 - g.mapPages * 4096) ≤
           MAX_HEAP_PHYS_INIT at hcap_new
         omega,
      ⟨by simpa [hst'] using h32.1,
        (fun gx hgx hsc0 => by
          rcases hmem_mremap gx hgx with h_old | rfl
          · exact h32.2.1 gx h_old hsc0
          · dsimp only [g', mremapResizeGroup, g] at hsc0
            rw [hsc63] at hsc0; unfold MMAP_SC at hsc0; omega),
        (fun gx hgx h48 hl0 hmp0 => by
          rcases hmem_mremap gx hgx with h_old | rfl
          · exact h32.2.2.1 gx h_old h48 hl0 hmp0
          · dsimp only [g', mremapResizeGroup, g] at h48
            rw [hsc63] at h48; unfold MMAP_SC at h48; omega),
        (fun gx hgx h48 => by
          rcases hmem_mremap gx hgx with h_old | rfl
          · exact h32.2.2.2 gx h_old h48
          · dsimp only [g', mremapResizeGroup, g] at h48
            rw [hsc63] at h48; unfold MMAP_SC at h48; omega)⟩⟩
  refine ⟨hinv', ?_, by simp [hst'], hphys_sum⟩
  funext qid
  by_cases hq : qid = allocId
  · subst qid
    simp only [↓reduceIte, MallocngState.allocTable, hst']
    have hin_g : allocId ∈ userAllocIds g := by rw [hua_g]; simp
    have hnone_grp : ∀ k (hk : k < gPos), groupAllocHit (st.groups[k]'(by omega)) allocId = none := by
      intro k hk
      cases hgh : groupAllocHit (st.groups[k]'(by omega)) allocId with
      | none => rfl
      | some bs =>
        have hin_k : allocId ∈ userAllocIds (st.groups[k]'(by omega)) :=
          groupAllocHit_mem_userAllocIds hgh
        have heq := nodup_flatMap_unique h30a (by omega) hgPos hin_k hin_g
        omega
    have hzip : ∀ (x : SlotStatus), [x].zipIdx = [(x, 0)] := fun _ => rfl
    have hhit_g' : groupAllocHit g' allocId = some (encodeBlockInfo newInfo) := by
      have hg'_slots : g'.slots = [.userAlloc allocId newReq off] := rfl
      have hg'_fields : g'.groupId = g.groupId ∧ g'.sc = MMAP_SC ∧ g'.mapPages = newPages :=
        ⟨rfl, hsc63, rfl⟩
      unfold groupAllocHit
      rw [hg'_slots, hzip]
      simp only [List.findSome?_cons, beq_self_eq_true, ↓reduceIte, Option.some.injEq]
      dsimp only [newInfo]
      rw [hg'_fields.1, hg'_fields.2.1, hg'_fields.2.2]
    rw [findSome_set_hit (groupAllocHit · allocId) st.groups gPos hgPos g' _ hnone_grp hhit_g']
  · simp only [hq, ↓reduceIte, MallocngState.allocTable, hst']
    have hzip : ∀ (x : SlotStatus), [x].zipIdx = [(x, 0)] := fun _ => rfl
    have hgh_eq : groupAllocHit g' qid = groupAllocHit g qid := by
      have hgh1 : groupAllocHit g' qid = none := by
        have hg'_slots : g'.slots = [.userAlloc allocId newReq off] := rfl
        unfold groupAllocHit
        rw [hg'_slots, hzip]
        simp [List.findSome?_nil, Ne.symm hq]
      have hgh2 : groupAllocHit g qid = none := by
        unfold groupAllocHit
        cases hs : g.slots with
        | nil => rw [hs] at hsl_len1; simp at hsl_len1
        | cons s0 rest =>
          have hr : rest = [] := by rw [hs] at hsl_len1; simpa using hsl_len1
          subst hr
          have hs0 : s0 = .userAlloc allocId oldReq off := by simpa [g, hs] using hsl
          subst hs0
          rw [hzip]
          simp [List.findSome?_nil, Ne.symm hq]
      rw [hgh1, hgh2]
    rw [findSome_set_eq (groupAllocHit · qid) st.groups gPos hgPos g' hgh_eq]

theorem mremapResizeState_sc0_act {st : MallocngState}
    {gPos : Nat} {newGroupAddr : BitVec 64} {newPages allocId newReq off : Nat}
    (hsc63 : ∀ g, st.groups[gPos]? = some g → g.sc = MMAP_SC)
    (hsc0 : ∀ g ∈ st.groups, g.sc = 0 → g.activeIdx = g.lastIdx) :
    ∀ g ∈ (mremapResizeState st gPos newGroupAddr newPages allocId newReq off).groups,
      g.sc = 0 → g.activeIdx = g.lastIdx := by
  unfold mremapResizeState
  cases hget : st.groups[gPos]? with
  | none => exact hsc0
  | some g0 =>
    dsimp only
    intro gx hgx h0
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hgx
    have hi_old : i < st.groups.length := by simpa using hi
    by_cases hij : i = gPos
    · subst hij
      have h63 := hsc63 g0 hget
      simp only [List.getElem_set_self, mremapResizeGroup, h63, MMAP_SC] at h0
      nomatch h0
    · simp only [List.getElem_set_ne (Ne.symm hij)] at h0 ⊢
      exact hsc0 _ (List.getElem_mem hi_old) h0

theorem mremapResizeState_last0_sc {st : MallocngState}
    {gPos : Nat} {newGroupAddr : BitVec 64} {newPages allocId newReq off : Nat}
    (hsc63 : ∀ g, st.groups[gPos]? = some g → g.sc = MMAP_SC)
    (hlast0 : ∀ g ∈ st.groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages →
      (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1))) :
    ∀ g ∈ (mremapResizeState st gPos newGroupAddr newPages allocId newReq off).groups,
      g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages →
        (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1)) := by
  unfold mremapResizeState
  cases hget : st.groups[gPos]? with
  | none => exact hlast0
  | some g0 =>
    dsimp only
    intro gx hgx hsc h0 hmp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hgx
    have hi_old : i < st.groups.length := by simpa using hi
    by_cases hij : i = gPos
    · subst hij
      have h63 := hsc63 g0 hget
      simp only [List.getElem_set_self, mremapResizeGroup, h63, MMAP_SC] at hsc
      omega
    · simp only [List.getElem_set_ne (Ne.symm hij)] at hsc h0 hmp ⊢
      exact hlast0 _ (List.getElem_mem hi_old) hsc h0 hmp

theorem mremapResizeState_sc48_stride {st : MallocngState}
    {gPos : Nat} {newGroupAddr : BitVec 64} {newPages allocId newReq off : Nat}
    (hsc63 : ∀ g, st.groups[gPos]? = some g → g.sc = MMAP_SC)
    (hstr : ∀ g ∈ st.groups, g.sc < 48 → g.stride < 2 ^ 31) :
    ∀ g ∈ (mremapResizeState st gPos newGroupAddr newPages allocId newReq off).groups,
      g.sc < 48 → g.stride < 2 ^ 31 := by
  unfold mremapResizeState
  cases hget : st.groups[gPos]? with
  | none => exact hstr
  | some g0 =>
    dsimp only
    intro gx hgx hsc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hgx
    have hi_old : i < st.groups.length := by simpa using hi
    by_cases hij : i = gPos
    · subst hij
      have h63 := hsc63 g0 hget
      simp only [List.getElem_set_self, mremapResizeGroup, h63, MMAP_SC] at hsc
      omega
    · simp only [List.getElem_set_ne (Ne.symm hij)] at hsc ⊢
      exact hstr _ (List.getElem_mem hi_old) hsc

/-! ## 4. Pure Budget Inequalities Across All 3 `realloc` Paths -/

/-- On zero-cost paths (in-place slack resize and `MMAP_SC` same-page-count resize), the
    postcondition budgets `(physAvail - reallocPhysCost newReq + freePhysRefund oldReq,
    slotsAvail - reallocSlotsCost newReq)` are bounded above by `(physAvail, slotsAvail)`. -/
theorem realloc_inplace_budget_le {oldReq newReq physAvail slotsAvail : Nat}
    (hle : oldReq ≤ newReq)
    (hphys : reallocPhysCost newReq ≤ physAvail) :
    physAvail - reallocPhysCost newReq + freePhysRefund oldReq ≤ physAvail ∧
    slotsAvail - reallocSlotsCost newReq ≤ slotsAvail := by
  have href := freePhysRefund_le_mallocPhysCost hle
  unfold reallocPhysCost at hphys ⊢
  exact ⟨by omega, by omega⟩

/-- On the `MMAP_SC` `mremap` path (`MMAP_THRESHOLD ≤ newReq`, `off ≤ 255`, `oldReq ≤ newReq`),
    `oldLen ≤ newLen`, `newLen ≤ 2 ^ 36`, `newLen - oldLen ≤ reallocPhysCost newReq - freePhysRefund oldReq`,
    and `2 ≤ reallocSlotsCost newReq`. -/
theorem realloc_mremap_budget_bounds {oldReq newReq off mapPages : Nat}
    (hle : oldReq ≤ newReq)
    (hnew_max : newReq ≤ MAX_MALLOC_REQ)
    (hnew_thr : MMAP_THRESHOLD ≤ newReq)
    (hoff : off ≤ 255)
    (hold_fit : 16 * off + oldReq + 20 ≤ mapPages * 4096) :
    let oldLen := mapPages * 4096
    let newLen := mmapAllocPageBytes newReq (16 * off)
    oldLen < 4096 + oldReq + 16 * off + 20 →
      oldLen ≤ newLen ∧
      newLen ≤ 2 ^ 36 ∧
      freePhysRefund oldReq ≤ oldLen ∧
      newLen + 12288 ≤ reallocPhysCost newReq ∧
      newLen - oldLen + freePhysRefund oldReq ≤ reallocPhysCost newReq ∧
      2 ≤ reallocSlotsCost newReq := by
  intro oldLen newLen hold_lt
  have hmax_le : MAX_MALLOC_REQ + 12288 ≤ 2 ^ 36 := by decide
  have hold_eq : oldLen = mmapAllocPageBytes oldReq (16 * off) := by
    clear hnew_max hnew_thr hmax_le
    unfold oldLen mmapAllocPageBytes Arm64.Process.pageAlignUp Arm64.Obj.pageSize
    omega
  have hle_len : oldLen ≤ newLen := by
    rw [hold_eq]
    clear hnew_max hnew_thr hold_fit hold_lt hold_eq hmax_le
    unfold newLen mmapAllocPageBytes Arm64.Process.pageAlignUp Arm64.Obj.pageSize
    omega
  have hnew_lt : newLen < newReq + 16 * off + 4116 := by
    have hge := mmapAllocPageBytes_ge newReq (16 * off)
    have hsl := mmapAllocPageBytes_slack_lt_page newReq (16 * off)
    dsimp only [newLen]
    omega
  have hnew_2p36 : newLen ≤ 2 ^ 36 :=
    Nat.le_trans (by omega : newLen ≤ MAX_MALLOC_REQ + 12288) hmax_le
  have href_le : freePhysRefund oldReq ≤ oldLen := by
    unfold freePhysRefund
    by_cases hold_thr : oldReq < MMAP_THRESHOLD
    · simp [hold_thr]
    · simp only [hold_thr, ↓reduceIte]
      clear hnew_max hnew_thr hold_thr hmax_le hle_len hnew_lt hnew_2p36 hold_eq
      unfold oldLen Arm64.Process.pageAlignUp Arm64.Obj.pageSize at *
      omega
  have hcost_ge : newLen + 12288 ≤ reallocPhysCost newReq := by
    unfold reallocPhysCost mallocPhysCost
    have hnot : ¬ newReq < MMAP_THRESHOLD := by omega
    simp only [hnot, ↓reduceIte]
    clear hnew_max hnew_thr hnot hmax_le hle_len hnew_lt hnew_2p36 hold_eq href_le hold_fit hold_lt
    unfold newLen mmapAllocPageBytes Arm64.Process.pageAlignUp Arm64.Obj.pageSize
    omega
  have hslots_ge : 2 ≤ reallocSlotsCost newReq := by
    unfold reallocSlotsCost mallocSlotsCost
    by_cases hc : newReq < MMAP_THRESHOLD <;> simp [hc]
  exact ⟨hle_len, hnew_2p36, href_le, hcost_ge, by omega, hslots_ge⟩

/-- On the fallback `malloc(newReq) + memcpy + free(ptr)` path, `mallocPhysCost newReq ≤ physAvail`,
    `mallocSlotsCost newReq ≤ slotsAvail`, and after `free(ptr)` credits `freePhysRefund oldReq`,
    the resulting budgets dominate `(physOut, slotsOut)`. -/
theorem realloc_fallback_budget_bounds {oldReq newReq physAvail slotsAvail : Nat}
    (hphys : reallocPhysCost newReq ≤ physAvail)
    (hslots : reallocSlotsCost newReq ≤ slotsAvail) :
    mallocPhysCost newReq ≤ physAvail ∧
    mallocSlotsCost newReq ≤ slotsAvail ∧
    physAvail - reallocPhysCost newReq + freePhysRefund oldReq =
      physAvail - mallocPhysCost newReq + freePhysRefund oldReq ∧
    slotsAvail - reallocSlotsCost newReq ≤ slotsAvail - mallocSlotsCost newReq := by
  unfold reallocPhysCost reallocSlotsCost at *
  exact ⟨hphys, by omega, rfl, by omega⟩

end VerifiedLibraries.Mallocng.Pure

end
