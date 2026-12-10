/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.MallocImplMmap
public import VerifiedLibraries.Mallocng.Proofs.ReallocBase

/-! # Slotted Join, Slow `alloc_slot`, & Fast Pop (`MallocImplSlottedCore`) -/

set_option autoImplicit false
@[expose] public section

namespace VerifiedLibraries.Mallocng
open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. Pure & Spatial Helpers for Slotted Dispatch & Commit -/

private theorem sizeClassStride_mono {a b : Nat} (hab : a ≤ b) (hb : b < 48) :
    Pure.sizeClassStride a ≤ Pure.sizeClassStride b :=
  (by decide : ∀ i j : Fin 48, i.val ≤ j.val →
    Pure.sizeClassStride i.val ≤ Pure.sizeClassStride j.val) ⟨a, by omega⟩ ⟨b, hb⟩ hab

private theorem mapPages_lt_2p52_of_va {mp : Nat} (hle : mp * 4096 ≤ Pure.PURE_USER_VA_LIMIT) :
    mp < 2 ^ 52 :=
  Nat.lt_of_mul_lt_mul_right
    (Nat.lt_of_le_of_lt hle (by unfold Pure.PURE_USER_VA_LIMIT; decide : _ < 2 ^ 52 * 4096))

private theorem mapPages_lt_2p52_of_postOk {sc req gPos : Nat} {st' : Pure.MallocngState}
    (hok : Pure.AllocSlotPostOk sc req st' gPos) (hgPos : gPos < st'.groups.length) :
    (st'.groups[gPos]'hgPos).mapPages < 2 ^ 52 := by
  rcases hok with ⟨hinv, _⟩ | ⟨st₁, metaAddr, groupAddr, mapPages, hdr3, hw, rfl, rfl⟩
  · let g := st'.groups[gPos]'hgPos
    by_cases hpos : 0 < g.mapPages
    · have hva := ((inv_groups_wf hinv g (List.getElem_mem hgPos)).2.2.2.2.2.2.2.2.2.2.2.1 hpos).2.2.2.2
      exact mapPages_lt_2p52_of_va (Nat.le_trans (Nat.le_add_left _ _) hva)
    · have hz : g.mapPages = 0 := by omega
      change g.mapPages < 2 ^ 52; rw [hz]; decide
  · have hget : (Pure.insertRootMmapGroupState st₁ sc
        (Pure.mkRootMmapGroup st₁ metaAddr groupAddr sc 0 0 mapPages hdr3)).groups[st₁.groups.length]'hgPos =
        Pure.mkRootMmapGroup st₁ metaAddr groupAddr sc 0 0 mapPages hdr3 := by
      simp [Pure.insertRootMmapGroupState]
    rw [hget]
    exact mapPages_lt_2p52_of_va (Nat.le_trans (Nat.le_add_left _ _) hw.2.2.2.2.2.2.2.2.2.2.2.2.1)

private theorem activeHeadMetaAddr_of_postOk {sc req gPos : Nat} {rest : List Nat}
    {st' : Pure.MallocngState} (hok : Pure.AllocSlotPostOk sc req st' gPos)
    (hgPos : gPos < st'.groups.length)
    (hring : st'.activeRings[sc]? = some ((st'.groups[gPos]'hgPos).groupId :: rest)) :
    activeHeadMetaAddr st' sc = (st'.groups[gPos]'hgPos).metaAddr := by
  have hnd : (st'.groups.map Pure.GroupDesc.groupId).Nodup := by
    rcases hok with ⟨hinv, _⟩ | ⟨st₁, metaAddr, groupAddr, mapPages, hdr3, hw, rfl, _⟩
    · exact (inv_groups_nodup hinv).1
    · have hinv₁ := hw.2.2.1
      have hnot : st₁.nextGroupId ∉ st₁.groups.map Pure.GroupDesc.groupId := fun hmem => by
        rcases List.mem_map.mp hmem with ⟨grp, hgrp, hid⟩
        have := (inv_groups_wf hinv₁ grp hgrp).1; omega
      dsimp only [Pure.insertRootMmapGroupState, Pure.mkRootMmapGroup]
      rw [List.map_append, List.map_singleton]
      exact List.nodup_append.mpr ⟨(inv_groups_nodup hinv₁).1, by simp,
        fun x hx y hy hxy => hnot (by simp at hy; subst hy hxy; exact hx)⟩
  unfold activeHeadMetaAddr
  have hgetD : st'.activeRings.getD sc [] = (st'.groups[gPos]'hgPos).groupId :: rest := by simp [List.getD, hring]
  rw [hgetD, List.head?_cons]; dsimp only; rw [find_gid_eq_some hnd (List.getElem_mem hgPos)]

private theorem find_gid_set_metaAddr (gs : List Pure.GroupDesc) (i : Nat) (hi : i < gs.length)
    (g' : Pure.GroupDesc) (hid : g'.groupId = (gs[i]'hi).groupId)
    (hm : g'.metaAddr = (gs[i]'hi).metaAddr) (k : Nat) :
    (match (gs.set i g').find? (fun x => x.groupId == k) with | some x => x.metaAddr | none => 0#64) =
    (match gs.find? (fun x => x.groupId == k) with | some x => x.metaAddr | none => 0#64) := by
  induction gs generalizing i with
  | nil => nomatch hi
  | cons a rest ih =>
    cases i with
    | zero =>
      dsimp only [List.set_cons_zero, List.find?]; simp only [List.getElem_cons_zero] at hid hm
      rw [hid]; cases a.groupId == k <;> simp [hm]
    | succ j =>
      dsimp only [List.set_cons_succ, List.find?]
      cases a.groupId == k
      · exact ih j (Nat.lt_of_succ_lt_succ hi) hid hm
      · rfl

private theorem allocMetaStateSepAt_commitUserAlloc {vg : VaGranularity} (pl : LinkPlacement)
    (st' : Pure.MallocngState) (gPos : Nat) (hgPos : gPos < st'.groups.length) (g' : Pure.GroupDesc)
    (hid : g'.groupId = (st'.groups[gPos]'hgPos).groupId)
    (hm : g'.metaAddr = (st'.groups[gPos]'hgPos).metaAddr) (physB slotsB : Nat) :
    allocMetaStateSepAt vg pl (Pure.commitUserAllocState st' gPos g') physB slotsB =
      allocMetaStateSepAt vg pl st' physB slotsB := by
  have hact : ∀ k, activeHeadMetaAddr (Pure.commitUserAllocState st' gPos g') k =
      activeHeadMetaAddr st' k := fun k => by
    unfold activeHeadMetaAddr Pure.commitUserAllocState; dsimp only
    cases (st'.activeRings.getD k []).head? with
    | none => rfl
    | some gid => exact find_gid_set_metaAddr st'.groups gPos hgPos g' hid hm gid
  unfold allocMetaStateSepAt mallocCtxSep Pure.commitUserAllocState; dsimp only
  rw [show (fun k => ptsToU64 (pl.atomAddr malloc_contextAtom.id + BitVec.ofNat 64 (0x50 + 8 * k)) .full
      (activeHeadMetaAddr { st' with groups := st'.groups.set gPos g', nextAllocId := st'.nextAllocId + 1 } k)) =
      (fun k => ptsToU64 (pl.atomAddr malloc_contextAtom.id + BitVec.ofNat 64 (0x50 + 8 * k)) .full
        (activeHeadMetaAddr st' k)) from funext fun k => congrArg _ (hact k)]

private theorem sum_physBytes_set {gs : List Pure.GroupDesc} {i : Nat} (hi : i < gs.length)
    {g' : Pure.GroupDesc} (hmp : g'.mapPages = (gs[i]'hi).mapPages) :
    ((gs.set i g').map Pure.GroupDesc.physBytes).sum = (gs.map Pure.GroupDesc.physBytes).sum := by
  induction gs generalizing i with
  | nil => nomatch hi
  | cons a rest ih =>
    cases i with
    | zero => simp only [List.getElem_cons_zero] at hmp; simp [Pure.GroupDesc.physBytes, hmp]
    | succ j =>
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
      exact congrArg (a.physBytes + ·) (ih (Nat.lt_of_succ_lt_succ hi) hmp)

private theorem groupSepPoppedForSlotAt_trimmed_eq_enframe {vg : VaGranularity}
    (g : Pure.GroupDesc) (htr : isTrimmedSingleMmapGroup g = true) (hlen1 : g.slots.length = 1) :
    let g_pop : Pure.GroupDesc := { g with availMask := Pure.popLowestBit32 g.availMask }
    groupSepPoppedForSlotAt vg g =
      (ptsToU64 (g_pop.metaAddr + 16#64) .full g_pop.groupAddr ∗
        ptsToU64 (g_pop.metaAddr + 32#64) .full
          (Pure.packMetaFlags g_pop.lastIdx g_pop.freeable g_pop.sc g_pop.mapPages) ∗
        ptsTo (g_pop.groupAddr + 12#64) .full ([0#8, 0#8] ++ leBytes16 0#16) ∗
        ptsTo (g_pop.groupAddr + 16#64) .full (List.replicate (g_pop.mapPages * 4096 - 20) 0#8) ∗
        groupSepEnframeRestAt vg g_pop 0) := by
  intro g_pop
  have hmp : 0 < g.mapPages := (by simpa [isTrimmedSingleMmapGroup] using htr :
    g.sc < 48 ∧ g.lastIdx = 0 ∧ 0 < g.mapPages ∧ _).2.2.1
  have hzip_empty : g_pop.slots.zipIdx.take 0 ++ g_pop.slots.zipIdx.drop 1 = [] := by
    cases h : g.slots with
    | nil => simp [h] at hlen1
    | cons a rest =>
      cases rest with
      | nil => rfl
      | cons _ _ => simp [h] at hlen1
  unfold groupSepPoppedForSlotAt groupSepEnframeRestAt
  simp only [htr, ↓reduceIte, hzip_empty, sepList_nil]
  have hmp' : 0 < g_pop.mapPages := hmp
  simp only [hmp', ↓reduceIte]
  dsimp only [g_pop]
  sep_perm

private theorem no_userAlloc_ge_nextAllocId_core {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) {g : Pure.GroupDesc} (hg : g ∈ st.groups)
    {idx aid req off : Nat} (hidx : idx < g.slots.length)
    (hsl : g.slots[idx]'hidx = .userAlloc aid req off) :
    aid < st.nextAllocId := by
  have hgw := inv_groups_wf hinv g hg
  have hslot := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
  rw [hsl] at hslot
  exact hslot.2.1

private theorem commitUserAlloc_slot_isTrimmed {sc req gPos idx off : Nat}
    {stMid : Pure.MallocngState} (hsc48 : sc < 48)
    (hgPos : gPos < stMid.groups.length) (hok : Pure.AllocSlotPostOk sc req stMid gPos) :
    let g := stMid.groups[gPos]'hgPos
    let g' : Pure.GroupDesc :=
      { g with availMask := Pure.popLowestBit32 g.availMask
               slots := g.slots.set idx (.userAlloc stMid.nextAllocId req off) }
    let st'' := Pure.commitUserAllocState stMid gPos g'
    ∀ {gPos0 idx0 off0 : Nat} (hgPos0 : gPos0 < st''.groups.length)
      (hidx0 : idx0 < (st''.groups[gPos0]'hgPos0).slots.length),
      (st''.groups[gPos0]'hgPos0).slots[idx0]'hidx0 = .userAlloc stMid.nextAllocId req off0 →
      (st''.groups[gPos0]'hgPos0).sc < 48 ∧
      isTrimmedSingleMmapGroup (st''.groups[gPos0]'hgPos0) = isTrimmedSingleMmapGroup g := by
  intro g g' st'' gPos0 idx0 off0 hgPos0 hidx0 hsl
  have hgPos0' : gPos0 < stMid.groups.length := by
    simpa [st'', Pure.commitUserAllocState] using hgPos0
  have hg_eq : gPos0 = gPos := Classical.byContradiction fun hne => by
    have hg_unch : st''.groups[gPos0]'hgPos0 = stMid.groups[gPos0]'hgPos0' := by
      dsimp only [st'', Pure.commitUserAllocState]
      exact List.getElem_set_ne (Ne.symm hne) hgPos0
    have hsl' : (stMid.groups[gPos0]'hgPos0').slots[idx0]'(hg_unch ▸ hidx0) =
        .userAlloc stMid.nextAllocId req off0 := by
      simpa [hg_unch] using hsl
    rcases hok with ⟨hinv', _⟩ | ⟨st₁, metaAddr, groupAddr, mapPages, hdr3, hw, hstMid, hgPos_eq⟩
    · have hlt := no_userAlloc_ge_nextAllocId_core hinv' (List.getElem_mem hgPos0') _ hsl'
      omega
    · have hlt1 : gPos0 < st₁.groups.length := by
        have hlen' : stMid.groups.length = st₁.groups.length + 1 := by
          rw [hstMid]; simp [Pure.insertRootMmapGroupState]
        omega
      have hg1 : stMid.groups[gPos0]'hgPos0' = st₁.groups[gPos0]'hlt1 := by
        simp [hstMid, Pure.insertRootMmapGroupState, List.getElem_append_left hlt1]
      have hsl1 : (st₁.groups[gPos0]'hlt1).slots[idx0]'(by rwa [← hg1, ← hg_unch]) =
          .userAlloc stMid.nextAllocId req off0 := by
        simpa [hg1] using hsl'
      have haid1 : stMid.nextAllocId = st₁.nextAllocId := by rw [hstMid]; rfl
      have hlt := no_userAlloc_ge_nextAllocId_core hw.2.2.1 (List.getElem_mem hlt1) _ hsl1
      omega
  subst hg_eq
  have hg''_eq : st''.groups[gPos0]'hgPos0 = g' := by
    simp [st'', Pure.commitUserAllocState]
  rw [hg''_eq]
  have hsc_g : g.sc = sc := by
    rcases hok with ⟨_, hgPos', hsc_eq, _, _⟩ | ⟨st₁, metaAddr, groupAddr, mapPages, hdr3, _, hstMid, hgPos_eq⟩
    · cases Subsingleton.elim hgPos' hgPos; exact hsc_eq
    · subst hstMid hgPos_eq; simp [g, Pure.insertRootMmapGroupState, Pure.mkRootMmapGroup]
  exact ⟨by change g.sc < 48; omega, rfl⟩

private theorem slotted_phys_cap_split {needP costP physAvail physExtra pb' a b cap : Nat}
    (hneed : needP ≤ costP) (hcost : costP ≤ physAvail)
    (hlo : (physAvail + physExtra) - needP ≤ pb') (hcap : a + b + pb' ≤ cap) :
    physAvail - costP ≤ pb' ∧ a + b + (physAvail - costP) + (pb' - (physAvail - costP)) ≤ cap :=
  have hrem : physAvail - costP ≤ pb' := by omega
  ⟨hrem, by rw [Nat.add_assoc (a + b), Nat.add_sub_of_le hrem]; exact hcap⟩

private theorem slot_ptr_props {g : Pure.GroupDesc} {idx off req : Nat}
    (hga_nz : g.groupAddr ≠ 0#64) (hga_16 : g.groupAddr.toNat % 16 = 0) (hstr_16 : g.stride % 16 = 0)
    (hidx_le : idx ≤ g.lastIdx) (hfit : 16 * off + req + 4 ≤ g.stride)
    (hva : g.groupAddr.toNat + 12 + (g.lastIdx + 1) * g.stride ≤ USER_VA_LIMIT) :
    let p := g.slotAddr idx + BitVec.ofNat 64 (16 * off)
    p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + req ≤ USER_VA_LIMIT ∧ p.toNat + req ≤ 2 ^ 64 := by
  intro p; have hpow : USER_VA_LIMIT < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by decide : 48 < 64)
  have hmul : (idx + 1) * g.stride ≤ (g.lastIdx + 1) * g.stride := Nat.mul_le_mul_right g.stride (by omega)
  have hstep : idx * g.stride + g.stride = (idx + 1) * g.stride := by rw [Nat.succ_mul]
  have htot_va : g.groupAddr.toNat + (16 + idx * g.stride) + 16 * off + req ≤ USER_VA_LIMIT := by omega
  have hp_tn : p.toNat = g.groupAddr.toNat + (16 + idx * g.stride) + 16 * off := by
    dsimp only [p, Pure.GroupDesc.slotAddr]; rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 + idx * g.stride < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + (16 + idx * g.stride) < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 * off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + (16 + idx * g.stride) + 16 * off < 2 ^ 64)]
  have hga_pos : 0 < g.groupAddr.toNat := Nat.pos_of_ne_zero fun h => hga_nz (BitVec.eq_of_toNat_eq (by simpa using h))
  have hm16 : (idx * g.stride) % 16 = 0 := by rw [Nat.mul_mod, hstr_16, Nat.mul_zero, Nat.zero_mod]
  exact ⟨fun hz => by have h0 : p.toNat = 0 := by rw [hz]; rfl
                      omega,
    by rw [hp_tn]; omega, by rw [hp_tn]; exact htot_va, by rw [hp_tn]; omega⟩

theorem sxtw_lsl3_ofNat_lt48 {sc : Nat} (hsc : sc < 48) :
    BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 sc)) <<< 3 = BitVec.ofNat 64 (8 * sc) :=
  (by decide : ∀ j : Fin 48,
    BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 j.val)) <<< 3 =
    BitVec.ofNat 64 (8 * j.val)) ⟨sc, hsc⟩

@[irreducible] def mallocImplSavedRegsSep (rb0 : MachineRegs) (sp' : BitVec 64) : SepProp :=
  ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
  ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
  ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
  ptsToU64 (sp' + 0x40#64) .full rb0.x25 ∗ ptsToUninit (sp' + 0x48#64) 8

theorem mallocImplStackSep_eq_saved (rb0 : MachineRegs) (sp' : BitVec 64) (stackNeed : Nat) :
    mallocImplStackSep rb0 sp' stackNeed = (mallocImplSavedRegsSep rb0 sp' ∗ StackBelow sp' (stackNeed - 80)) := by
  unfold mallocImplStackSep mallocImplSavedRegsSep; simp only [sepConj_assoc]

@[irreducible] def slottedGhostGlobalsSep (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat) : SepProp :=
  ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗ ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
  ghostNatMapAuth γ st.allocTable ∗ sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds

theorem slottedGhostGlobalsSep_eq (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat) :
    slottedGhostGlobalsSep γ pl st retiredIds =
      (ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗ ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        ghostNatMapAuth γ st.allocTable ∗ sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds) := by
  unfold slottedGhostGlobalsSep; rfl

def mallocImplRetPostAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement) (rb0 : MachineRegs)
    (physAvail slotsAvail stackNeed : Nat) (retPc : BitVec 64) : SepProp :=
  ⌜retPc = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs, ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
    regsOwn rb' ∗ StackBelow rb0.sp stackNeed ∗
    (mallocNonOomSpecAt vg (MallocngHeapAt vg γ pl) (MallocngBlock γ) physAvail slotsAvail stackNeed).post rb0 rb'

def mallocImplRetPost (γ : GName) (pl : LinkPlacement) (rb0 : MachineRegs)
    (physAvail slotsAvail stackNeed : Nat) (retPc : BitVec 64) : SepProp :=
  mallocImplRetPostAt .gib64 γ pl rb0 physAvail slotsAvail stackNeed retPc

@[simp] theorem mallocImplRetPostAt_gib64 (γ : GName) (pl : LinkPlacement) (rb0 : MachineRegs)
    (physAvail slotsAvail stackNeed : Nat) :
    mallocImplRetPostAt .gib64 γ pl rb0 physAvail slotsAvail stackNeed =
      mallocImplRetPost γ pl rb0 physAvail slotsAvail stackNeed := rfl

theorem activeHead_of_inv {st : Pure.MallocngState} {sc : Nat}
    (hinv : Pure.MallocngStateInv st) (hsc48 : sc < 48) :
    activeHeadMetaAddr st sc = 0#64 ∨
    ∃ (gPos : Nat) (hgPos : gPos < st.groups.length),
      let g := st.groups[gPos]'hgPos
      activeHeadMetaAddr st sc = g.metaAddr ∧ g.sc = sc ∧ g.metaAddr ≠ 0#64 ∧
      g.metaAddr.toNat % 8 = 0 ∧ g.metaAddr.toNat + 40 ≤ USER_VA_LIMIT := by
  obtain ⟨hlen48, hrings⟩ := inv_activeRings_wf hinv
  have hsc_len : sc < st.activeRings.length := by omega
  cases hr : st.activeRings[sc]'hsc_len with
  | nil => exact Or.inl (activeHeadMetaAddr_of_nil (by rw [List.getElem?_eq_getElem hsc_len, hr]))
  | cons gid rest =>
    have hropt : st.activeRings[sc]? = some (gid :: rest) := by rw [List.getElem?_eq_getElem hsc_len, hr]
    obtain ⟨g0, hg0_mem, hg0_id, hg0_sc⟩ := (hrings sc hsc_len).2.1 gid (by rw [hr]; simp)
    obtain ⟨gPos, hgPos, rfl⟩ := List.mem_iff_getElem.mp hg0_mem
    have hwf := inv_groups_wf hinv (st.groups[gPos]'hgPos) hg0_mem
    obtain ⟨hm_al, hm_bnd⟩ := metaAddr_align_bound (inv_metaAreas_wf hinv) hwf.2.2.1
    exact Or.inr ⟨gPos, hgPos, activeHeadMetaAddr_of_head hinv hropt hg0_mem hg0_id,
      hg0_sc, hwf.2.1, hm_al, hm_bnd⟩

private theorem debruijn_const32_slotted :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 58921#64) &&&
      0xffffffff0000ffff#64 ||| 124452864#64) = 0x076be629#32 := by
  have hor : ∀ a b : BitVec 64, BitVec.setWidth 32 (a ||| b) = BitVec.setWidth 32 a ||| BitVec.setWidth 32 b :=
    fun a b => by ext i hi; simp
  have hand : ∀ a b : BitVec 64, BitVec.setWidth 32 (a &&& b) = BitVec.setWidth 32 a &&& BitVec.setWidth 32 b :=
    fun a b => by ext i hi; simp
  have ha : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 58921#64)) = 58921#32 := by
    apply BitVec.eq_of_toNat_eq; simp
  have hm : BitVec.setWidth 32 0xffffffff0000ffff#64 = 65535#32 := by apply BitVec.eq_of_toNat_eq; simp
  have hb : BitVec.setWidth 32 124452864#64 = 124452864#32 := by apply BitVec.eq_of_toNat_eq; simp
  rw [hor, hand, ha, hm, hb]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true,
    Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
  exact (by decide : ∀ j : Fin 32,
    ((decide (58921 / 2 ^ j.val % 2 = 1) && decide (65535 / 2 ^ j.val % 2 = 1)) ||
      decide (124452864 / 2 ^ j.val % 2 = 1)) = decide (0x076be629 / 2 ^ j.val % 2 = 1)) ⟨i, hi⟩

/-! ## 2. Open-State Slotted Step, Join (`0x19c`), Slow `alloc_slot` (`0x2f4`), & Fast Pop (`0x150`) -/

/-- Exact size-class choice (`sc0` or `+1` neighbor bump on even `sc0 < 32`, `sc0 ≠ 6`) made by
    `__libc_malloc_impl` at `0xc4 .. 0x150` for `req < MMAP_THRESHOLD`. -/
def SlottedSizeClassChoice (req sc : Nat) : Prop :=
  sc = Pure.sizeToClass req ∨
  (Pure.sizeToClass req < 32 ∧ Pure.sizeToClass req % 2 = 0 ∧
    Pure.sizeToClass req ≠ 6 ∧ sc = Pure.sizeToClass req + 1)

theorem SlottedSizeClassChoice.to_or {req sc : Nat} (h : SlottedSizeClassChoice req sc) :
    sc = Pure.sizeToClass req ∨ sc = Pure.sizeToClass req + 1 :=
  h.imp id fun h2 => h2.2.2.2

/-- Musl's size-class bump usage guard (`__libc_malloc_impl` at `0x108 .. 0x148`):
    bumping an even size class `sc0 = sizeToClass req` (`sc0 < 32, sc0 ≠ 6`) to `sc0 + 1`
    requires `usage_by_class[sc0] = 0` and either `usage_by_class[sc0 + 1] ≤ 12` (when
    `active[sc0 + 1]` has non-zero `avail_mask` or `freed_mask`) or
    `(usage_by_class[sc0 + 1] + 3#64) ≤ 12` (otherwise). Under `Pure.PoolStructInv st`
    (or any non-wrapping bound `usage_by_class[sc0 + 1] + 3 < 2 ^ 64`), the second
    disjunct strengthens to `(st.usageByClass.getD (sc0 + 1) 0#64).toNat ≤ 12`. -/
def SlottedBumpUsageGuard (st : Pure.MallocngState) (req sc : Nat) : Prop :=
  let sc0 := Pure.sizeToClass req
  sc = sc0 + 1 →
    (st.usageByClass.getD sc0 0#64).toNat = 0 ∧
    ((st.usageByClass.getD (sc0 + 1) 0#64).toNat ≤ 12 ∨
      (st.usageByClass.getD (sc0 + 1) 0#64 + 3#64).toNat ≤ 12) ∧
    (Pure.PoolStructInv st → (st.usageByClass.getD (sc0 + 1) 0#64).toNat ≤ 12)

theorem SlottedBumpUsageGuard.of_eq {st : Pure.MallocngState} {req sc : Nat}
    (heq : sc = Pure.sizeToClass req) : SlottedBumpUsageGuard st req sc :=
  fun h => absurd (heq.symm.trans h) (by omega)

theorem SlottedBumpUsageGuard.of_bump {st : Pure.MallocngState} {req : Nat}
    (hinv : Pure.MallocngStateInv st) (hsc1 : Pure.sizeToClass req + 1 < 48)
    (hu0 : st.usageByClass.getD (Pure.sizeToClass req) 0#64 = 0#64)
    (hu1 : (st.usageByClass.getD (Pure.sizeToClass req + 1) 0#64).toNat ≤ 12 ∨
      (st.usageByClass.getD (Pure.sizeToClass req + 1) 0#64 + 3#64).toNat ≤ 12) :
    SlottedBumpUsageGuard st req (Pure.sizeToClass req + 1) := by
  intro _
  refine ⟨by rw [hu0]; rfl, hu1, fun hp => ?_⟩
  rcases hu1 with hle | hadd
  · exact hle
  · have hsum := hp.usage_sum _ hsc1
    have hlt := Pure.usage_sum_add32_lt_pow64 hinv (Pure.sizeToClass req + 1)
    rw [BitVec.toNat_add, show (3#64 : BitVec 64).toNat = 3 from rfl,
      Nat.mod_eq_of_lt (by omega)] at hadd
    omega

theorem SlottedBumpUsageGuard.usage_of_poolStructInv {st : Pure.MallocngState} {req sc : Nat}
    (hp : Pure.PoolStructInv st) (hb : SlottedBumpUsageGuard st req sc)
    (h : sc = Pure.sizeToClass req + 1) :
    (st.usageByClass.getD (Pure.sizeToClass req) 0#64).toNat = 0 ∧
    (st.usageByClass.getD (Pure.sizeToClass req + 1) 0#64).toNat ≤ 12 :=
  ⟨(hb h).1, (hb h).2.2 hp⟩

theorem SlottedBumpUsageGuard.usage_of_no_wrap {st : Pure.MallocngState} {req sc : Nat}
    (hb : SlottedBumpUsageGuard st req sc)
    (hnowrap : (st.usageByClass.getD (Pure.sizeToClass req + 1) 0#64).toNat + 3 < 2 ^ 64)
    (h : sc = Pure.sizeToClass req + 1) :
    (st.usageByClass.getD (Pure.sizeToClass req) 0#64).toNat = 0 ∧
    (st.usageByClass.getD (Pure.sizeToClass req + 1) 0#64).toNat ≤ 12 := by
  obtain ⟨hu0, hu1, _⟩ := hb h
  refine ⟨hu0, ?_⟩
  rcases hu1 with hle | hadd
  · exact hle
  · rw [BitVec.toNat_add, show (3#64 : BitVec 64).toNat = 3 from rfl,
      Nat.mod_eq_of_lt hnowrap] at hadd
    omega

/-- Granularity-parameterized pure state-transition relation for slotted (`req < MMAP_THRESHOLD`) `malloc`. -/
def SlottedOpenStepAt (vg : VaGranularity) (fastSmall : Bool) (req physBudget slotsBudget : Nat)
    (st st'' : Pure.MallocngState) (physRem slotsRem : Nat) : Prop :=
  Pure.MallocngStateInv st'' ∧
  4096 * st''.metaAreas.length + (st''.groups.map Pure.GroupDesc.physBytes).sum + physRem ≤ maxHeapPhysInit vg ∧
  physRem ≤ physBudget ∧ slotsRem ≤ slotsBudget ∧
  ∃ (sc gPos : Nat) (st' : Pure.MallocngState) (hgPos : gPos < st'.groups.length) (off : Nat),
    sc < 48 ∧ SlottedSizeClassChoice req sc ∧ Pure.AllocSlotPostOk sc req st' gPos ∧
    AllocSlotExtraPost fastSmall sc req st st' gPos physBudget slotsBudget physRem slotsRem ∧
    (off < 256 ∧ SlottedBumpUsageGuard st req sc) ∧ 16 * off + req + 4 ≤ (st'.groups[gPos]'hgPos).stride ∧
    let g := st'.groups[gPos]'hgPos
    let g' : Pure.GroupDesc := { g with availMask := Pure.popLowestBit32 g.availMask
                                        slots := g.slots.set (Pure.ctz32Pure g.availMask) (.userAlloc st'.nextAllocId req off) }
    st'' = Pure.commitUserAllocState st' gPos g'

def SlottedOpenStep := SlottedOpenStepAt .gib64
@[simp] theorem SlottedOpenStepAt_gib64 : SlottedOpenStepAt .gib64 = SlottedOpenStep := rfl

/-- ID-exposing open-state slotted transition (`allocId = st'.nextAllocId`, `st''.nextAllocId = allocId + 1`). -/
def SlottedOpenIdStepAt (vg : VaGranularity) (fastSmall : Bool) (req physBudget slotsBudget : Nat)
    (st st'' : Pure.MallocngState) (allocId physRem slotsRem : Nat) : Prop :=
  Pure.MallocngStateInv st'' ∧
  4096 * st''.metaAreas.length + (st''.groups.map Pure.GroupDesc.physBytes).sum + physRem ≤ maxHeapPhysInit vg ∧
  physRem ≤ physBudget ∧ slotsRem ≤ slotsBudget ∧ st.nextAllocId ≤ allocId ∧ st''.nextAllocId = allocId + 1 ∧
  ∃ (sc gPos : Nat) (st' : Pure.MallocngState) (hgPos : gPos < st'.groups.length) (off : Nat),
    allocId = st'.nextAllocId ∧ sc < 48 ∧ SlottedSizeClassChoice req sc ∧
    Pure.AllocSlotPostOk sc req st' gPos ∧
    AllocSlotExtraPost fastSmall sc req st st' gPos physBudget slotsBudget physRem slotsRem ∧
    (off < 256 ∧ SlottedBumpUsageGuard st req sc) ∧ 16 * off + req + 4 ≤ (st'.groups[gPos]'hgPos).stride ∧
    let g := st'.groups[gPos]'hgPos
    let g' : Pure.GroupDesc := { g with availMask := Pure.popLowestBit32 g.availMask
                                        slots := g.slots.set (Pure.ctz32Pure g.availMask) (.userAlloc st'.nextAllocId req off) }
    st'' = Pure.commitUserAllocState st' gPos g'

def SlottedOpenIdStep := SlottedOpenIdStepAt .gib64
@[simp] theorem SlottedOpenIdStepAt_gib64 : SlottedOpenIdStepAt .gib64 = SlottedOpenIdStep := rfl

theorem SlottedOpenIdStepAt.to_step {vg : VaGranularity} {fastSmall : Bool}
    {req physBudget slotsBudget allocId physRem slotsRem : Nat} {st st'' : Pure.MallocngState}
    (h : SlottedOpenIdStepAt vg fastSmall req physBudget slotsBudget st st'' allocId physRem slotsRem) :
    SlottedOpenStepAt vg fastSmall req physBudget slotsBudget st st'' physRem slotsRem := by
  obtain ⟨h1, h2, h3, h4, _, _, sc, gPos, st', hgPos, off, _, hsc, hch, hok, hex, hoff, hfit, hst⟩ := h
  exact ⟨h1, h2, h3, h4, sc, gPos, st', hgPos, off, hsc, hch, hok, hex, hoff, hfit, hst⟩

/-- `SlottedOpenStepAt` preserves `Pure.PoolStructInv`, threads `AllocSlotExtraPost`, and exposes
    musl's size-class bump usage guard (`usage_by_class[sc0] = 0 ∧ usage_by_class[sc0 + 1] ≤ 12`). -/
theorem SlottedOpenStepAt.poolStructInvBump {vg : VaGranularity} {fastSmall : Bool}
    {req physBudget slotsBudget physRem slotsRem : Nat} {st st'' : Pure.MallocngState}
    (hp : Pure.PoolStructInv st)
    (hstep : SlottedOpenStepAt vg fastSmall req physBudget slotsBudget st st'' physRem slotsRem) :
    Pure.PoolStructInv st'' ∧
    Pure.slottedUserAllocCount st'' = Pure.slottedUserAllocCount st + 1 ∧
    Pure.mmap63UserAllocCount st'' = Pure.mmap63UserAllocCount st ∧
    ∃ (sc gPos : Nat) (st' : Pure.MallocngState) (hgPos : gPos < st'.groups.length),
      sc < 48 ∧ SlottedSizeClassChoice req sc ∧
      (sc = Pure.sizeToClass req + 1 →
        (st.usageByClass.getD (Pure.sizeToClass req) 0#64).toNat = 0 ∧
        (st.usageByClass.getD (Pure.sizeToClass req + 1) 0#64).toNat ≤ 12) ∧
      AllocSlotExtraPost fastSmall sc req st st' gPos physBudget slotsBudget physRem slotsRem ∧
      (∀ gidLo, Pure.slottedUserAllocCountAfter st'' gidLo =
        Pure.slottedUserAllocCountAfter st gidLo + (if gidLo ≤ (st'.groups[gPos]'hgPos).groupId then 1 else 0)) ∧
      st''.groups.map Pure.GroupDesc.physBytes = st'.groups.map Pure.GroupDesc.physBytes ∧
      st''.metaAreas = st'.metaAreas ∧ st''.freeMetaRing = st'.freeMetaRing ∧
      st''.availMetaCount = st'.availMetaCount ∧ st''.groups.length = st'.groups.length := by
  obtain ⟨_, _, _, _, sc, gPos, st', hgPos, off, hsc48, hchoice, hok, hextra, ⟨_, hbump⟩, _, hst''⟩ := hstep
  obtain ⟨hgPos_ok, _, hp'', hsl'', hmm'', hsla'', hpb''⟩ :=
    Pure.PoolStructInv_commitUserAlloc_of_postOk (off := off) hsc48 hok (hextra.1 0 (hp.toInFlight 0))
  cases Subsingleton.elim hgPos_ok hgPos
  rw [← hst''] at hp'' hsl'' hmm'' hsla'' hpb''
  refine ⟨hp'', hsl''.trans (congrArg (· + 1) hextra.2.1), hmm''.trans hextra.2.2.1,
    sc, gPos, st', hgPos, hsc48, hchoice, hbump.usage_of_poolStructInv hp, hextra,
    fun gidLo => (hsla'' gidLo).trans (congrArg (· + _) (hextra.2.2.2.1 gidLo)),
    hpb'', ?_, ?_, ?_, ?_⟩
  all_goals rw [hst'']; simp [Pure.commitUserAllocState]

theorem SlottedOpenStep.poolStructInvBump {fastSmall : Bool} {req physBudget slotsBudget physRem slotsRem : Nat}
    {st st'' : Pure.MallocngState} (hp : Pure.PoolStructInv st)
    (hstep : SlottedOpenStep fastSmall req physBudget slotsBudget st st'' physRem slotsRem) :
    Pure.PoolStructInv st'' ∧ Pure.slottedUserAllocCount st'' = Pure.slottedUserAllocCount st + 1 ∧
    Pure.mmap63UserAllocCount st'' = Pure.mmap63UserAllocCount st ∧
    ∃ (sc gPos : Nat) (st' : Pure.MallocngState) (hgPos : gPos < st'.groups.length),
      sc < 48 ∧ SlottedSizeClassChoice req sc ∧
      (sc = Pure.sizeToClass req + 1 →
        (st.usageByClass.getD (Pure.sizeToClass req) 0#64).toNat = 0 ∧
        (st.usageByClass.getD (Pure.sizeToClass req + 1) 0#64).toNat ≤ 12) ∧
      AllocSlotExtraPost fastSmall sc req st st' gPos physBudget slotsBudget physRem slotsRem ∧
      (∀ gidLo, Pure.slottedUserAllocCountAfter st'' gidLo =
        Pure.slottedUserAllocCountAfter st gidLo + (if gidLo ≤ (st'.groups[gPos]'hgPos).groupId then 1 else 0)) ∧
      st''.groups.map Pure.GroupDesc.physBytes = st'.groups.map Pure.GroupDesc.physBytes ∧
      st''.metaAreas = st'.metaAreas ∧ st''.freeMetaRing = st'.freeMetaRing ∧
      st''.availMetaCount = st'.availMetaCount ∧ st''.groups.length = st'.groups.length :=
  SlottedOpenStepAt.poolStructInvBump hp hstep

/-- `SlottedOpenStepAt` preserves `Pure.PoolStructInv` and threads `AllocSlotExtraPost`. -/
theorem SlottedOpenStepAt.poolStructInv {vg : VaGranularity} {fastSmall : Bool}
    {req physBudget slotsBudget physRem slotsRem : Nat} {st st'' : Pure.MallocngState}
    (hp : Pure.PoolStructInv st)
    (hstep : SlottedOpenStepAt vg fastSmall req physBudget slotsBudget st st'' physRem slotsRem) :
    Pure.PoolStructInv st'' ∧
    Pure.slottedUserAllocCount st'' = Pure.slottedUserAllocCount st + 1 ∧
    Pure.mmap63UserAllocCount st'' = Pure.mmap63UserAllocCount st ∧
    ∃ (sc gPos : Nat) (st' : Pure.MallocngState) (hgPos : gPos < st'.groups.length),
      sc < 48 ∧ SlottedSizeClassChoice req sc ∧
      AllocSlotExtraPost fastSmall sc req st st' gPos physBudget slotsBudget physRem slotsRem ∧
      (∀ gidLo, Pure.slottedUserAllocCountAfter st'' gidLo =
        Pure.slottedUserAllocCountAfter st gidLo + (if gidLo ≤ (st'.groups[gPos]'hgPos).groupId then 1 else 0)) ∧
      st''.groups.map Pure.GroupDesc.physBytes = st'.groups.map Pure.GroupDesc.physBytes ∧
      st''.metaAreas = st'.metaAreas ∧ st''.freeMetaRing = st'.freeMetaRing ∧
      st''.availMetaCount = st'.availMetaCount ∧ st''.groups.length = st'.groups.length := by
  obtain ⟨h1, h2, h3, sc, gPos, st', hgPos, hsc48, hch, _, hex, rest⟩ :=
    SlottedOpenStepAt.poolStructInvBump hp hstep
  exact ⟨h1, h2, h3, sc, gPos, st', hgPos, hsc48, hch, hex, rest⟩

theorem SlottedOpenStep.poolStructInv {fastSmall : Bool} {req physBudget slotsBudget physRem slotsRem : Nat}
    {st st'' : Pure.MallocngState} (hp : Pure.PoolStructInv st)
    (hstep : SlottedOpenStep fastSmall req physBudget slotsBudget st st'' physRem slotsRem) :
    Pure.PoolStructInv st'' ∧ Pure.slottedUserAllocCount st'' = Pure.slottedUserAllocCount st + 1 ∧
    Pure.mmap63UserAllocCount st'' = Pure.mmap63UserAllocCount st ∧
    ∃ (sc gPos : Nat) (st' : Pure.MallocngState) (hgPos : gPos < st'.groups.length),
      sc < 48 ∧ SlottedSizeClassChoice req sc ∧
      AllocSlotExtraPost fastSmall sc req st st' gPos physBudget slotsBudget physRem slotsRem ∧
      (∀ gidLo, Pure.slottedUserAllocCountAfter st'' gidLo =
        Pure.slottedUserAllocCountAfter st gidLo + (if gidLo ≤ (st'.groups[gPos]'hgPos).groupId then 1 else 0)) ∧
      st''.groups.map Pure.GroupDesc.physBytes = st'.groups.map Pure.GroupDesc.physBytes ∧
      st''.metaAreas = st'.metaAreas ∧ st''.freeMetaRing = st'.freeMetaRing ∧
      st''.availMetaCount = st'.availMetaCount ∧ st''.groups.length = st'.groups.length :=
  SlottedOpenStepAt.poolStructInv hp hstep

private theorem filter_map_set_eq_slotted {α β : Type} (xs : List α) {i : Nat} (hi : i < xs.length)
    (v : α) (p : α → Bool) (f : α → β)
    (hp : p v = p (xs[i]'hi)) (hf : f v = f (xs[i]'hi)) :
    ((xs.set i v).filter p).map f = (xs.filter p).map f := by
  induction xs generalizing i with
  | nil => nomatch hi
  | cons x tl ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hp hf; dsimp only [List.set, List.filter]
      rw [hp]; cases p x <;> simp [hf]
    | succ j =>
      simp only [List.getElem_cons_succ] at hp hf; dsimp only [List.set, List.filter]
      cases p x <;> simp [ih (Nat.lt_of_succ_lt_succ hi) hp hf]

/-- Complete `OpenPoolPure` conservation and guarded root-`mmap` trichotomy across
    `SlottedOpenStepAt vg false` (`fastSmall = false`). -/
theorem SlottedOpenStepAt.openPoolDerived {vg : VaGranularity}
    {req physBudget slotsBudget physRem slotsRem : Nat} {st st'' : Pure.MallocngState}
    (hp : Pure.PoolStructInv st)
    (hstep : SlottedOpenStepAt vg false req physBudget slotsBudget st st'' physRem slotsRem) :
    Pure.PoolStructInv st'' ∧
    Pure.slottedUserAllocCount st'' = Pure.slottedUserAllocCount st + 1 ∧
    Pure.mmap63UserAllocCount st'' = Pure.mmap63UserAllocCount st ∧
    Pure.heapPhysUsed st'' + physRem = Pure.heapPhysUsed st + physBudget ∧
    Pure.heapSlotsUsed st + slotsBudget ≤ Pure.heapSlotsUsed st'' + slotsRem ∧
    Pure.mmap63PhysUsed st'' = Pure.mmap63PhysUsed st ∧
    (st''.groups.filter (fun g => g.sc == Pure.MMAP_SC)).length =
      (st.groups.filter (fun g => g.sc == Pure.MMAP_SC)).length ∧
    ((∀ c, 9 ≤ c → c ≤ 19 → Pure.nestedSlotsAtSc st c ≤ 159) →
      (∀ c, 9 ≤ c → c ≤ 19 → Pure.nestedSlotsAtSc st'' c ≤ 159)) ∧
    ∃ sc < 48,
      SlottedSizeClassChoice req sc ∧
      Pure.heapSlotsUsed st'' ≤ Pure.heapSlotsUsed st + Pure.allocSlotSlotsNeed sc ∧
      (∀ c < sc, Pure.usageAtSc st'' c = Pure.usageAtSc st c ∧
        Pure.nestedSlotsAtSc st'' c = Pure.nestedSlotsAtSc st c) ∧
      (Pure.allocSlotMaxDepth sc + 1 ≤ st.freeMetaRing.length + st.availMetaCount →
        st''.metaAreas.length = st.metaAreas.length ∧
        st.freeMetaRing.length + st.availMetaCount ≤
          st''.freeMetaRing.length + st''.availMetaCount + Pure.allocSlotMaxDepth sc + 1) ∧
      (st''.metaAreas.length = st.metaAreas.length ∨
        (st''.metaAreas.length = st.metaAreas.length + 1 ∧
          101 * st.metaAreas.length ≤ st''.groups.length)) ∧
      ((Pure.slottedMappedGroupCount st'' = Pure.slottedMappedGroupCount st ∧
          Pure.slottedRootPhysUsed st'' = Pure.slottedRootPhysUsed st) ∨
        ∃ (rSc cnt' pgLen : Nat),
          sc ≤ rSc ∧ 7 ≤ rSc ∧ rSc < 48 ∧ (sc < rSc → rSc ≤ 23) ∧
          1 ≤ cnt' ∧ cnt' ≤ 32 ∧
          Pure.slottedMappedGroupCount st'' = Pure.slottedMappedGroupCount st + 1 ∧
          Pure.slottedRootPhysUsed st'' = Pure.slottedRootPhysUsed st + pgLen ∧
          (∀ g0 ∈ st.groups, g0.sc = rSc → g0.availMask = 0#32 ∧ g0.freedMask = 0#32) ∧
          let cnt := Pure.exactAllocSlotCnt rSc (st.usageByClass.getD rSc 0#64).toNat
          2048 < cnt * Pure.sizeClassStride rSc + 16 ∧
          ((Pure.isGuardedCntOverride rSc cnt cnt' = true ∧
              pgLen = Arm64.Process.pageAlignUp (cnt' * Pure.sizeClassStride rSc + 16)) ∨
            (rSc = sc ∧ 28 ≤ sc ∧ cnt' = 1 ∧ pgLen = Arm64.Process.pageAlignUp (req + 20) ∧
              (pgLen < Pure.sizeClassStride sc + 16 ∨
                (Pure.sizeClassStride sc + 16 ≤ pgLen ∧ 16384 ≤ pgLen))))) := by
  obtain ⟨hp'', hsl'', hmm'', _⟩ := SlottedOpenStepAt.poolStructInv hp hstep
  obtain ⟨_, _, _, _, sc, gPos, st', hgPos, off, hsc48, hchoice, _, hextra, _, _, hst''⟩ := hstep
  obtain ⟨hphys_tr, hslots_tr, htr⟩ := hextra.2.2.2.2.2.2.2.2.2
  obtain ⟨hs_le, hm63p, hm63c, hlow, hsup, hma_or, hmed, hroot⟩ := htr.derived hsc48
  let g := st'.groups[gPos]'hgPos
  let g' : Pure.GroupDesc := { g with
    availMask := Pure.popLowestBit32 g.availMask
    slots := g.slots.set (Pure.ctz32Pure g.availMask) (.userAlloc st'.nextAllocId req off) }
  have hlen_eq : ∀ p : Pure.GroupDesc → Bool, p g' = p g →
      (st''.groups.filter p).length = (st'.groups.filter p).length := fun p hp_eq => by
    rw [hst'']; simpa [Pure.commitUserAllocState] using congrArg List.length
      (filter_map_set_eq_slotted st'.groups hgPos g' p (fun _ => ()) hp_eq rfl)
  have hsum_eq : ∀ (p : Pure.GroupDesc → Bool) (f : Pure.GroupDesc → Nat), p g' = p g → f g' = f g →
      ((st''.groups.filter p).map f).sum = ((st'.groups.filter p).map f).sum := fun p f hp_eq hf_eq => by
    rw [hst'']; exact congrArg List.sum (filter_map_set_eq_slotted st'.groups hgPos g' p f hp_eq hf_eq)
  have hma_eq : st''.metaAreas.length = st'.metaAreas.length := by rw [hst'']; rfl
  have hfmr_eq : st''.freeMetaRing.length = st'.freeMetaRing.length := by rw [hst'']; rfl
  have havc_eq : st''.availMetaCount = st'.availMetaCount := by rw [hst'']; rfl
  have hgl_eq : st''.groups.length = st'.groups.length := by rw [hst'']; simp [Pure.commitUserAllocState]
  have hhp_eq : Pure.heapPhysUsed st'' = Pure.heapPhysUsed st' := by
    unfold Pure.heapPhysUsed; rw [hma_eq, hst'']; dsimp only [Pure.commitUserAllocState]
    rw [sum_physBytes_set (g' := g') hgPos rfl]
  have hhs_eq : Pure.heapSlotsUsed st'' = Pure.heapSlotsUsed st' := by
    unfold Pure.heapSlotsUsed Pure.mappedGroupCount; rw [hma_eq, hlen_eq _ rfl]
  have hm63p_eq : Pure.mmap63PhysUsed st'' = Pure.mmap63PhysUsed st' := hsum_eq _ _ rfl rfl
  have hm63c_eq : (st''.groups.filter (fun x => x.sc == Pure.MMAP_SC)).length =
      (st'.groups.filter (fun x => x.sc == Pure.MMAP_SC)).length := hlen_eq _ rfl
  have hslmc_eq : Pure.slottedMappedGroupCount st'' = Pure.slottedMappedGroupCount st' := hlen_eq _ rfl
  have hslp_eq : Pure.slottedRootPhysUsed st'' = Pure.slottedRootPhysUsed st' := hsum_eq _ _ rfl rfl
  have husg_eq : ∀ c, Pure.usageAtSc st'' c = Pure.usageAtSc st' c := fun c => hsum_eq _ _ rfl rfl
  have hnst_eq : ∀ c, Pure.nestedSlotsAtSc st'' c = Pure.nestedSlotsAtSc st' c := fun c => hsum_eq _ _ rfl rfl
  refine ⟨hp'', hsl'', hmm'', by rw [hhp_eq]; exact hphys_tr, by rw [hhs_eq]; exact hslots_tr,
    hm63p_eq.trans hm63p, hm63c_eq.trans hm63c,
    fun hprev c hc9 hc19 => by rw [hnst_eq c]; exact hmed 0 (hp.toInFlight 0) hprev c hc9 hc19,
    sc, hsc48, hchoice, by rw [hhs_eq]; exact hs_le,
    fun c hc => ⟨(husg_eq c).trans (hlow c hc).1, (hnst_eq c).trans (hlow c hc).2⟩,
    fun hsup0 => by rw [hma_eq, hfmr_eq, havc_eq]; exact hsup hsup0,
    by rw [hma_eq, hgl_eq]; simpa using hma_or 0 (hp.toInFlight 0),
    by rw [hslmc_eq, hslp_eq]; exact hroot⟩

/-- Strengthened `OpenPoolPure` conservation, `inUse < 4 * cnt`-guarded root-`mmap` trichotomy,
    and musl's size-class bump usage guard (`usage_by_class[sc0] = 0 ∧ usage_by_class[sc0 + 1] ≤ 12`)
    across `SlottedOpenStepAt vg false` (`fastSmall = false`). -/
theorem SlottedOpenStepAt.openPoolRootCntGuardBump {vg : VaGranularity}
    {req physBudget slotsBudget physRem slotsRem : Nat} {st st'' : Pure.MallocngState}
    (hp : Pure.PoolStructInv st)
    (hstep : SlottedOpenStepAt vg false req physBudget slotsBudget st st'' physRem slotsRem) :
    Pure.PoolStructInv st'' ∧
    Pure.slottedUserAllocCount st'' = Pure.slottedUserAllocCount st + 1 ∧
    Pure.mmap63UserAllocCount st'' = Pure.mmap63UserAllocCount st ∧
    Pure.heapPhysUsed st'' + physRem = Pure.heapPhysUsed st + physBudget ∧
    Pure.heapSlotsUsed st + slotsBudget ≤ Pure.heapSlotsUsed st'' + slotsRem ∧
    Pure.mmap63PhysUsed st'' = Pure.mmap63PhysUsed st ∧
    (st''.groups.filter (fun g => g.sc == Pure.MMAP_SC)).length =
      (st.groups.filter (fun g => g.sc == Pure.MMAP_SC)).length ∧
    ((∀ c, 9 ≤ c → c ≤ 19 → Pure.nestedSlotsAtSc st c ≤ 159) →
      (∀ c, 9 ≤ c → c ≤ 19 → Pure.nestedSlotsAtSc st'' c ≤ 159)) ∧
    (∀ c, Pure.usageAtSc st c ≤ Pure.usageAtSc st'' c) ∧
    ∃ sc < 48,
      SlottedSizeClassChoice req sc ∧
      (sc = Pure.sizeToClass req + 1 →
        (st.usageByClass.getD (Pure.sizeToClass req) 0#64).toNat = 0 ∧
        (st.usageByClass.getD (Pure.sizeToClass req + 1) 0#64).toNat ≤ 12) ∧
      Pure.heapSlotsUsed st'' ≤ Pure.heapSlotsUsed st + Pure.allocSlotSlotsNeed sc ∧
      (∀ c < sc, Pure.usageAtSc st'' c = Pure.usageAtSc st c ∧
        Pure.nestedSlotsAtSc st'' c = Pure.nestedSlotsAtSc st c) ∧
      (Pure.allocSlotMaxDepth sc + 1 ≤ st.freeMetaRing.length + st.availMetaCount →
        st''.metaAreas.length = st.metaAreas.length ∧
        st.freeMetaRing.length + st.availMetaCount ≤
          st''.freeMetaRing.length + st''.availMetaCount + Pure.allocSlotMaxDepth sc + 1) ∧
      (st''.metaAreas.length = st.metaAreas.length ∨
        (st''.metaAreas.length = st.metaAreas.length + 1 ∧
          101 * st.metaAreas.length ≤ st''.groups.length)) ∧
      ((Pure.slottedMappedGroupCount st'' = Pure.slottedMappedGroupCount st ∧
          Pure.slottedRootPhysUsed st'' = Pure.slottedRootPhysUsed st ∧
          ∀ c, 20 ≤ c → Pure.usageAtSc st'' c = Pure.usageAtSc st c) ∨
        ∃ (rSc cnt' pgLen : Nat),
          sc ≤ rSc ∧ 7 ≤ rSc ∧ rSc < 48 ∧ (sc < rSc → rSc ≤ 23) ∧
          1 ≤ cnt' ∧ cnt' ≤ 32 ∧
          Pure.slottedMappedGroupCount st'' = Pure.slottedMappedGroupCount st + 1 ∧
          Pure.slottedRootPhysUsed st'' = Pure.slottedRootPhysUsed st + pgLen ∧
          Pure.usageAtSc st'' rSc = Pure.usageAtSc st rSc + cnt' ∧
          (∀ c, 20 ≤ c → c ≠ rSc → Pure.usageAtSc st'' c = Pure.usageAtSc st c) ∧
          (∀ g0 ∈ st.groups, g0.sc = rSc → g0.availMask = 0#32 ∧ g0.freedMask = 0#32) ∧
          let inUse := (st.usageByClass.getD rSc 0#64).toNat
          let cnt := Pure.exactAllocSlotCnt rSc inUse
          inUse = Pure.usageAtSc st rSc ∧
          2048 < cnt * Pure.sizeClassStride rSc + 16 ∧
          ((Pure.isGuardedCntOverride rSc cnt cnt' = true ∧
              (cnt' = cnt ∨ inUse < 4 * cnt) ∧
              pgLen = Arm64.Process.pageAlignUp (cnt' * Pure.sizeClassStride rSc + 16)) ∨
            (rSc = sc ∧ 28 ≤ sc ∧ cnt' = 1 ∧ pgLen = Arm64.Process.pageAlignUp (req + 20) ∧
              (pgLen < Pure.sizeClassStride sc + 16 ∨
                (Pure.sizeClassStride sc + 16 ≤ pgLen ∧ 16384 ≤ pgLen))))) := by
  obtain ⟨hp'', hsl'', hmm'', _⟩ := SlottedOpenStepAt.poolStructInv hp hstep
  obtain ⟨_, _, _, _, sc, gPos, st', hgPos, off, hsc48, hchoice, _, hextra, ⟨_, hbump⟩, _, hst''⟩ := hstep
  obtain ⟨hphys_tr, hslots_tr, htr⟩ := hextra.2.2.2.2.2.2.2.2.2
  obtain ⟨hs_le, hm63p, hm63c, hlow, hsup, hma_or, hmed, _⟩ := htr.derived hsc48
  obtain ⟨husg_mono, hroot_g⟩ := htr.derived_rootCntGuard hsc48 (hp.toInFlight 0)
  let g := st'.groups[gPos]'hgPos
  let g' : Pure.GroupDesc := { g with
    availMask := Pure.popLowestBit32 g.availMask
    slots := g.slots.set (Pure.ctz32Pure g.availMask) (.userAlloc st'.nextAllocId req off) }
  have hlen_eq : ∀ p : Pure.GroupDesc → Bool, p g' = p g →
      (st''.groups.filter p).length = (st'.groups.filter p).length := fun p hp_eq => by
    rw [hst'']; simpa [Pure.commitUserAllocState] using congrArg List.length
      (filter_map_set_eq_slotted st'.groups hgPos g' p (fun _ => ()) hp_eq rfl)
  have hsum_eq : ∀ (p : Pure.GroupDesc → Bool) (f : Pure.GroupDesc → Nat), p g' = p g → f g' = f g →
      ((st''.groups.filter p).map f).sum = ((st'.groups.filter p).map f).sum := fun p f hp_eq hf_eq => by
    rw [hst'']; exact congrArg List.sum (filter_map_set_eq_slotted st'.groups hgPos g' p f hp_eq hf_eq)
  have hma_eq : st''.metaAreas.length = st'.metaAreas.length := by rw [hst'']; rfl
  have hfmr_eq : st''.freeMetaRing.length = st'.freeMetaRing.length := by rw [hst'']; rfl
  have havc_eq : st''.availMetaCount = st'.availMetaCount := by rw [hst'']; rfl
  have hgl_eq : st''.groups.length = st'.groups.length := by rw [hst'']; simp [Pure.commitUserAllocState]
  have hhp_eq : Pure.heapPhysUsed st'' = Pure.heapPhysUsed st' := by
    unfold Pure.heapPhysUsed; rw [hma_eq, hst'']; dsimp only [Pure.commitUserAllocState]
    rw [sum_physBytes_set (g' := g') hgPos rfl]
  have hhs_eq : Pure.heapSlotsUsed st'' = Pure.heapSlotsUsed st' := by
    unfold Pure.heapSlotsUsed Pure.mappedGroupCount; rw [hma_eq, hlen_eq _ rfl]
  have hm63p_eq : Pure.mmap63PhysUsed st'' = Pure.mmap63PhysUsed st' := hsum_eq _ _ rfl rfl
  have hm63c_eq : (st''.groups.filter (fun x => x.sc == Pure.MMAP_SC)).length =
      (st'.groups.filter (fun x => x.sc == Pure.MMAP_SC)).length := hlen_eq _ rfl
  have hslmc_eq : Pure.slottedMappedGroupCount st'' = Pure.slottedMappedGroupCount st' := hlen_eq _ rfl
  have hslp_eq : Pure.slottedRootPhysUsed st'' = Pure.slottedRootPhysUsed st' := hsum_eq _ _ rfl rfl
  have husg_eq : ∀ c, Pure.usageAtSc st'' c = Pure.usageAtSc st' c := fun c => hsum_eq _ _ rfl rfl
  have hnst_eq : ∀ c, Pure.nestedSlotsAtSc st'' c = Pure.nestedSlotsAtSc st' c := fun c => hsum_eq _ _ rfl rfl
  refine ⟨hp'', hsl'', hmm'', by rw [hhp_eq]; exact hphys_tr, by rw [hhs_eq]; exact hslots_tr,
    hm63p_eq.trans hm63p, hm63c_eq.trans hm63c,
    fun hprev c hc9 hc19 => by rw [hnst_eq c]; exact hmed 0 (hp.toInFlight 0) hprev c hc9 hc19,
    fun c => by rw [husg_eq c]; exact husg_mono c,
    sc, hsc48, hchoice, hbump.usage_of_poolStructInv hp, by rw [hhs_eq]; exact hs_le,
    fun c hc => ⟨(husg_eq c).trans (hlow c hc).1, (hnst_eq c).trans (hlow c hc).2⟩,
    fun hsup0 => by rw [hma_eq, hfmr_eq, havc_eq]; exact hsup hsup0,
    by rw [hma_eq, hgl_eq]; simpa using hma_or 0 (hp.toInFlight 0), ?_⟩
  rcases hroot_g with ⟨hmc0, hsp0, hu20_0⟩ |
    ⟨rSc, cnt', pgLen, h1, h2, h3, h4, h5, h6, hmc1, hsp1, hur1, hu20_1, hfull1, hin1, hgt1, hch1⟩
  · exact Or.inl ⟨hslmc_eq.trans hmc0, hslp_eq.trans hsp0, fun c hc => (husg_eq c).trans (hu20_0 c hc)⟩
  · exact Or.inr ⟨rSc, cnt', pgLen, h1, h2, h3, h4, h5, h6,
      hslmc_eq.trans hmc1, hslp_eq.trans hsp1, (husg_eq rSc).trans hur1,
      fun c hc hne => (husg_eq c).trans (hu20_1 c hc hne), hfull1, hin1, hgt1, hch1⟩

theorem SlottedOpenStep.openPoolRootCntGuardBump
    {req physBudget slotsBudget physRem slotsRem : Nat} {st st'' : Pure.MallocngState}
    (hp : Pure.PoolStructInv st)
    (hstep : SlottedOpenStep false req physBudget slotsBudget st st'' physRem slotsRem) :
    Pure.PoolStructInv st'' ∧
    Pure.slottedUserAllocCount st'' = Pure.slottedUserAllocCount st + 1 ∧
    Pure.mmap63UserAllocCount st'' = Pure.mmap63UserAllocCount st ∧
    Pure.heapPhysUsed st'' + physRem = Pure.heapPhysUsed st + physBudget ∧
    Pure.heapSlotsUsed st + slotsBudget ≤ Pure.heapSlotsUsed st'' + slotsRem ∧
    Pure.mmap63PhysUsed st'' = Pure.mmap63PhysUsed st ∧
    (st''.groups.filter (fun g => g.sc == Pure.MMAP_SC)).length =
      (st.groups.filter (fun g => g.sc == Pure.MMAP_SC)).length ∧
    ((∀ c, 9 ≤ c → c ≤ 19 → Pure.nestedSlotsAtSc st c ≤ 159) →
      (∀ c, 9 ≤ c → c ≤ 19 → Pure.nestedSlotsAtSc st'' c ≤ 159)) ∧
    (∀ c, Pure.usageAtSc st c ≤ Pure.usageAtSc st'' c) ∧
    ∃ sc < 48,
      SlottedSizeClassChoice req sc ∧
      (sc = Pure.sizeToClass req + 1 →
        (st.usageByClass.getD (Pure.sizeToClass req) 0#64).toNat = 0 ∧
        (st.usageByClass.getD (Pure.sizeToClass req + 1) 0#64).toNat ≤ 12) ∧
      Pure.heapSlotsUsed st'' ≤ Pure.heapSlotsUsed st + Pure.allocSlotSlotsNeed sc ∧
      (∀ c < sc, Pure.usageAtSc st'' c = Pure.usageAtSc st c ∧
        Pure.nestedSlotsAtSc st'' c = Pure.nestedSlotsAtSc st c) ∧
      (Pure.allocSlotMaxDepth sc + 1 ≤ st.freeMetaRing.length + st.availMetaCount →
        st''.metaAreas.length = st.metaAreas.length ∧
        st.freeMetaRing.length + st.availMetaCount ≤
          st''.freeMetaRing.length + st''.availMetaCount + Pure.allocSlotMaxDepth sc + 1) ∧
      (st''.metaAreas.length = st.metaAreas.length ∨
        (st''.metaAreas.length = st.metaAreas.length + 1 ∧
          101 * st.metaAreas.length ≤ st''.groups.length)) ∧
      ((Pure.slottedMappedGroupCount st'' = Pure.slottedMappedGroupCount st ∧
          Pure.slottedRootPhysUsed st'' = Pure.slottedRootPhysUsed st ∧
          ∀ c, 20 ≤ c → Pure.usageAtSc st'' c = Pure.usageAtSc st c) ∨
        ∃ (rSc cnt' pgLen : Nat),
          sc ≤ rSc ∧ 7 ≤ rSc ∧ rSc < 48 ∧ (sc < rSc → rSc ≤ 23) ∧
          1 ≤ cnt' ∧ cnt' ≤ 32 ∧
          Pure.slottedMappedGroupCount st'' = Pure.slottedMappedGroupCount st + 1 ∧
          Pure.slottedRootPhysUsed st'' = Pure.slottedRootPhysUsed st + pgLen ∧
          Pure.usageAtSc st'' rSc = Pure.usageAtSc st rSc + cnt' ∧
          (∀ c, 20 ≤ c → c ≠ rSc → Pure.usageAtSc st'' c = Pure.usageAtSc st c) ∧
          (∀ g0 ∈ st.groups, g0.sc = rSc → g0.availMask = 0#32 ∧ g0.freedMask = 0#32) ∧
          let inUse := (st.usageByClass.getD rSc 0#64).toNat
          let cnt := Pure.exactAllocSlotCnt rSc inUse
          inUse = Pure.usageAtSc st rSc ∧
          2048 < cnt * Pure.sizeClassStride rSc + 16 ∧
          ((Pure.isGuardedCntOverride rSc cnt cnt' = true ∧
              (cnt' = cnt ∨ inUse < 4 * cnt) ∧
              pgLen = Arm64.Process.pageAlignUp (cnt' * Pure.sizeClassStride rSc + 16)) ∨
            (rSc = sc ∧ 28 ≤ sc ∧ cnt' = 1 ∧ pgLen = Arm64.Process.pageAlignUp (req + 20) ∧
              (pgLen < Pure.sizeClassStride sc + 16 ∨
                (Pure.sizeClassStride sc + 16 ≤ pgLen ∧ 16384 ≤ pgLen))))) :=
  SlottedOpenStepAt.openPoolRootCntGuardBump hp hstep

/-- Strengthened `OpenPoolPure` conservation and `inUse < 4 * cnt`-guarded root-`mmap` trichotomy
    across `SlottedOpenStepAt vg false` (`fastSmall = false`), additionally tracking `usageAtSc`
    monotonicity and exact `rSc` slot growth `usageAtSc st'' rSc = usageAtSc st rSc + cnt'`. -/
theorem SlottedOpenStepAt.openPoolRootCntGuard {vg : VaGranularity}
    {req physBudget slotsBudget physRem slotsRem : Nat} {st st'' : Pure.MallocngState}
    (hp : Pure.PoolStructInv st)
    (hstep : SlottedOpenStepAt vg false req physBudget slotsBudget st st'' physRem slotsRem) :
    Pure.PoolStructInv st'' ∧
    Pure.slottedUserAllocCount st'' = Pure.slottedUserAllocCount st + 1 ∧
    Pure.mmap63UserAllocCount st'' = Pure.mmap63UserAllocCount st ∧
    Pure.heapPhysUsed st'' + physRem = Pure.heapPhysUsed st + physBudget ∧
    Pure.heapSlotsUsed st + slotsBudget ≤ Pure.heapSlotsUsed st'' + slotsRem ∧
    Pure.mmap63PhysUsed st'' = Pure.mmap63PhysUsed st ∧
    (st''.groups.filter (fun g => g.sc == Pure.MMAP_SC)).length =
      (st.groups.filter (fun g => g.sc == Pure.MMAP_SC)).length ∧
    ((∀ c, 9 ≤ c → c ≤ 19 → Pure.nestedSlotsAtSc st c ≤ 159) →
      (∀ c, 9 ≤ c → c ≤ 19 → Pure.nestedSlotsAtSc st'' c ≤ 159)) ∧
    (∀ c, Pure.usageAtSc st c ≤ Pure.usageAtSc st'' c) ∧
    ∃ sc < 48,
      SlottedSizeClassChoice req sc ∧
      Pure.heapSlotsUsed st'' ≤ Pure.heapSlotsUsed st + Pure.allocSlotSlotsNeed sc ∧
      (∀ c < sc, Pure.usageAtSc st'' c = Pure.usageAtSc st c ∧
        Pure.nestedSlotsAtSc st'' c = Pure.nestedSlotsAtSc st c) ∧
      (Pure.allocSlotMaxDepth sc + 1 ≤ st.freeMetaRing.length + st.availMetaCount →
        st''.metaAreas.length = st.metaAreas.length ∧
        st.freeMetaRing.length + st.availMetaCount ≤
          st''.freeMetaRing.length + st''.availMetaCount + Pure.allocSlotMaxDepth sc + 1) ∧
      (st''.metaAreas.length = st.metaAreas.length ∨
        (st''.metaAreas.length = st.metaAreas.length + 1 ∧
          101 * st.metaAreas.length ≤ st''.groups.length)) ∧
      ((Pure.slottedMappedGroupCount st'' = Pure.slottedMappedGroupCount st ∧
          Pure.slottedRootPhysUsed st'' = Pure.slottedRootPhysUsed st ∧
          ∀ c, 20 ≤ c → Pure.usageAtSc st'' c = Pure.usageAtSc st c) ∨
        ∃ (rSc cnt' pgLen : Nat),
          sc ≤ rSc ∧ 7 ≤ rSc ∧ rSc < 48 ∧ (sc < rSc → rSc ≤ 23) ∧
          1 ≤ cnt' ∧ cnt' ≤ 32 ∧
          Pure.slottedMappedGroupCount st'' = Pure.slottedMappedGroupCount st + 1 ∧
          Pure.slottedRootPhysUsed st'' = Pure.slottedRootPhysUsed st + pgLen ∧
          Pure.usageAtSc st'' rSc = Pure.usageAtSc st rSc + cnt' ∧
          (∀ c, 20 ≤ c → c ≠ rSc → Pure.usageAtSc st'' c = Pure.usageAtSc st c) ∧
          (∀ g0 ∈ st.groups, g0.sc = rSc → g0.availMask = 0#32 ∧ g0.freedMask = 0#32) ∧
          let inUse := (st.usageByClass.getD rSc 0#64).toNat
          let cnt := Pure.exactAllocSlotCnt rSc inUse
          inUse = Pure.usageAtSc st rSc ∧
          2048 < cnt * Pure.sizeClassStride rSc + 16 ∧
          ((Pure.isGuardedCntOverride rSc cnt cnt' = true ∧
              (cnt' = cnt ∨ inUse < 4 * cnt) ∧
              pgLen = Arm64.Process.pageAlignUp (cnt' * Pure.sizeClassStride rSc + 16)) ∨
            (rSc = sc ∧ 28 ≤ sc ∧ cnt' = 1 ∧ pgLen = Arm64.Process.pageAlignUp (req + 20) ∧
              (pgLen < Pure.sizeClassStride sc + 16 ∨
                (Pure.sizeClassStride sc + 16 ≤ pgLen ∧ 16384 ≤ pgLen))))) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, sc, hsc48, hch, _, rest⟩ :=
    SlottedOpenStepAt.openPoolRootCntGuardBump hp hstep
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, sc, hsc48, hch, rest⟩

theorem SlottedOpenStep.openPoolRootCntGuard
    {req physBudget slotsBudget physRem slotsRem : Nat} {st st'' : Pure.MallocngState}
    (hp : Pure.PoolStructInv st)
    (hstep : SlottedOpenStep false req physBudget slotsBudget st st'' physRem slotsRem) :
    Pure.PoolStructInv st'' ∧
    Pure.slottedUserAllocCount st'' = Pure.slottedUserAllocCount st + 1 ∧
    Pure.mmap63UserAllocCount st'' = Pure.mmap63UserAllocCount st ∧
    Pure.heapPhysUsed st'' + physRem = Pure.heapPhysUsed st + physBudget ∧
    Pure.heapSlotsUsed st + slotsBudget ≤ Pure.heapSlotsUsed st'' + slotsRem ∧
    Pure.mmap63PhysUsed st'' = Pure.mmap63PhysUsed st ∧
    (st''.groups.filter (fun g => g.sc == Pure.MMAP_SC)).length =
      (st.groups.filter (fun g => g.sc == Pure.MMAP_SC)).length ∧
    ((∀ c, 9 ≤ c → c ≤ 19 → Pure.nestedSlotsAtSc st c ≤ 159) →
      (∀ c, 9 ≤ c → c ≤ 19 → Pure.nestedSlotsAtSc st'' c ≤ 159)) ∧
    (∀ c, Pure.usageAtSc st c ≤ Pure.usageAtSc st'' c) ∧
    ∃ sc < 48,
      SlottedSizeClassChoice req sc ∧
      Pure.heapSlotsUsed st'' ≤ Pure.heapSlotsUsed st + Pure.allocSlotSlotsNeed sc ∧
      (∀ c < sc, Pure.usageAtSc st'' c = Pure.usageAtSc st c ∧
        Pure.nestedSlotsAtSc st'' c = Pure.nestedSlotsAtSc st c) ∧
      (Pure.allocSlotMaxDepth sc + 1 ≤ st.freeMetaRing.length + st.availMetaCount →
        st''.metaAreas.length = st.metaAreas.length ∧
        st.freeMetaRing.length + st.availMetaCount ≤
          st''.freeMetaRing.length + st''.availMetaCount + Pure.allocSlotMaxDepth sc + 1) ∧
      (st''.metaAreas.length = st.metaAreas.length ∨
        (st''.metaAreas.length = st.metaAreas.length + 1 ∧
          101 * st.metaAreas.length ≤ st''.groups.length)) ∧
      ((Pure.slottedMappedGroupCount st'' = Pure.slottedMappedGroupCount st ∧
          Pure.slottedRootPhysUsed st'' = Pure.slottedRootPhysUsed st ∧
          ∀ c, 20 ≤ c → Pure.usageAtSc st'' c = Pure.usageAtSc st c) ∨
        ∃ (rSc cnt' pgLen : Nat),
          sc ≤ rSc ∧ 7 ≤ rSc ∧ rSc < 48 ∧ (sc < rSc → rSc ≤ 23) ∧
          1 ≤ cnt' ∧ cnt' ≤ 32 ∧
          Pure.slottedMappedGroupCount st'' = Pure.slottedMappedGroupCount st + 1 ∧
          Pure.slottedRootPhysUsed st'' = Pure.slottedRootPhysUsed st + pgLen ∧
          Pure.usageAtSc st'' rSc = Pure.usageAtSc st rSc + cnt' ∧
          (∀ c, 20 ≤ c → c ≠ rSc → Pure.usageAtSc st'' c = Pure.usageAtSc st c) ∧
          (∀ g0 ∈ st.groups, g0.sc = rSc → g0.availMask = 0#32 ∧ g0.freedMask = 0#32) ∧
          let inUse := (st.usageByClass.getD rSc 0#64).toNat
          let cnt := Pure.exactAllocSlotCnt rSc inUse
          inUse = Pure.usageAtSc st rSc ∧
          2048 < cnt * Pure.sizeClassStride rSc + 16 ∧
          ((Pure.isGuardedCntOverride rSc cnt cnt' = true ∧
              (cnt' = cnt ∨ inUse < 4 * cnt) ∧
              pgLen = Arm64.Process.pageAlignUp (cnt' * Pure.sizeClassStride rSc + 16)) ∨
            (rSc = sc ∧ 28 ≤ sc ∧ cnt' = 1 ∧ pgLen = Arm64.Process.pageAlignUp (req + 20) ∧
              (pgLen < Pure.sizeClassStride sc + 16 ∨
                (Pure.sizeClassStride sc + 16 ≤ pgLen ∧ 16384 ≤ pgLen))))) :=
  SlottedOpenStepAt.openPoolRootCntGuard hp hstep

/-- ID-exposing open-state `AbiSpec` for `__libc_malloc_impl(req)` on `1 ≤ req < MMAP_THRESHOLD` at `vg`. -/
def mallocImplSlottedOpenIdSpecAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastSmall : Bool := false) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb0 =>
    let req := rb0.x0.toNat
    (match fastSmall with
     | false =>
       ⌜1 ≤ req ∧ req < Pure.MMAP_THRESHOLD ∧ Pure.MallocngStateInv st ∧
         Pure.mallocPhysCost req ≤ physBudget ∧ Pure.mallocSlotsCost req ≤ slotsBudget ∧
         4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
           physBudget ≤ maxHeapPhysInit vg ∧
         metaShiftGuardAt vg st 25⌝
     | true =>
       ⌜1 ≤ req ∧ req < Pure.MMAP_THRESHOLD ∧ Pure.MallocngStateInv st ∧
         (∀ sc, SlottedSizeClassChoice req sc → AllocSlotFastSmallPre sc req st physBudget slotsBudget) ∧
         4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
           physBudget ≤ maxHeapPhysInit vg⌝) ∗
    mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget
  post := fun rb0 rb' =>
    let req := rb0.x0.toNat; let ptr := rb'.x0
    ∃ₛ (allocId : Nat) (st'' : Pure.MallocngState) (physRem slotsRem : Nat),
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
        SlottedOpenIdStepAt vg fastSmall req physBudget slotsBudget st st'' allocId physRem slotsRem⌝ ∗
      ptsToUninit ptr req ∗ MallocngBlockWithId γ allocId ptr req ∗
      mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem

abbrev mallocImplSlottedOpenIdSpec (γ : GName) (pl : LinkPlacement) (st : Pure.MallocngState)
    (retiredIds : List Nat) (pb sb sn : Nat) (fastSmall : Bool := false) : AbiSpec :=
  mallocImplSlottedOpenIdSpecAt .gib64 γ pl st retiredIds pb sb sn fastSmall

def slottedOpenIdRetPostAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (rb0 : MachineRegs) (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastSmall : Bool := false) (retPc : BitVec 64) : SepProp :=
  ⌜retPc = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs, ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
    regsOwn rb' ∗ StackBelow rb0.sp stackNeed ∗
    (mallocImplSlottedOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall).post rb0 rb'

abbrev slottedOpenIdRetPost (γ : GName) (pl : LinkPlacement) (rb0 : MachineRegs)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (pb sb sn : Nat) (fastSmall : Bool := false) (retPc : BitVec 64) : SepProp :=
  slottedOpenIdRetPostAt .gib64 γ pl rb0 st retiredIds pb sb sn fastSmall retPc

/-- Zero-tracking ID-exposing open-state `AbiSpec` for `__libc_malloc_impl(req)` on
    `1 ≤ req < MMAP_THRESHOLD` at `vg`: identical to `mallocImplSlottedOpenIdSpecAt` except that
    trimmed single-slot root-`mmap` allocations (`isTrimmedSingleMmapGroup = true`, where strong
    `__malloc_allzerop` returns `1`) preserve `ptsTo ptr .full (List.replicate req 0#8)` instead of
    weakening to `ptsToUninit`. -/
def mallocImplSlottedOpenIdZeroSpecAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastSmall : Bool := false) : AbiSpec where
  stackNeed := stackNeed
  pre := (mallocImplSlottedOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall).pre
  post := fun rb0 rb' =>
    let req := rb0.x0.toNat; let ptr := rb'.x0
    ∃ₛ (allocId : Nat) (st'' : Pure.MallocngState) (physRem slotsRem : Nat) (isZero : Bool),
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
        SlottedOpenIdStepAt vg fastSmall req physBudget slotsBudget st st'' allocId physRem slotsRem ∧
        (∀ {gPos idx off} (hgPos : gPos < st''.groups.length)
           (hidx : idx < (st''.groups[gPos]'hgPos).slots.length),
           (st''.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off →
           (st''.groups[gPos]'hgPos).sc < 48 ∧
           isTrimmedSingleMmapGroup (st''.groups[gPos]'hgPos) = isZero)⌝ ∗
      (if isZero then ptsTo ptr .full (List.replicate req 0#8) else ptsToUninit ptr req) ∗
      MallocngBlockWithId γ allocId ptr req ∗
      mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem

def slottedOpenIdZeroRetPostAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (rb0 : MachineRegs) (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastSmall : Bool := false) (retPc : BitVec 64) : SepProp :=
  ⌜retPc = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs, ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
    regsOwn rb' ∗ StackBelow rb0.sp stackNeed ∗
    (mallocImplSlottedOpenIdZeroSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall).post rb0 rb'

/-- Granularity-parameterized open-state `AbiSpec` for `__libc_malloc_impl(req)` on `1 ≤ req < MMAP_THRESHOLD`. -/
def mallocImplSlottedOpenSpecAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastSmall : Bool := false) : AbiSpec where
  stackNeed := stackNeed
  pre := (mallocImplSlottedOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall).pre
  post := fun rb0 rb' =>
    let req := rb0.x0.toNat; let ptr := rb'.x0
    ∃ₛ (st'' : Pure.MallocngState) (physRem slotsRem : Nat),
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
        SlottedOpenStepAt vg fastSmall req physBudget slotsBudget st st'' physRem slotsRem⌝ ∗
      ptsToUninit ptr req ∗ MallocngBlock γ ptr req ∗
      mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem

/-- Open-state `AbiSpec` for `__libc_malloc_impl(req)` on `1 ≤ req < MMAP_THRESHOLD`. -/
def mallocImplSlottedOpenSpec (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastSmall : Bool := false) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb0 =>
    let req := rb0.x0.toNat
    (match fastSmall with
     | false =>
       ⌜1 ≤ req ∧ req < Pure.MMAP_THRESHOLD ∧ Pure.MallocngStateInv st ∧
         Pure.mallocPhysCost req ≤ physBudget ∧ Pure.mallocSlotsCost req ≤ slotsBudget ∧
         4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
           physBudget ≤ Pure.MAX_HEAP_PHYS_INIT⌝
     | true =>
       ⌜1 ≤ req ∧ req < Pure.MMAP_THRESHOLD ∧ Pure.MallocngStateInv st ∧
         (∀ sc, SlottedSizeClassChoice req sc → AllocSlotFastSmallPre sc req st physBudget slotsBudget) ∧
         4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
           physBudget ≤ Pure.MAX_HEAP_PHYS_INIT⌝) ∗
    mmapOpenHeapSep γ pl st retiredIds physBudget slotsBudget
  post := fun rb0 rb' =>
    let req := rb0.x0.toNat; let ptr := rb'.x0
    ∃ₛ (st'' : Pure.MallocngState) (physRem slotsRem : Nat),
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
        SlottedOpenStep fastSmall req physBudget slotsBudget st st'' physRem slotsRem⌝ ∗
      ptsToUninit ptr req ∗ MallocngBlock γ ptr req ∗
      mmapOpenHeapSep γ pl st'' retiredIds physRem slotsRem

@[simp] theorem mallocImplSlottedOpenSpecAt_gib64 (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat) (pb sb sn : Nat) (fastSmall : Bool) :
    mallocImplSlottedOpenSpecAt .gib64 γ pl st retiredIds pb sb sn fastSmall =
      mallocImplSlottedOpenSpec γ pl st retiredIds pb sb sn fastSmall := by
  cases fastSmall <;>
    (unfold mallocImplSlottedOpenSpecAt mallocImplSlottedOpenIdSpecAt mallocImplSlottedOpenSpec
     simp [mmapOpenHeapSepAt_gib64])

/-- Granularity-parameterized return postcondition at `rb0.x30` for open-state slotted allocation. -/
def slottedOpenRetPostAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement) (rb0 : MachineRegs)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastSmall : Bool := false) (retPc : BitVec 64) : SepProp :=
  ⌜retPc = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs, ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
    regsOwn rb' ∗ StackBelow rb0.sp stackNeed ∗
    (mallocImplSlottedOpenSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall).post rb0 rb'

/-- Return postcondition at `rb0.x30` for open-state slotted allocation. -/
def slottedOpenRetPost (γ : GName) (pl : LinkPlacement) (rb0 : MachineRegs)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastSmall : Bool := false) (retPc : BitVec 64) : SepProp :=
  ⌜retPc = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs, ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
    regsOwn rb' ∗ StackBelow rb0.sp stackNeed ∗
    (mallocImplSlottedOpenSpec γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall).post rb0 rb'

@[simp] theorem slottedOpenRetPostAt_gib64 (γ : GName) (pl : LinkPlacement) (rb0 : MachineRegs)
    (st : Pure.MallocngState) (retiredIds : List Nat) (pb sb sn : Nat) (fastSmall : Bool) :
    slottedOpenRetPostAt .gib64 γ pl rb0 st retiredIds pb sb sn fastSmall =
      slottedOpenRetPost γ pl rb0 st retiredIds pb sb sn fastSmall := by
  funext retPc; unfold slottedOpenRetPostAt slottedOpenRetPost; simp [mallocImplSlottedOpenSpecAt_gib64]

theorem mallocImplSlottedOpenIdSpecAt_post_to_open (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastSmall : Bool) (rb0 rb' : MachineRegs) :
    (mallocImplSlottedOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall).post rb0 rb' ⊢
    (mallocImplSlottedOpenSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall).post rb0 rb' := by
  dsimp only [mallocImplSlottedOpenIdSpecAt, mallocImplSlottedOpenSpecAt]
  refine sepExists_elim fun allocId => sepExists_mono fun st'' =>
    sepExists_mono fun physRem => sepExists_mono fun slotsRem => ?_
  refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, hstep⟩ =>
    pure_sepConj_intro_left ⟨h1, h2, h3, h4, hstep.to_step⟩ ?_
  exact sepConj_mono_right _ (sepConj_mono_left _ MallocngBlockWithId_to_block)

theorem slottedOpenIdRetPostAt_to_open (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (rb0 : MachineRegs) (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastSmall : Bool) (retPc : BitVec 64) :
    slottedOpenIdRetPostAt vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastSmall retPc ⊢
    slottedOpenRetPostAt vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastSmall retPc := by
  unfold slottedOpenIdRetPostAt slottedOpenRetPostAt
  exact sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _
      (mallocImplSlottedOpenIdSpecAt_post_to_open vg γ pl st retiredIds physBudget slotsBudget
        stackNeed fastSmall rb0 rb'))))

theorem mallocImplSlottedOpenIdZeroSpecAt_post_to_id (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastSmall : Bool) (rb0 rb' : MachineRegs) :
    (mallocImplSlottedOpenIdZeroSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall).post rb0 rb' ⊢
    |==> (mallocImplSlottedOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall).post rb0 rb' := by
  dsimp only [mallocImplSlottedOpenIdZeroSpecAt, mallocImplSlottedOpenIdSpecAt]
  refine sepExists_elim fun allocId => sepExists_elim fun st'' =>
    sepExists_elim fun physRem => sepExists_elim fun slotsRem =>
      sepExists_elim fun isZero => ?_
  refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, hstep, _⟩ => ?_
  have hmem :
      (if isZero then ptsTo rb'.x0 .full (List.replicate rb0.x0.toNat 0#8)
       else ptsToUninit rb'.x0 rb0.x0.toNat) ⊢
      |==> ptsToUninit rb'.x0 rb0.x0.toNat := by
    cases isZero
    · exact bupd_intro _
    · simpa [List.length_replicate] using
        ptsTo_uninit_of_full rb'.x0 (List.replicate rb0.x0.toNat 0#8)
  refine Entails.trans (Entails.trans (sepConj_mono_left _ hmem) (bupd_frame_r _ _)) (bupd_mono ?_)
  refine Entails.trans ?_ (sepExists_intro _ allocId)
  refine Entails.trans ?_ (sepExists_intro _ st'')
  refine Entails.trans ?_ (sepExists_intro _ physRem)
  refine Entails.trans ?_ (sepExists_intro _ slotsRem)
  exact pure_sepConj_intro_left ⟨h1, h2, h3, h4, hstep⟩ Entails.rfl

theorem slottedOpenIdZeroRetPostAt_to_id (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (rb0 : MachineRegs) (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastSmall : Bool) (retPc : BitVec 64) :
    slottedOpenIdZeroRetPostAt vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastSmall retPc ⊢
    |==> slottedOpenIdRetPostAt vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastSmall retPc := by
  unfold slottedOpenIdZeroRetPostAt slottedOpenIdRetPostAt
  refine pure_sepConj_elim_left fun hret => ?_
  refine sepExists_elim fun rb' => ?_
  refine pure_sepConj_elim_left fun hcs => ?_
  refine Entails.trans
    (sepConj_mono_right _ (sepConj_mono_right _
      (mallocImplSlottedOpenIdZeroSpecAt_post_to_id vg γ pl st retiredIds physBudget slotsBudget
        stackNeed fastSmall rb0 rb'))) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) ?_
  refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)
  refine pure_sepConj_intro_left hret (Entails.trans ?_ (sepExists_intro _ rb'))
  exact pure_sepConj_intro_left hcs Entails.rfl

section Slotted

variable {vg : VaGranularity} {onExit : ProcessOutcome → Prop} {ctx : SepProp}
  {pl : LinkPlacement} (deps : MallocngCoreDepsIfaceAt vg onExit pl)
  {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
  {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
  {γ : GName} {rb0 : MachineRegs} {st : Pure.MallocngState}
  {physBudget slotsBudget stackNeed : Nat} {retiredIds : List Nat} {fastSmall : Bool}

private theorem step_slotted_join_19c_zero_id_at [SepPersistent ctx] {rb : MachineRegs} {stMid : Pure.MallocngState}
    {sc req gPos physBudget' slotsBudget' : Nat} (hpl : MallocngPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl) (hdeps : ctx ⊢ deps.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bnd : 80 ≤ stackNeed ∧ stackNeed ≤ rb0.sp.toNat)
    (hf : MallocImplFrame rb0 rb) (hsc48 : sc < 48) (hchoice : SlottedSizeClassChoice req sc)
    (hbump : SlottedBumpUsageGuard st req sc)
    (hreq_hi : req < Pure.MMAP_THRESHOLD)
    (hgPos : gPos < stMid.groups.length) (hok : Pure.AllocSlotPostOk sc req stMid gPos)
    (hextra : AllocSlotExtraPost fastSmall sc req st stMid gPos physBudget slotsBudget physBudget' slotsBudget')
    (htbl_eq : stMid.allocTable = st.allocTable) (hpb_le : physBudget' ≤ physBudget) (hsb_le : slotsBudget' ≤ slotsBudget)
    (hphys_cap' : 4096 * stMid.metaAreas.length +
      (stMid.groups.map Pure.GroupDesc.physBytes).sum + physBudget' ≤ maxHeapPhysInit vg)
    (hx0_rb0 : rb0.x0.toNat = req) (hx20 : rb.x20 = BitVec.ofNat 64 req)
    (hx21 : rb.x21 = BitVec.ofNat 64 (Pure.ctz32Pure (stMid.groups[gPos]'hgPos).availMask))
    (hx22 : rb.x22 = (stMid.groups[gPos]'hgPos).metaAddr)
    (hx23 : rb.x23 = BitVec.ofNat 64 (Pure.ctz32Pure (stMid.groups[gPos]'hgPos).availMask))
    (hx24 : rb.x24 = Arm64.Obj.pageOf (pl.symAddr "__malloc_lock")) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x19c#64)
      (ctx ∗ regsOwn rb ∗ mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
        slottedGhostGlobalsSep γ pl st retiredIds ∗
        allocMetaStateSepAt vg pl stMid physBudget' slotsBudget' ∗ allocSlotGroupsPostSepAt vg stMid gPos)
      (slottedOpenIdZeroRetPostAt vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastSmall) := by
  unfold slottedGhostGlobalsSep slottedOpenIdZeroRetPostAt
  let g := stMid.groups[gPos]'hgPos; let idx := Pure.ctz32Pure g.availMask
  let g_pop : Pure.GroupDesc := { g with availMask := Pure.popLowestBit32 g.availMask }
  obtain ⟨hgPos_sf, hidx_len, hdr3, hsl_free, hsc_g, _, hfit0, hga_nz, hga_16,
    hlast, _, hidx_le, _, hva_pure⟩ := Pure.AllocSlotPostOk.slot_free_props hsc48 hok
  cases Subsingleton.elim hgPos_sf hgPos
  obtain ⟨hm_al, hm_bnd⟩ := metaAddr_align_bound_of_postOk hok hgPos
  have hmp52 : g.mapPages < 2 ^ 52 := mapPages_lt_2p52_of_postOk hok hgPos
  have hstr_lt : g.stride < 2 ^ 31 := Pure.AllocSlotPostOk.stride_lt_2pow31 sc req stMid gPos hgPos hsc48 hok
  have hsc_cases : g_pop.sc < 48 ∨ (g_pop.sc = Pure.MMAP_SC ∧ g_pop.lastIdx = 0 ∧ 0 < g_pop.mapPages) :=
    Or.inl (by change g.sc < 48; rw [hsc_g]; exact hsc48)
  rw [allocSlotGroupsPostSepAt_eq_extract_popped vg stMid hgPos, ← htbl_eq]
  let F_enf : SepProp := ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    ghostNatMapAuth γ stMid.allocTable ∗ sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
    allocMetaStateSepAt vg pl stMid physBudget' slotsBudget' ∗
    sepList (groupSepAt vg) (stMid.groups.take gPos ++ stMid.groups.drop (gPos + 1))
  have hfinish : ∀ (isZero : Bool) (hisZero : isTrimmedSingleMmapGroup g = isZero)
      (rb' : MachineRegs) (off : Nat),
      let ptr := g_pop.slotAddr idx + BitVec.ofNat 64 (16 * off)
      let g' := { g_pop with slots := g_pop.slots.set idx (.userAlloc stMid.nextAllocId req off) }
      CalleeSavedPreserved rb0 rb' → rb'.x0 = ptr → off ≤ 255 → 16 * off + req + 4 ≤ g_pop.stride →
      (ctx ∗ regsOwn rb' ∗ StackBelow rb0.sp stackNeed ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗ groupSepAt vg g' ∗
        (if isZero then ptsTo ptr .full (List.replicate req 0#8) else ptsToUninit ptr req) ∗ F_enf) ⊢
      |==> (⌜rb0.x30 = rb0.x30⌝ ∗ ∃ₛ rb'' : MachineRegs, ⌜CalleeSavedPreserved rb0 rb''⌝ ∗
        regsOwn rb'' ∗ StackBelow rb0.sp stackNeed ∗
        (mallocImplSlottedOpenIdZeroSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall).post rb0 rb'') := by
    intro isZero hisZero rb' off ptr g' hcs' hr0 hoff255 hfit'
    let st'' := Pure.commitUserAllocState stMid gPos g'
    let info : Pure.BlockInfo :=
      { ptr := ptr, reqSize := req, groupId := g.groupId, slotIdx := idx, offUnits := off, sc := g.sc, mapPages := g.mapPages }
    obtain ⟨hinv'', hnone'', htbl''⟩ := Pure.commitAllocSlotUserAlloc_inv hsc48 hok hgPos hreq_hi hoff255 hfit'
    obtain ⟨hptr_nz, hptr_16, hptr_va, hptr_64⟩ :=
      slot_ptr_props hga_nz hga_16 (groupStride_mod16 hsc_cases) hidx_le hfit' hva_pure
    have hcap'' : 4096 * st''.metaAreas.length +
        (st''.groups.map Pure.GroupDesc.physBytes).sum + physBudget' ≤ maxHeapPhysInit vg := by
      dsimp only [st'', Pure.commitUserAllocState]
      rw [sum_physBytes_set (g' := g') hgPos rfl]; exact hphys_cap'
    have ham_eq := (allocMetaStateSepAt_commitUserAlloc (vg := vg) pl stMid gPos hgPos g' rfl rfl physBudget' slotsBudget').symm
    have hgrps_eq := sepList_set (groupSepAt vg) stMid.groups gPos hgPos g'
    let bufSep : SepProp :=
      if isZero then ptsTo ptr .full (List.replicate req 0#8) else ptsToUninit ptr req
    let R_post : SepProp := regsOwn rb' ∗ StackBelow rb0.sp stackNeed ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗ ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗ allocMetaStateSepAt vg pl stMid physBudget' slotsBudget' ∗
      (groupSepAt vg g' ∗ sepList (groupSepAt vg) (stMid.groups.take gPos ++ stMid.groups.drop (gPos + 1))) ∗ bufSep
    have hghost_upd : (ctx ∗ regsOwn rb' ∗ StackBelow rb0.sp stackNeed ∗
          ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗ groupSepAt vg g' ∗ bufSep ∗ F_enf) ⊢
        |==> ((ghostNatMapAuth γ st''.allocTable ∗
          ghostNatMapFrag γ stMid.nextAllocId .full (Pure.encodeBlockInfo info)) ∗ R_post) := by
      refine Entails.trans (Q := ghostNatMapAuth γ stMid.allocTable ∗ R_post) (by dsimp only [F_enf, R_post]; sep_frame) ?_
      have hins := mmap63_sep_apply_left (ghostNatMap_insert (γ := γ) (Pure.encodeBlockInfo info) hnone'') (bupd_frame_r _ R_post)
      have htbl_eq'' : st''.allocTable =
          (fun k' => if k' = stMid.nextAllocId then some (Pure.encodeBlockInfo info) else stMid.allocTable k') := htbl''
      rw [← htbl_eq''] at hins; exact hins
    refine Entails.trans hghost_upd (bupd_mono ?_)
    refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb'))
    refine pure_sepConj_intro_left hcs' ?_
    have hblk_intro : ghostNatMapFrag γ stMid.nextAllocId .full (Pure.encodeBlockInfo info) ⊢
        MallocngBlockWithId γ stMid.nextAllocId ptr req := by
      unfold MallocngBlockWithId
      refine Entails.trans ?_ (sepExists_intro _ info)
      have hp_blk : ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
          info.ptr = ptr ∧ info.reqSize = req := ⟨hptr_nz, hptr_16, hptr_64, rfl, rfl⟩
      sep_frame
    let heapPre : SepProp := ghostNatMapAuth γ st''.allocTable ∗
      sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗ ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      allocMetaStateSepAt vg pl stMid physBudget' slotsBudget' ∗
      (groupSepAt vg g' ∗ sepList (groupSepAt vg) (stMid.groups.take gPos ++ stMid.groups.drop (gPos + 1)))
    have hheap_eq : heapPre ⊢ mmapOpenHeapSepAt vg γ pl st'' retiredIds physBudget' slotsBudget' := by
      dsimp only [heapPre]; rw [ham_eq, hgrps_eq]; unfold mmapOpenHeapSepAt; sep_frame
    have haid_ge : st.nextAllocId ≤ stMid.nextAllocId := by
      have h0 : st.allocTable stMid.nextAllocId = none := htbl_eq ▸ hnone''
      unfold Pure.MallocngState.allocTable at h0; split at h0
      · cases h0
      · by_cases hlt : stMid.nextAllocId < st.nextAllocId <;> simp [hlt] at h0; omega
    have hstep_out : SlottedOpenIdStepAt vg fastSmall req physBudget slotsBudget st st'' stMid.nextAllocId physBudget' slotsBudget' :=
      ⟨hinv'', hcap'', hpb_le, hsb_le, haid_ge, rfl, sc, gPos, stMid, hgPos, off, rfl, hsc48, hchoice, hok, hextra,
        ⟨Nat.lt_succ_of_le hoff255, hbump⟩, hfit', rfl⟩
    have htrim_out : ∀ {gPos0 idx0 off0 : Nat} (hgPos0 : gPos0 < st''.groups.length)
        (hidx0 : idx0 < (st''.groups[gPos0]'hgPos0).slots.length),
        (st''.groups[gPos0]'hgPos0).slots[idx0]'hidx0 = .userAlloc stMid.nextAllocId req off0 →
        (st''.groups[gPos0]'hgPos0).sc < 48 ∧
        isTrimmedSingleMmapGroup (st''.groups[gPos0]'hgPos0) = isZero := by
      intro gPos0 idx0 off0 hgPos0 hidx0 hsl0
      let hres := commitUserAlloc_slot_isTrimmed (idx := idx) (off := off) hsc48 hgPos hok hgPos0 hidx0 hsl0
      exact ⟨hres.1, hres.2.trans hisZero⟩
    have hpure_post : ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ USER_VA_LIMIT ∧
        ptr.toNat + req ≤ 2 ^ 64 ∧
        SlottedOpenIdStepAt vg fastSmall req physBudget slotsBudget st st'' stMid.nextAllocId physBudget' slotsBudget' ∧
        (∀ {gPos0 idx0 off0 : Nat} (hgPos0 : gPos0 < st''.groups.length)
          (hidx0 : idx0 < (st''.groups[gPos0]'hgPos0).slots.length),
          (st''.groups[gPos0]'hgPos0).slots[idx0]'hidx0 = .userAlloc stMid.nextAllocId req off0 →
          (st''.groups[gPos0]'hgPos0).sc < 48 ∧
          isTrimmedSingleMmapGroup (st''.groups[gPos0]'hgPos0) = isZero) :=
      ⟨hptr_nz, hptr_16, hptr_va, hptr_64, hstep_out, htrim_out⟩
    have hex_post :
        (bufSep ∗ MallocngBlockWithId γ stMid.nextAllocId ptr req ∗
          mmapOpenHeapSepAt vg γ pl st'' retiredIds physBudget' slotsBudget') ⊢
        (mallocImplSlottedOpenIdZeroSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall).post rb0 rb' := by
      dsimp only [mallocImplSlottedOpenIdZeroSpecAt, bufSep]; rw [hx0_rb0, hr0]
      refine Entails.trans ?_ (sepExists_intro _ stMid.nextAllocId)
      refine Entails.trans ?_ (sepExists_intro _ st'')
      refine Entails.trans ?_ (sepExists_intro _ physBudget')
      refine Entails.trans ?_ (sepExists_intro _ slotsBudget')
      refine Entails.trans ?_ (sepExists_intro _ isZero)
      exact pure_sepConj_intro_left hpure_post Entails.rfl
    refine Entails.trans (Q := ghostNatMapFrag γ stMid.nextAllocId .full (Pure.encodeBlockInfo info) ∗
        (heapPre ∗ (regsOwn rb' ∗ StackBelow rb0.sp stackNeed ∗ bufSep)))
      (by dsimp only [R_post, heapPre]; sep_frame) (mmap63_sep_apply_left hblk_intro ?_)
    refine Entails.trans (Q := heapPre ∗ (MallocngBlockWithId γ stMid.nextAllocId ptr req ∗ regsOwn rb' ∗ StackBelow rb0.sp stackNeed ∗ bufSep))
      (by sep_perm) (mmap63_sep_apply_left hheap_eq ?_)
    refine Entails.trans (Q := (bufSep ∗ MallocngBlockWithId γ stMid.nextAllocId ptr req ∗
          mmapOpenHeapSepAt vg γ pl st'' retiredIds physBudget' slotsBudget') ∗
        (regsOwn rb' ∗ StackBelow rb0.sp stackNeed))
      (by sep_perm) (mmap63_sep_apply_left hex_post (by sep_frame))
  by_cases htr : isTrimmedSingleMmapGroup g = true
  · have htr_p : g.sc < 48 ∧ g.lastIdx = 0 ∧ 0 < g.mapPages ∧
        g.mapPages * 4096 - 16 < Pure.sizeClassStride g.sc := by
      simpa [isTrimmedSingleMmapGroup] using htr
    have hidx0 : idx = 0 := by
      change idx ≤ g.lastIdx at hidx_le; omega
    have hlen1 : g.slots.length = 1 := by
      rcases hok with ⟨hinv', hgPos', _, hav_ne, _⟩ | ⟨st₁, mA, gA, mp, hdr, _, hstMid, hgPos_eq⟩
      · cases Subsingleton.elim hgPos' hgPos
        have hf_tr := isTrimmedSingleMmapGroup_false_of_inv hinv' hgPos hav_ne
        rw [htr] at hf_tr; cases hf_tr
      · subst hstMid hgPos_eq
        simp [g, Pure.insertRootMmapGroupState, Pure.mkRootMmapGroup]
    have hstr_mp : g_pop.stride = g_pop.mapPages * 4096 - 16 := by
      change g.stride = g.mapPages * 4096 - 16
      unfold Pure.GroupDesc.stride Pure.groupStride
      simp [htr_p.2.1, htr_p.2.2.1]
    have henf_eq := groupSepPoppedForSlotAt_trimmed_eq_enframe (vg := vg) g htr hlen1
    refine Reaches.mono_pre
      (P' := ctx ∗ regsOwn rb ∗ mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU64 (g_pop.metaAddr + 16#64) .full g_pop.groupAddr ∗
        ptsToU64 (g_pop.metaAddr + 32#64) .full
          (Pure.packMetaFlags g_pop.lastIdx g_pop.freeable g_pop.sc g_pop.mapPages) ∗
        ptsTo (g_pop.groupAddr + 12#64) .full ([0#8, 0#8] ++ leBytes16 0#16) ∗
        ptsTo (g_pop.groupAddr + 16#64) .full (List.replicate (g_pop.mapPages * 4096 - 20) 0#8) ∗
        groupSepEnframeRestAt vg g_pop 0 ∗ F_enf)
      (by
        dsimp only [F_enf, g_pop, g] at henf_eq ⊢
        rw [henf_eq]
        sep_perm) ?_
    refine mallocImpl_enframe_19c_zero_single_mmap_at deps (allocId := stMid.nextAllocId)
      hpl hcode hsc_ro hdeps hsp0 hsp_bnd hf hm_al hm_bnd hga_nz (Or.inl htr_p.1)
      htr_p.2.1 htr_p.2.2.1 hstr_mp hmp52 (by change 0 < g.slots.length; omega)
      hfit0 (by change (g.stride - 4) - req < 2 ^ 31; omega) hva_pure
      hx20 (by change rb.x21 = BitVec.ofNat 64 idx at hx21; rw [hx21, hidx0]) hx22
      (by change rb.x23 = BitVec.ofNat 64 idx at hx23; rw [hx23, hidx0]) hx24 ?_
    intro rb' off _ptr _g' hcs' hr0 hoff255 hfit'
    have hfin := hfinish true htr rb' off hcs' (by simpa [hidx0] using hr0) hoff255 hfit'
    simpa [hidx0] using hfin
  · have htr_f : isTrimmedSingleMmapGroup g = false := Bool.eq_false_iff.mpr htr
    have hg_unfold : groupSepPoppedForSlotAt vg g = groupSepAt vg g_pop := by
      unfold groupSepPoppedForSlotAt groupSepPoppedAt
      simp [htr_f, g_pop]
    refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗ mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗ groupSepAt vg g_pop ∗ F_enf)
      (by dsimp only [F_enf, g_pop, g] at hg_unfold ⊢; rw [hg_unfold]; sep_perm) ?_
    refine mallocImpl_enframe_19c_at deps (allocId := stMid.nextAllocId)
      hpl hcode hsc_ro hdeps hsp0 hsp_bnd hf hm_al hm_bnd hga_nz hlast hmp52 hsc_cases
      hidx_le hidx_len hsl_free hfit0 (by change (g.stride - 4) - req < 2 ^ 31; omega) hva_pure
      hx20 hx21 hx22 hx23 hx24 ?_
    intro rb' off _ptr _g' hcs' hr0 hoff255 hfit'
    exact hfinish false htr_f rb' off hcs' hr0 hoff255 hfit'

structure SlottedEnvAt {vg : VaGranularity} {onExit : ProcessOutcome → Prop} (ctx : SepProp)
    {pl : LinkPlacement} (deps : MallocngCoreDepsIfaceAt vg onExit pl) (auxvPtr : BitVec 64)
    (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8) (rb0 : MachineRegs) (st : Pure.MallocngState)
    (req physBudget slotsBudget stackNeed : Nat) (fastSmall : Bool := false) : Prop where
  hpl : MallocngPlacement pl
  hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte
  h_alloc_slot : ∀ sc req st physBudget slotsBudget,
    AbiCallOk onExit (pl.atomAddr alloc_slotAtom.id) ctx (allocSlotSpecAt vg pl sc req st physBudget slotsBudget fastSmall)
  hsp0 : rb0.sp.toNat % 16 = 0
  hsp_bnd : 896 ≤ stackNeed ∧ stackNeed ≤ rb0.sp.toNat
  hinv : Pure.MallocngStateInv st
  hreq_lo : 1 ≤ req
  hreq_hi : req < Pure.MMAP_THRESHOLD
  hmode_pre :
    if fastSmall then
      ∀ sc, SlottedSizeClassChoice req sc → AllocSlotFastSmallPre sc req st physBudget slotsBudget
    else
      Pure.mallocPhysCost req ≤ physBudget ∧ Pure.mallocSlotsCost req ≤ slotsBudget ∧
        metaShiftGuardAt vg st 25
  hphys_cap : 4096 * st.metaAreas.length +
    (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg
  hx0_rb0 : rb0.x0.toNat = req

theorem step_slotted_slow_2f4_zero_id_at [SepPersistent ctx] {rb : MachineRegs} {sc req : Nat}
    (he : SlottedEnvAt ctx deps auxvPtr pairs randPtr rand16 secureByte rb0 st
      req physBudget slotsBudget stackNeed fastSmall)
    (hf : MallocImplFrame rb0 rb) (hsc48 : sc < 48) (hsc_choice : SlottedSizeClassChoice req sc)
    (hbump : SlottedBumpUsageGuard st req sc)
    (hx19 : rb.x19 = BitVec.ofNat 64 sc) (hx20 : rb.x20 = BitVec.ofNat 64 req)
    (hx24 : rb.x24 = Arm64.Obj.pageOf (pl.symAddr "__malloc_lock"))
    (hx25 : rb.x25 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id)) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x2f4#64)
      (ctx ∗ regsOwn rb ∗ mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
        slottedGhostGlobalsSep γ pl st retiredIds ∗
        allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups)
      (slottedOpenIdZeroRetPostAt vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastSmall) := by
  obtain ⟨hpl, hctx, h_alloc_slot, hsp0, hsp_bnd, hinv, hreq_lo, hreq_hi, hmode_pre, hphys_cap, hx0_rb0⟩ := he
  have hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  have hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  have hdeps : ctx ⊢ deps.Ctx := Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  have hfit_sc : req + 4 ≤ Pure.sizeClassStride sc := by
    have h0 := Pure.sizeToClass_stride_ge hreq_hi
    rcases hsc_choice.to_or with rfl | rfl
    · exact h0
    · exact Nat.le_trans h0 (sizeClassStride_mono (by omega) hsc48)
  have has_mode :
      if fastSmall then AllocSlotFastSmallPre sc req st physBudget slotsBudget
      else Pure.allocSlotPhysNeed sc req ≤ physBudget ∧ Pure.allocSlotSlotsNeed sc ≤ slotsBudget ∧
        metaShiftGuardAt vg st (if sc ≤ 23 then 25 - sc else 1) := by
    cases fastSmall
    · exact ⟨Nat.le_trans (Pure.allocSlotPhysNeed_le_mallocPhysCost hreq_lo hreq_hi hsc48 hsc_choice.to_or) hmode_pre.1,
        Nat.le_trans (Pure.allocSlotSlotsNeed_le_mallocSlotsCost sc req hreq_hi) hmode_pre.2.1,
        metaShiftGuardAt_mono hmode_pre.2.2 (by split <;> omega)⟩
    · exact hmode_pre sc hsc_choice
  have has_ok := h_alloc_slot sc req st physBudget slotsBudget
  have hven_as : pl.veneerAt mallocng_malloc_libc_malloc_implAtom.id 0x2fc = none := hpl.ven_mi_as
  have hstk_need : allocSlotStackNeed sc ≤ stackNeed - 80 := by have := allocSlotStackNeed_le_816 sc; omega
  have hsp'_al : (rb0.sp - 0x50#64).toNat % 16 = 0 := sp_sub80_aligned16 hsp0 (by omega)
  have htr_sc : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 sc))) = BitVec.ofNat 32 sc :=
    (by decide : ∀ j : Fin 48, BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 j.val))) = BitVec.ofNat 32 j.val) ⟨sc, hsc48⟩
  have _has_tail5 : True ∧ Pure.MallocngStateInv st ∧
      (if fastSmall then AllocSlotFastSmallPre sc req st physBudget slotsBudget
       else Pure.allocSlotPhysNeed sc req ≤ physBudget ∧ Pure.allocSlotSlotsNeed sc ≤ slotsBudget ∧
         metaShiftGuardAt vg st (if sc ≤ 23 then 25 - sc else 1)) ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg :=
    ⟨trivial, hinv, has_mode, hphys_cap⟩
  have has_pre : sc < 48 ∧ req < Pure.MMAP_THRESHOLD ∧ req + 4 ≤ Pure.sizeClassStride sc ∧
      BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 sc))) = BitVec.ofNat 32 sc ∧
      True ∧ Pure.MallocngStateInv st ∧
      (if fastSmall then AllocSlotFastSmallPre sc req st physBudget slotsBudget
       else Pure.allocSlotPhysNeed sc req ≤ physBudget ∧ Pure.allocSlotSlotsNeed sc ≤ slotsBudget ∧
         metaShiftGuardAt vg st (if sc ≤ 23 then 25 - sc else 1)) ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg :=
    ⟨hsc48, hreq_hi, hfit_sc, htr_sc, _has_tail5⟩
  have has_fold : (allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups) =
      allocSlotStateSepAt vg pl st physBudget slotsBudget := rfl
  have hamid : alloc_slotAtom.id = alloc_slotAtomId := rfl; rw [hamid] at has_ok
  conv => lhs; rw [mallocImplStackSep_eq_saved, has_fold]; simp only [sepConj_assoc]
  conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb, hx19, hx20, hx24, hx25, hf.sp_eq]
  sym_steps 2; sym_call has_ok
  conv => lhs; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun st' => Reaches.exists_left fun gPos => Reaches.exists_left fun rest =>
    Reaches.exists_left fun physBudget' => Reaches.exists_left fun slotsBudget' => ?_
  refine Reaches.assert_pure (φ := ∃ (hgPos : gPos < st'.groups.length),
      let g := st'.groups[gPos]'hgPos
      Pure.AllocSlotPostOk sc req st' gPos ∧ Pure.AllocSlotMetaMono st st' ∧
      st'.activeRings[sc]? = some (g.groupId :: rest) ∧
      (∀ k, k < sc → st'.activeRings[k]? = st.activeRings[k]?) ∧ st'.allocTable = st.allocTable ∧
      g.availMask ≠ 0#32 ∧ rb_ret.x0 = BitVec.ofNat 64 (Pure.ctz32Pure g.availMask) ∧
      (∀ k, Pure.PoolStructInvWithInFlight st k → Pure.PoolStructInvExceptAt st' gPos k) ∧
      Pure.slottedUserAllocCount st' = Pure.slottedUserAllocCount st ∧
      Pure.mmap63UserAllocCount st' = Pure.mmap63UserAllocCount st ∧
      (∀ gidLo, Pure.slottedUserAllocCountAfter st' gidLo = Pure.slottedUserAllocCountAfter st gidLo) ∧
      st.nextGroupId ≤ st'.nextGroupId ∧ AllocSlotGroupsRel st st' ∧
      (if fastSmall then AllocSlotFastSmallPost sc req st st' gPos physBudget slotsBudget physBudget' slotsBudget'
       else AllocSlotStdPost sc req st st' physBudget slotsBudget physBudget' slotsBudget') ∧
      physBudget' ≤ physBudget ∧ slotsBudget' ≤ slotsBudget ∧
      4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum + physBudget' ≤
        maxHeapPhysInit vg) (by sep_frame) ?_
  rintro ⟨hgPos, hok, _, hring, _, htbl_eq, _, hx0_ret,
    hex1, hex2, hex3, hex4, hex5, hex6, hex7, hpb_le, hsb_le, hphys_cap'⟩
  have hextra : AllocSlotExtraPost fastSmall sc req st st' gPos physBudget slotsBudget physBudget' slotsBudget' :=
    ⟨hex1, hex2, hex3, hex4, hex5, hex6, hex7⟩
  let g := st'.groups[gPos]'hgPos; let idx := Pure.ctz32Pure g.availMask
  have hidx_lt32 : idx < 32 := Pure.ctz32Pure_lt_32 g.availMask
  have hhead_m : activeHeadMetaAddr st' sc = g.metaAddr := activeHeadMetaAddr_of_postOk hok hgPos hring
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  have h0c_al : (pl.atomAddr malloc_contextAtomId + 0x0c#64).toNat % 4 = 0 := by
    rw [← hmca, ctxAddr_off_toNat 12 hpl.ctx_bound (by decide)]; have := hpl.ctx_align; omega
  have h0c_bnd : (pl.atomAddr malloc_contextAtomId + 0x0c#64).toNat + 4 ≤ 2 ^ 64 := by
    rw [← hmca]; exact ctxAddr_off_bound 12 4 hpl.ctx_bound (by decide)
  have hact_al : (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 (8 * sc + 80)).toNat % 8 = 0 := by
    rw [← hmca]; exact ctxAddr_off_align8 (8 * sc + 80) hpl.ctx_align hpl.ctx_bound (by omega) (by omega)
  have hact_bnd : (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 (8 * sc + 80)).toNat + 8 ≤ 2 ^ 64 := by
    rw [← hmca]; exact ctxAddr_off_bound (8 * sc + 80) 8 hpl.ctx_bound (by omega)
  have h80 : (0x50 : Nat) + 8 * sc = 8 * sc + 80 := Nat.add_comm 80 (8 * sc)
  rw [allocMetaStateSep_eq_slotFields (vg := vg) pl st' physBudget' slotsBudget',
    mallocCtxActiveSep_extract (pl.atomAddr malloc_contextAtom.id) st' hsc48, hmca, h80]
  conv => lhs; rw [hx0_ret]
  sym_step; sym_branch htbnz
  · exfalso; rcases (⟨⟨idx, hidx_lt32⟩, rfl⟩ : ∃ j : Fin 32, Pure.ctz32Pure g.availMask = j.val) with ⟨j32, hj32⟩
    rw [hj32] at htbnz; clear hj32; revert j32 htbnz; decide
  · sym_steps 3; rw [add_pageOf_lo12Of, sxtw_lsl3_ofNat_lt48 hsc48]; sym_steps 3
    refine reaches_bind_regs fun rb_19c hrb_19c => ?_
    have hf_19c : MallocImplFrame rb0 rb_19c := by
      rw [hrb_19c]; exact ⟨rfl, hf.x26_eq, hf.x27_eq, hf.x28_eq, hcs.d8_eq.trans hf.d8_eq, hcs.d9_eq.trans hf.d9_eq,
        hcs.d10_eq.trans hf.d10_eq, hcs.d11_eq.trans hf.d11_eq, hcs.d12_eq.trans hf.d12_eq,
        hcs.d13_eq.trans hf.d13_eq, hcs.d14_eq.trans hf.d14_eq, hcs.d15_eq.trans hf.d15_eq⟩
    have hx21_19c : rb_19c.x21 = BitVec.ofNat 64 idx := by
      rw [hrb_19c]; dsimp only [idx]
      rcases (⟨⟨idx, hidx_lt32⟩, rfl⟩ : ∃ j : Fin 32, Pure.ctz32Pure g.availMask = j.val) with ⟨j32, hj32⟩
      rw [hj32]; clear hj32; revert j32; decide
    have hx23_19c : rb_19c.x23 = BitVec.ofNat 64 idx := by
      rw [hrb_19c]; dsimp only [idx]
      rcases (⟨⟨idx, hidx_lt32⟩, rfl⟩ : ∃ j : Fin 32, Pure.ctz32Pure g.availMask = j.val) with ⟨j32, hj32⟩
      rw [hj32]; clear hj32; revert j32; decide
    have hgo := step_slotted_join_19c_zero_id_at deps (γ := γ) (retiredIds := retiredIds) (fastSmall := fastSmall)
      hpl hcode hsc_ro hdeps hsp0 ⟨by omega, hsp_bnd.2⟩ hf_19c hsc48 hsc_choice hbump hreq_hi hgPos hok hextra
      htbl_eq hpb_le hsb_le hphys_cap' hx0_rb0 (by rw [hrb_19c]) hx21_19c (by rw [hrb_19c, hhead_m]) hx23_19c (by rw [hrb_19c])
    refine Reaches.mono_pre ?_ hgo; rw [mallocImplStackSep_eq_saved]; sep_frame
    rw [allocMetaStateSep_eq_slotFields (vg := vg), mallocCtxActiveSep_extract _ st' hsc48, hmca, h80]; sep_frame

theorem step_slotted_slow_2f4_id_at [SepPersistent ctx] {rb : MachineRegs} {sc req : Nat}
    (he : SlottedEnvAt ctx deps auxvPtr pairs randPtr rand16 secureByte rb0 st
      req physBudget slotsBudget stackNeed fastSmall)
    (hf : MallocImplFrame rb0 rb) (hsc48 : sc < 48) (hsc_choice : SlottedSizeClassChoice req sc)
    (hbump : SlottedBumpUsageGuard st req sc)
    (hx19 : rb.x19 = BitVec.ofNat 64 sc) (hx20 : rb.x20 = BitVec.ofNat 64 req)
    (hx24 : rb.x24 = Arm64.Obj.pageOf (pl.symAddr "__malloc_lock"))
    (hx25 : rb.x25 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id)) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x2f4#64)
      (ctx ∗ regsOwn rb ∗ mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
        slottedGhostGlobalsSep γ pl st retiredIds ∗
        allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups)
      (slottedOpenIdRetPostAt vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastSmall) :=
  Reaches.bupd_post
    (Reaches.mono_post
      (slottedOpenIdZeroRetPostAt_to_id vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastSmall)
      (step_slotted_slow_2f4_zero_id_at deps he hf hsc48 hsc_choice hbump hx19 hx20 hx24 hx25))

theorem step_slotted_slow_2f4_at [SepPersistent ctx] {rb : MachineRegs} {sc req : Nat}
    (he : SlottedEnvAt ctx deps auxvPtr pairs randPtr rand16 secureByte rb0 st
      req physBudget slotsBudget stackNeed fastSmall)
    (hf : MallocImplFrame rb0 rb) (hsc48 : sc < 48) (hsc_choice : SlottedSizeClassChoice req sc)
    (hbump : SlottedBumpUsageGuard st req sc)
    (hx19 : rb.x19 = BitVec.ofNat 64 sc) (hx20 : rb.x20 = BitVec.ofNat 64 req)
    (hx24 : rb.x24 = Arm64.Obj.pageOf (pl.symAddr "__malloc_lock"))
    (hx25 : rb.x25 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id)) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x2f4#64)
      (ctx ∗ regsOwn rb ∗ mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
        slottedGhostGlobalsSep γ pl st retiredIds ∗
        allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups)
      (slottedOpenRetPostAt vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastSmall) :=
  Reaches.mono_post
    (slottedOpenIdRetPostAt_to_open vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastSmall)
    (step_slotted_slow_2f4_id_at deps he hf hsc48 hsc_choice hbump hx19 hx20 hx24 hx25)

private theorem step_fast_pop_164_to_19c [SepPersistent ctx]
    {F : SepProp} {rb : MachineRegs} {mAddr : BitVec 64} {availMask brkInh : BitVec 32}
    {req k dIdx : Nat} {bOut : BitVec 8} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (_hm24_al : (mAddr + 24#64).toNat % 4 = 0) (_hm24_bnd : (mAddr + 24#64).toNat + 4 ≤ 2 ^ 64)
    (_h0c_al : (pl.atomAddr malloc_contextAtomId + 0x0c#64).toNat % 4 = 0)
    (_h0c_bnd : (pl.atomAddr malloc_contextAtomId + 0x0c#64).toNat + 4 ≤ 2 ^ 64)
    (hmask_ne : availMask ≠ 0#32) (hk32 : k < 32) (_hd32 : dIdx < 32)
    (hk_eq : Pure.ctz32Pure availMask = k) (hdIdx : Pure.ctz32DebruijnIdx availMask = dIdx)
    (hbOut_k : bOut.toNat = k) (hf : MallocImplFrame rb0 rb)
    (hx1 : rb.x1 = BitVec.zeroExtend 64 availMask) (hx2 : rb.x2 = BitVec.zeroExtend 64 (1#32 <<< k))
    (hx20 : rb.x20 = BitVec.ofNat 64 req) (hx22 : rb.x22 = mAddr)
    (hx24 : rb.x24 = Arm64.Obj.pageOf (pl.symAddr "__malloc_lock"))
    (hx25 : rb.x25 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId))
    (hcont : ∀ rb' : MachineRegs, MallocImplFrame rb0 rb' →
      rb'.x19 = BitVec.zeroExtend 64 brkInh → rb'.x20 = BitVec.ofNat 64 req →
      rb'.x21 = BitVec.ofNat 64 k → rb'.x22 = mAddr → rb'.x23 = BitVec.ofNat 64 k →
      rb'.x24 = Arm64.Obj.pageOf (pl.symAddr "__malloc_lock") →
      Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x19c#64)
        (ctx ∗ regsOwn rb' ∗ ptsToU32 (mAddr + 24#64) .full (Pure.popLowestBit32 availMask) ∗
          ptsToU32 (pl.atomAddr malloc_contextAtomId + 0x0c#64) .full brkInh ∗ F) post) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x164#64)
      (ctx ∗ regsOwn rb ∗ ptsToU32 (mAddr + 24#64) .full availMask ∗
        ptsToU32 (pl.atomAddr malloc_contextAtomId + 0x0c#64) .full brkInh ∗
        ptsToU8 (pl.atomAddr debruijn32_4681AtomId + BitVec.ofNat 64 dIdx) .discarded bOut ∗ F) post := by
  conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb, hx1, hx2, hx20, hx22, hx24, hx25]
  sym_steps 9; rw [add_pageOf_lo12Of]; sym_steps 2
  refine reaches_bind_regs fun rb1 hrb1 => ?_
  have hf1 : MallocImplFrame rb0 rb1 := by
    rw [hrb1]; exact ⟨hf.sp_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq,
      hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq, hf.d12_eq, hf.d13_eq, hf.d14_eq, hf.d15_eq⟩
  have hx19_1 : rb1.x19 = BitVec.zeroExtend 64 brkInh := by rw [hrb1]
  have hx20_1 : rb1.x20 = BitVec.ofNat 64 req := by rw [hrb1]
  have hx22_1 : rb1.x22 = mAddr := by rw [hrb1]
  have hx24_1 : rb1.x24 = Arm64.Obj.pageOf (pl.symAddr "__malloc_lock") := by rw [hrb1]
  have hx3_1 : rb1.x3 = pl.atomAddr debruijn32_4681AtomId := by rw [hrb1]
  have hx0_1 : BitVec.zeroExtend 64 (BitVec.truncate 32 rb1.x0) = BitVec.ofNat 64 dIdx := by
    have hubfm : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
    have hc0 : BitVec.setWidth 32 0#64 = 0#32 := rfl
    have hze32 : ∀ u : BitVec 32, BitVec.setWidth 64 u = BitVec.ofNat 64 u.toNat := fun u => by
      have := u.isLt; apply BitVec.eq_of_toNat_eq; simp
    have hsw_and : ∀ a b : BitVec 32, BitVec.setWidth 32 (BitVec.setWidth 64 a &&& BitVec.setWidth 64 b) = a &&& b :=
      fun a b => by ext i hi; simp
    have hsw_shr : ∀ x : BitVec 32, BitVec.setWidth 32 (BitVec.setWidth 64 x >>> 27) = x >>> 27 := fun x => by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide : 2 ^ 32 < 2 ^ 64)),
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)]
    have hsw_ze : ∀ x : BitVec 32, BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := fun x => by ext i hi; simp
    have h1_ne : (1#32 <<< k) ≠ 0#32 := fun hz => by have := congrArg (fun x => x.getLsbD k) hz; simp [hk32] at this
    have hpow_lsb := (Pure.lsb_eq_shiftLeft_ctz32 h1_ne).1; rw [Pure.ctz32Pure_pow2 hk32] at hpow_lsb
    have hlsb_g := (Pure.lsb_eq_shiftLeft_ctz32 hmask_ne).1; rw [hk_eq] at hlsb_g
    rw [hrb1, ← hdIdx]; dsimp only [Pure.ctz32DebruijnIdx, BitVec.truncate, BitVec.zeroExtend]
    simp only [hubfm, ↓reduceIte, debruijn_const32_slotted, hc0, BitVec.zero_add, hsw_and, hsw_shr, hsw_ze]
    rw [hpow_lsb, ← hlsb_g]; exact hze32 _
  rw [← hx0_1]; conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb1, hx3_1, hx19_1, hx20_1, hx22_1, hx24_1]
  sym_steps 2; refine reaches_bind_regs fun rb' hrb' => ?_
  have hpop_eq : availMask - (1#32 <<< k) = Pure.popLowestBit32 availMask := by
    have hlsb_g := (Pure.lsb_eq_shiftLeft_ctz32 hmask_ne).1; rw [hk_eq] at hlsb_g
    rw [← hlsb_g, ← Pure.popLowestBit32_eq_sub]
  have hx23' : rb'.x23 = BitVec.ofNat 64 k := by
    rw [hrb']; apply BitVec.eq_of_toNat_eq; simp [hbOut_k, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  have hx21' : rb'.x21 = BitVec.ofNat 64 k := by
    rw [hrb']; apply BitVec.eq_of_toNat_eq; simp [hbOut_k, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  rw [hpop_eq]; refine Reaches.mono_pre
    (Entails.trans (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb') (sepConj_elim_right _ _))) (by sep_frame))
    (hcont rb' (by rw [hrb']; exact ⟨hf1.sp_eq, hf1.x26_eq, hf1.x27_eq, hf1.x28_eq,
      hf1.d8_eq, hf1.d9_eq, hf1.d10_eq, hf1.d11_eq, hf1.d12_eq, hf1.d13_eq, hf1.d14_eq, hf1.d15_eq⟩)
      (by rw [hrb']) (by rw [hrb']) hx21' (by rw [hrb']) hx23' (by rw [hrb']))

theorem step_slotted_at_150_zero_id_at [SepPersistent ctx] {rb : MachineRegs} {sc req : Nat}
    (he : SlottedEnvAt ctx deps auxvPtr pairs randPtr rand16 secureByte rb0 st
      req physBudget slotsBudget stackNeed fastSmall)
    (hf : MallocImplFrame rb0 rb) (hsc48 : sc < 48) (hsc_choice : SlottedSizeClassChoice req sc)
    (hbump : SlottedBumpUsageGuard st req sc)
    (hx19 : rb.x19 = BitVec.ofNat 64 sc) (hx20 : rb.x20 = BitVec.ofNat 64 req)
    (hx22 : rb.x22 = activeHeadMetaAddr st sc)
    (hx24 : rb.x24 = Arm64.Obj.pageOf (pl.symAddr "__malloc_lock"))
    (hx25 : rb.x25 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id)) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x150#64)
      (ctx ∗ regsOwn rb ∗ mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
        slottedGhostGlobalsSep γ pl st retiredIds ∗
        allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups)
      (slottedOpenIdZeroRetPostAt vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastSmall) := by
  have ⟨hpl, hctx, _, hsp0, hsp_bnd, hinv, _, hreq_hi, _, hphys_cap, hx0_rb0⟩ := he
  have hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  have hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  have hdeps : ctx ⊢ deps.Ctx := Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  rcases activeHead_of_inv hinv hsc48 with hzero | ⟨gPos, hgPos, hhead, hg_sc, hmnz, hm_al, hm_bnd⟩
  · conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb, hx19, hx20, hx22, hzero, hx24, hx25]
    sym_step; refine reaches_bind_regs fun rb_2f4 hrb_2f4 => Reaches.mono_pre Entails.rfl
      (step_slotted_slow_2f4_zero_id_at deps he (by rw [hrb_2f4]; exact ⟨hf.sp_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq,
        hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq, hf.d12_eq, hf.d13_eq, hf.d14_eq, hf.d15_eq⟩)
        hsc48 hsc_choice hbump (by rw [hrb_2f4]) (by rw [hrb_2f4]) (by rw [hrb_2f4]) (by rw [hrb_2f4]))
  · let g := st.groups[gPos]'hgPos; have hlim64 : USER_VA_LIMIT < 2 ^ 64 := by decide
    have hm24_al : (g.metaAddr + 24#64).toNat % 4 = 0 := by
      dsimp only [g] at *; rw [BitVec.toNat_add]; change (st.groups[gPos].metaAddr.toNat + 24) % 2 ^ 64 % 4 = 0
      rw [Nat.mod_eq_of_lt (by omega : st.groups[gPos].metaAddr.toNat + 24 < 2 ^ 64)]; omega
    have hm24_bnd : (g.metaAddr + 24#64).toNat + 4 ≤ 2 ^ 64 := by
      dsimp only [g] at *; rw [BitVec.toNat_add]; change (st.groups[gPos].metaAddr.toNat + 24) % 2 ^ 64 + 4 ≤ 2 ^ 64
      rw [Nat.mod_eq_of_lt (by omega : st.groups[gPos].metaAddr.toNat + 24 < 2 ^ 64)]; omega
    rw [sepList_extract (groupSepAt vg) st.groups gPos hgPos, groupSepAt_eq_avail (vg := vg) g]
    conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb, hx19, hx20, hx22, hhead, hx24, hx25]
    sym_branch hcbz
    · exfalso; apply hmnz; simpa using hcbz
    · sym_steps 3; sym_branch hbeq
      · refine reaches_bind_regs fun rb_2f4 hrb_2f4 => Reaches.mono_pre
          (by rw [sepList_extract (groupSepAt vg) st.groups gPos hgPos, groupSepAt_eq_avail (vg := vg) g]; sep_frame)
          (step_slotted_slow_2f4_zero_id_at deps (γ := γ) (retiredIds := retiredIds) (rb := rb_2f4) he
            (by rw [hrb_2f4]; exact ⟨hf.sp_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq, hf.d8_eq, hf.d9_eq,
              hf.d10_eq, hf.d11_eq, hf.d12_eq, hf.d13_eq, hf.d14_eq, hf.d15_eq⟩)
            hsc48 hsc_choice hbump (by rw [hrb_2f4]) (by rw [hrb_2f4]) (by rw [hrb_2f4]) (by rw [hrb_2f4]))
      · refine reaches_bind_regs fun rb_164 hrb_164 => ?_
        have hmask_ne : g.availMask ≠ 0#32 := by intro hz; rw [hz] at hbeq; revert hbeq; decide
        let k := Pure.ctz32Pure g.availMask; have hk32 : k < 32 := Pure.ctz32Pure_lt_32 g.availMask
        let dIdx := Pure.ctz32DebruijnIdx g.availMask; have hd32 : dIdx < 32 := Pure.ctz32DebruijnIdx_lt_32 g.availMask
        generalize hbOut : Pure.debruijn32Bytes.getD dIdx 0#8 = bOut
        have hdeb_id : debruijn32_4681Atom.id = debruijn32_4681AtomId := rfl
        have hdeb_u8 : ctx ⊢ ptsToU8 (pl.atomAddr debruijn32_4681AtomId + BitVec.ofNat 64 dIdx) .discarded bOut := by
          rw [← hdeb_id, ← hbOut]; exact Entails.trans hctx (Entails.trans (by unfold MallocngCoreCodeRodataCtx; sep_frame)
            (roData_debruijn4681_u8 hd32))
        have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
        have h0c_al : (pl.atomAddr malloc_contextAtomId + 0x0c#64).toNat % 4 = 0 := by
          rw [← hmca, ctxAddr_off_toNat 12 hpl.ctx_bound (by decide)]; have := hpl.ctx_align; omega
        have h0c_bnd : (pl.atomAddr malloc_contextAtomId + 0x0c#64).toNat + 4 ≤ 2 ^ 64 := by
          rw [← hmca]; exact ctxAddr_off_bound 12 4 hpl.ctx_bound (by decide)
        have hx2_164 : rb_164.x2 = BitVec.zeroExtend 64 (1#32 <<< k) := by
          have htr : ∀ a b : BitVec 32, BitVec.setWidth 32 (BitVec.setWidth 64 a &&& BitVec.setWidth 64 b) = a &&& b :=
            fun a b => by ext i hi; simp
          rw [hrb_164]; dsimp only [BitVec.truncate, BitVec.zeroExtend, k]
          rw [htr, show BitVec.setWidth 32 0#64 = 0#32 from rfl, (Pure.lsb_eq_shiftLeft_ctz32 hmask_ne).1]
        have hf_164 : MallocImplFrame rb0 rb_164 := by
          rw [hrb_164]; exact ⟨hf.sp_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq,
            hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq, hf.d12_eq, hf.d13_eq, hf.d14_eq, hf.d15_eq⟩
        let ctxA := pl.atomAddr malloc_contextAtomId
        let F_pop : SepProp := mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
          slottedGhostGlobalsSep γ pl st retiredIds ∗ mallocCtxHeadSep ctxA st ∗ mallocCtxMidSep ctxA st ∗
          mallocCtxActiveSep ctxA st ∗ mallocCtxUsageSep ctxA st ∗ mallocCtxUnmapSep ctxA st ∗
          mallocCtxBouncesSep ctxA st ∗ ptsTo (ctxA + 0x390#64) .full [st.seq] ∗
          mallocCtxTailSepAt vg ctxA st physBudget slotsBudget ∗
          groupSepRestAt vg g ∗ sepList (groupSepAt vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1))
        apply Reaches.dupl_pers; refine Reaches.mono_pre (Entails.trans (sepConj_mono_left _ hdeb_u8) ?_)
          (step_fast_pop_164_to_19c (F := F_pop) (brkInh := BitVec.ofNat 32 st.mmapCounter) (bOut := bOut)
            hcode hm24_al hm24_bnd h0c_al h0c_bnd hmask_ne hk32 hd32 rfl rfl
            (by rw [← hbOut]; rfl) hf_164 (by rw [hrb_164]) hx2_164 (by rw [hrb_164])
            (by rw [hrb_164]) (by rw [hrb_164]) (by rw [hrb_164, hmca]) ?_)
        · dsimp only [F_pop, ctxA]; rw [allocMetaStateSep_eq_slotFields (vg := vg) pl st physBudget slotsBudget, hmca]
          exact Entails.of_eq (by ac_rfl)
        · intro rb_19c hf_19c _hx19_19c hx20_19c hx21_19c hx22_19c hx23_19c hx24_19c
          have hfit_sc : req + 4 ≤ Pure.sizeClassStride sc :=
            have h0 := Pure.sizeToClass_stride_ge hreq_hi
            hsc_choice.to_or.elim (fun h => h ▸ h0) (fun h => h ▸ Nat.le_trans h0 (sizeClassStride_mono (by omega) (h ▸ hsc48)))
          have hstr_ge := (inv_groups_wf hinv g (List.getElem_mem hgPos)).2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hg_sc ▸ hsc48) (Or.inl hmask_ne)
          have hok_st : Pure.AllocSlotPostOk sc req st gPos :=
            Pure.AllocSlotPostOk.of_inv hinv hgPos hg_sc hmask_ne (by dsimp only [g] at hstr_ge; rw [hg_sc] at hstr_ge; omega)
          have hextra_refl : AllocSlotExtraPost fastSmall sc req st st gPos physBudget slotsBudget physBudget slotsBudget :=
            AllocSlotExtraPost_refl fastSmall sc req st gPos physBudget slotsBudget
          have hgo := step_slotted_join_19c_zero_id_at deps (γ := γ) (stMid := st) (retiredIds := retiredIds) (fastSmall := fastSmall)
            (physBudget := physBudget) (slotsBudget := slotsBudget) (physBudget' := physBudget) (slotsBudget' := slotsBudget)
            hpl hcode hsc_ro hdeps hsp0 ⟨by omega, hsp_bnd.2⟩ hf_19c hsc48 hsc_choice hbump hreq_hi hgPos hok_st hextra_refl
            rfl (Nat.le_refl _) (Nat.le_refl _) hphys_cap hx0_rb0 hx20_19c hx21_19c hx22_19c hx23_19c hx24_19c
          refine Reaches.mono_pre ?_ hgo; dsimp only [F_pop, ctxA, g] at *
          have hnt_g : isTrimmedSingleMmapGroup (st.groups[gPos]'hgPos) = false :=
            isTrimmedSingleMmapGroup_false_of_inv hinv hgPos hmask_ne
          rw [allocSlotGroupsPostSepAt_eq_extract_popped vg st hgPos,
            show groupSepPoppedForSlotAt vg (st.groups[gPos]'hgPos) =
              groupSepAt vg { (st.groups[gPos]'hgPos) with
                availMask := Pure.popLowestBit32 (st.groups[gPos]'hgPos).availMask } by
              unfold groupSepPoppedForSlotAt groupSepPoppedAt; simp [hnt_g],
            allocMetaStateSep_eq_slotFields (vg := vg), hmca]
          generalize st.groups[gPos]'hgPos = g0; cases g0
          rw [groupSepAt_eq_avail (vg := vg), groupSepRestAt_with_availMask (vg := vg)]
          exact Entails.of_eq (by ac_rfl)

theorem step_slotted_at_150_id_at [SepPersistent ctx] {rb : MachineRegs} {sc req : Nat}
    (he : SlottedEnvAt ctx deps auxvPtr pairs randPtr rand16 secureByte rb0 st
      req physBudget slotsBudget stackNeed fastSmall)
    (hf : MallocImplFrame rb0 rb) (hsc48 : sc < 48) (hsc_choice : SlottedSizeClassChoice req sc)
    (hbump : SlottedBumpUsageGuard st req sc)
    (hx19 : rb.x19 = BitVec.ofNat 64 sc) (hx20 : rb.x20 = BitVec.ofNat 64 req)
    (hx22 : rb.x22 = activeHeadMetaAddr st sc)
    (hx24 : rb.x24 = Arm64.Obj.pageOf (pl.symAddr "__malloc_lock"))
    (hx25 : rb.x25 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id)) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x150#64)
      (ctx ∗ regsOwn rb ∗ mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
        slottedGhostGlobalsSep γ pl st retiredIds ∗
        allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups)
      (slottedOpenIdRetPostAt vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastSmall) :=
  Reaches.bupd_post
    (Reaches.mono_post
      (slottedOpenIdZeroRetPostAt_to_id vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastSmall)
      (step_slotted_at_150_zero_id_at deps he hf hsc48 hsc_choice hbump hx19 hx20 hx22 hx24 hx25))

theorem step_slotted_at_150_at [SepPersistent ctx] {rb : MachineRegs} {sc req : Nat}
    (he : SlottedEnvAt ctx deps auxvPtr pairs randPtr rand16 secureByte rb0 st
      req physBudget slotsBudget stackNeed fastSmall)
    (hf : MallocImplFrame rb0 rb) (hsc48 : sc < 48) (hsc_choice : SlottedSizeClassChoice req sc)
    (hbump : SlottedBumpUsageGuard st req sc)
    (hx19 : rb.x19 = BitVec.ofNat 64 sc) (hx20 : rb.x20 = BitVec.ofNat 64 req)
    (hx22 : rb.x22 = activeHeadMetaAddr st sc)
    (hx24 : rb.x24 = Arm64.Obj.pageOf (pl.symAddr "__malloc_lock"))
    (hx25 : rb.x25 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id)) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x150#64)
      (ctx ∗ regsOwn rb ∗ mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
        slottedGhostGlobalsSep γ pl st retiredIds ∗
        allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups)
      (slottedOpenRetPostAt vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastSmall) :=
  Reaches.mono_post
    (slottedOpenIdRetPostAt_to_open vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastSmall)
    (step_slotted_at_150_id_at deps he hf hsc48 hsc_choice hbump hx19 hx20 hx22 hx24 hx25)

end Slotted

abbrev SlottedEnv {onExit : ProcessOutcome → Prop} (ctx : SepProp)
    {pl : LinkPlacement} (deps : MallocngDepsIface onExit pl) (auxvPtr : BitVec 64)
    (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8) (rb0 : MachineRegs) (st : Pure.MallocngState)
    (req physBudget slotsBudget stackNeed : Nat) (fastSmall : Bool := false) : Prop :=
  SlottedEnvAt ctx deps.toAtGib64.toCore auxvPtr pairs randPtr rand16 secureByte rb0 st
    req physBudget slotsBudget stackNeed fastSmall

theorem step_slotted_slow_2f4 {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    {γ : GName} {rb0 rb : MachineRegs} {st : Pure.MallocngState}
    {physBudget slotsBudget stackNeed : Nat} {retiredIds : List Nat} {fastSmall : Bool} {sc req : Nat}
    (he : SlottedEnv ctx deps auxvPtr pairs randPtr rand16 secureByte rb0 st req physBudget slotsBudget stackNeed fastSmall)
    (hf : MallocImplFrame rb0 rb) (hsc48 : sc < 48) (hsc_choice : SlottedSizeClassChoice req sc)
    (hbump : SlottedBumpUsageGuard st req sc)
    (hx19 : rb.x19 = BitVec.ofNat 64 sc) (hx20 : rb.x20 = BitVec.ofNat 64 req)
    (hx24 : rb.x24 = Arm64.Obj.pageOf (pl.symAddr "__malloc_lock"))
    (hx25 : rb.x25 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id)) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x2f4#64)
      (ctx ∗ regsOwn rb ∗ mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
        slottedGhostGlobalsSep γ pl st retiredIds ∗
        allocMetaStateSep pl st physBudget slotsBudget ∗ sepList groupSep st.groups)
      (slottedOpenRetPost γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastSmall) := by
  simpa [slottedOpenRetPostAt_gib64, allocMetaStateSepAt_gib64, groupSepAt_gib64] using
    step_slotted_slow_2f4_at deps.toAtGib64.toCore (γ := γ) (retiredIds := retiredIds) (fastSmall := fastSmall)
      he hf hsc48 hsc_choice hbump hx19 hx20 hx24 hx25

theorem step_slotted_at_150 {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    {γ : GName} {rb0 rb : MachineRegs} {st : Pure.MallocngState}
    {physBudget slotsBudget stackNeed : Nat} {retiredIds : List Nat} {fastSmall : Bool} {sc req : Nat}
    (he : SlottedEnv ctx deps auxvPtr pairs randPtr rand16 secureByte rb0 st req physBudget slotsBudget stackNeed fastSmall)
    (hf : MallocImplFrame rb0 rb) (hsc48 : sc < 48) (hsc_choice : SlottedSizeClassChoice req sc)
    (hbump : SlottedBumpUsageGuard st req sc)
    (hx19 : rb.x19 = BitVec.ofNat 64 sc) (hx20 : rb.x20 = BitVec.ofNat 64 req)
    (hx22 : rb.x22 = activeHeadMetaAddr st sc)
    (hx24 : rb.x24 = Arm64.Obj.pageOf (pl.symAddr "__malloc_lock"))
    (hx25 : rb.x25 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id)) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x150#64)
      (ctx ∗ regsOwn rb ∗ mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
        slottedGhostGlobalsSep γ pl st retiredIds ∗
        allocMetaStateSep pl st physBudget slotsBudget ∗ sepList groupSep st.groups)
      (slottedOpenRetPost γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastSmall) := by
  simpa [slottedOpenRetPostAt_gib64, allocMetaStateSepAt_gib64, groupSepAt_gib64] using
    step_slotted_at_150_at deps.toAtGib64.toCore (γ := γ) (retiredIds := retiredIds) (fastSmall := fastSmall)
      he hf hsc48 hsc_choice hbump hx19 hx20 hx22 hx24 hx25

end VerifiedLibraries.Mallocng

end
