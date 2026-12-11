/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.AllocSlotDequeue

/-!
# Shared Ring-Link & Group-Extraction Helpers (`AllocSlotRingBase`)

Provides reusable separation-logic and circular-ring helpers shared across `AllocSlotRing`,
`AllocSlotActivate`, and `AllocSlotNew*`:
- `mallocCtxNonActiveSep`: `@[irreducible]` wrapper for `allocMetaStateSep` excluding `active[sc]`.
- `groupSepLinksRest`: `@[irreducible]` wrapper for `groupSep` excluding `prevMeta`, `nextMeta`, `freedMask`.
- `sepList_extract_gid`: unique-`groupId` extraction from `sepList groupSep st.groups`.
- `activeHeadMetaAddr_of_head` / `activeHeadMetaAddr_of_nil`, `metaAddr_props_of_inv`, and
  `dequeueGroupMap` algebra.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. Opaque `active`-Field & Ring-Link `groupSep` Wrappers -/

def mallocCtxNonActiveSepAt (vg : VaGranularity) (ctxAddr : BitVec 64)
    (st : Pure.MallocngState) (sc physBudget slotsBudget : Nat) : SepProp :=
  mallocCtxHeadSep ctxAddr st ∗
  ptsToU32 (ctxAddr + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗
  mallocCtxMidSep ctxAddr st ∗
  mallocCtxActiveRestSep ctxAddr st sc ∗
  mallocCtxUsageSep ctxAddr st ∗
  mallocCtxUnmapSep ctxAddr st ∗
  mallocCtxBouncesSep ctxAddr st ∗
  ptsTo (ctxAddr + 0x390#64) .full [st.seq] ∗
  mallocCtxTailSepAt vg ctxAddr st physBudget slotsBudget

abbrev mallocCtxNonActiveSep (ctxAddr : BitVec 64) (st : Pure.MallocngState)
    (sc physBudget slotsBudget : Nat) : SepProp :=
  mallocCtxNonActiveSepAt .gib64 ctxAddr st sc physBudget slotsBudget

theorem allocMetaStateSepAt_eq_active_split {vg : VaGranularity}
    (pl : LinkPlacement) (st : Pure.MallocngState)
    {sc : Nat} (hsc : sc < 48) (physBudget slotsBudget : Nat) :
    let ctxAddr := pl.atomAddr malloc_contextAtomId
    allocMetaStateSepAt vg pl st physBudget slotsBudget =
      (ptsToU64 (ctxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)) .full (activeHeadMetaAddr st sc) ∗
        mallocCtxNonActiveSepAt vg ctxAddr st sc physBudget slotsBudget) := by
  intro ctxAddr
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  rw [allocMetaStateSep_eq_slotFields]
  dsimp only [ctxAddr, mallocCtxNonActiveSepAt]
  rw [hmca, mallocCtxActiveSep_extract ctxAddr st hsc]
  sep_perm

theorem allocMetaStateSep_eq_active_split
    (pl : LinkPlacement) (st : Pure.MallocngState)
    {sc : Nat} (hsc : sc < 48) (physBudget slotsBudget : Nat) :
    let ctxAddr := pl.atomAddr malloc_contextAtomId
    allocMetaStateSep pl st physBudget slotsBudget =
      (ptsToU64 (ctxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)) .full (activeHeadMetaAddr st sc) ∗
        mallocCtxNonActiveSep ctxAddr st sc physBudget slotsBudget) := by
  simpa [allocMetaStateSepAt_gib64] using
    allocMetaStateSepAt_eq_active_split (vg := .gib64) pl st hsc physBudget slotsBudget

theorem mallocCtxNonActiveSepAt_congr_ring {vg : VaGranularity} (ctxAddr : BitVec 64)
    {st st' : Pure.MallocngState} {sc : Nat} (physBudget slotsBudget : Nat)
    (hsecret : st'.secret = st.secret) (hinit : st'.initDone = st.initDone)
    (hmc : st'.mmapCounter = st.mmapCounter)
    (h1 : st'.availMeta = st.availMeta) (h2 : st'.availMetaCount = st.availMetaCount)
    (h3 : st'.availMetaAreas = st.availMetaAreas) (h4 : st'.metaAllocShift = st.metaAllocShift)
    (h5 : st'.metaAreaHead = st.metaAreaHead) (h6 : st'.metaAreaTail = st.metaAreaTail)
    (h7 : st'.availMetaAreaBrk = st.availMetaAreaBrk) (h8 : st'.ctxBrk = st.ctxBrk)
    (husg : st'.usageByClass = st.usageByClass) (hunm : st'.unmapSeq = st.unmapSeq)
    (hbnc : st'.bounces = st.bounces) (hseq : st'.seq = st.seq)
    (hbcur : st'.brkCur = st.brkCur) (hbstart : st'.brkStart = st.brkStart)
    (hmas : st'.metaAreas = st.metaAreas) (hfmr : st'.freeMetaRing = st.freeMetaRing)
    (hrest_act : ∀ i, i ≠ sc → activeHeadMetaAddr st' i = activeHeadMetaAddr st i) :
    mallocCtxNonActiveSepAt vg ctxAddr st' sc physBudget slotsBudget =
      mallocCtxNonActiveSepAt vg ctxAddr st sc physBudget slotsBudget := by
  unfold mallocCtxNonActiveSepAt
  rw [mallocCtxHeadSep_congr (st := st) (st' := st') ctxAddr hsecret hinit, hmc,
    mallocCtxMidSep_congr (st := st) (st' := st') ctxAddr hfmr h1 h2 h3 h4 h5 h6 h7,
    mallocCtxActiveRestSep_congr (st := st) (st' := st') ctxAddr hrest_act,
    mallocCtxUsageSep_congr (st := st) (st' := st') ctxAddr husg,
    mallocCtxUnmapSep_congr (st := st) (st' := st') ctxAddr hunm,
    mallocCtxBouncesSep_congr (st := st) (st' := st') ctxAddr hbnc, hseq,
    mallocCtxTailSep_congr (st := st) (st' := st') ctxAddr hsecret hfmr h3 h7 h8 hbstart hbcur hmas]

theorem mallocCtxNonActiveSep_congr_ring (ctxAddr : BitVec 64)
    {st st' : Pure.MallocngState} {sc : Nat} (physBudget slotsBudget : Nat)
    (hsecret : st'.secret = st.secret) (hinit : st'.initDone = st.initDone)
    (hmc : st'.mmapCounter = st.mmapCounter)
    (h1 : st'.availMeta = st.availMeta) (h2 : st'.availMetaCount = st.availMetaCount)
    (h3 : st'.availMetaAreas = st.availMetaAreas) (h4 : st'.metaAllocShift = st.metaAllocShift)
    (h5 : st'.metaAreaHead = st.metaAreaHead) (h6 : st'.metaAreaTail = st.metaAreaTail)
    (h7 : st'.availMetaAreaBrk = st.availMetaAreaBrk) (h8 : st'.ctxBrk = st.ctxBrk)
    (husg : st'.usageByClass = st.usageByClass) (hunm : st'.unmapSeq = st.unmapSeq)
    (hbnc : st'.bounces = st.bounces) (hseq : st'.seq = st.seq)
    (hbcur : st'.brkCur = st.brkCur) (hbstart : st'.brkStart = st.brkStart)
    (hmas : st'.metaAreas = st.metaAreas) (hfmr : st'.freeMetaRing = st.freeMetaRing)
    (hrest_act : ∀ i, i ≠ sc → activeHeadMetaAddr st' i = activeHeadMetaAddr st i) :
    mallocCtxNonActiveSep ctxAddr st' sc physBudget slotsBudget =
      mallocCtxNonActiveSep ctxAddr st sc physBudget slotsBudget :=
  mallocCtxNonActiveSepAt_congr_ring (vg := .gib64) ctxAddr physBudget slotsBudget
    hsecret hinit hmc h1 h2 h3 h4 h5 h6 h7 h8 husg hunm hbnc hseq hbcur hbstart hmas hfmr hrest_act

attribute [irreducible] mallocCtxNonActiveSepAt

/-- Non-link portion of `groupSepAt vg g`, invariant under modifying `g.prevMeta` and `g.nextMeta`. -/
def groupSepLinksRestAt (vg : VaGranularity) (g : Pure.GroupDesc) : SepProp :=
  let cnt := g.lastIdx + 1
  let endAll := g.groupAddr + BitVec.ofNat 64 (12 + cnt * g.stride)
  ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
  ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
  ptsToU64 (g.metaAddr + 32#64) .full
    (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
  ptsToU64 g.groupAddr .full g.metaAddr ∗
  (∃ₛ activeByte : BitVec 8,
    ⌜activeByte &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
    ptsTo (g.groupAddr + 8#64) .full [activeByte]) ∗
  ptsToUninit (g.groupAddr + 9#64) 3 ∗
  sepList (slotSep g) g.slots.zipIdx ∗
  (if 0 < g.mapPages then
     ptsTo endAll .full [0#8] ∗
     ptsToUninit (endAll + 1#64) (g.mapPages * 4096 - (13 + cnt * g.stride)) ∗
     anonRange g.groupAddr (g.mapPages * 4096) ∗
     vmaTokenAt vg g.groupAddr (g.mapPages * 4096)
   else if 12 + cnt * g.stride < g.nestedBytes then
     ptsTo endAll .full [0#8] ∗
     ptsToUninit (endAll + 1#64) (g.nestedBytes - (13 + cnt * g.stride))
   else emp)

abbrev groupSepLinksRest (g : Pure.GroupDesc) : SepProp := groupSepLinksRestAt .gib64 g

theorem groupSepAt_eq_links {vg : VaGranularity} (g : Pure.GroupDesc) :
    groupSepAt vg g =
      (ptsToU64 g.metaAddr .full g.prevMeta ∗
        ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
        ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
        groupSepLinksRestAt vg g) := by
  unfold groupSepAt groupSepLinksRestAt
  dsimp only
  sep_perm

theorem groupSep_eq_links (g : Pure.GroupDesc) :
    groupSep g =
      (ptsToU64 g.metaAddr .full g.prevMeta ∗
        ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
        ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
        groupSepLinksRest g) := by
  simpa [groupSepAt_gib64] using groupSepAt_eq_links (vg := .gib64) g

theorem groupSepLinksRestAt_with_links {vg : VaGranularity}
    (g : Pure.GroupDesc) (p n : BitVec 64) :
    groupSepLinksRestAt vg { g with prevMeta := p, nextMeta := n } = groupSepLinksRestAt vg g := by
  unfold groupSepLinksRestAt
  have hslot : slotSep { g with prevMeta := p, nextMeta := n } = slotSep g := by
    funext pair; rfl
  have hstr : ({ g with prevMeta := p, nextMeta := n } : Pure.GroupDesc).stride = g.stride := rfl
  dsimp only
  rw [hstr, hslot]

theorem groupSepLinksRest_with_links
    (g : Pure.GroupDesc) (p n : BitVec 64) :
    groupSepLinksRest { g with prevMeta := p, nextMeta := n } = groupSepLinksRest g :=
  groupSepLinksRestAt_with_links (vg := .gib64) g p n

attribute [irreducible] groupSepLinksRestAt

theorem ptsTo_pair64 (addr : BitVec 64) (dq : Dfrac) (v0 v1 : BitVec 64) :
    ptsTo addr dq (leBytes64 v0 ++ leBytes64 v1) =
      (ptsToU64 addr dq v0 ∗ ptsToU64 (addr + 8#64) dq v1) := by
  unfold ptsToU64
  rw [ptsTo_append (by simp)]
  rfl

/-! ## 2. Generic Unique-Group `sepList` Extraction & `dequeueGroupMap` Algebra -/

theorem sepList_extract_gid (f : Pure.GroupDesc → SepProp)
    {gs : List Pure.GroupDesc} {gid : Nat} {g0 : Pure.GroupDesc}
    (hnd : (gs.map Pure.GroupDesc.groupId).Nodup)
    (hmem : g0 ∈ gs) (hgid : g0.groupId = gid) :
    sepList f gs =
      (f g0 ∗ sepList f (gs.filter (fun g => !(g.groupId == gid)))) := by
  induction gs with
  | nil => cases hmem
  | cons hd tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hnot_tl, hnd_tl⟩ := hnd
    rcases List.mem_cons.mp hmem with rfl | hmem_tl
    · have hbeq : (g0.groupId == gid) = true := beq_iff_eq.mpr hgid
      have hfilt : tl.filter (fun g => !(g.groupId == gid)) = tl := by
        apply List.filter_eq_self.mpr
        intro y hy
        cases hby : (y.groupId == gid)
        · rfl
        · exfalso
          have hy_eq : y.groupId = g0.groupId := (beq_iff_eq.mp hby).trans hgid.symm
          exact hnot_tl (hy_eq ▸ List.mem_map_of_mem hy)
      simp only [List.filter_cons, hbeq, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        hfilt, sepList_cons]
    · have hne : (hd.groupId == gid) = false := by
        cases hbh : (hd.groupId == gid)
        · rfl
        · exfalso
          have hh_eq : g0.groupId = hd.groupId := hgid.trans (beq_iff_eq.mp hbh).symm
          exact hnot_tl (hh_eq ▸ List.mem_map_of_mem hmem_tl)
      simp only [List.filter_cons, hne, Bool.not_false, ↓reduceIte, sepList_cons]
      rw [ih hnd_tl hmem_tl]
      sep_perm

theorem nodup_map_filter_gid {gs : List Pure.GroupDesc} (gid : Nat)
    (hnd : (gs.map Pure.GroupDesc.groupId).Nodup) :
    ((gs.filter (fun g => !(g.groupId == gid))).map Pure.GroupDesc.groupId).Nodup := by
  induction gs with
  | nil => simp
  | cons hd tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.filter_cons]
    split
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd.2⟩
      intro hmem
      obtain ⟨y, hy_filt, hy_eq⟩ := List.mem_map.mp hmem
      exact hnd.1 (hy_eq ▸ List.mem_map_of_mem (List.mem_filter.mp hy_filt).1)
    · exact ih hnd.2

theorem find_gid_eq_some {gs : List Pure.GroupDesc} {g0 : Pure.GroupDesc}
    (hnd : (gs.map Pure.GroupDesc.groupId).Nodup) (hmem : g0 ∈ gs) :
    gs.find? (fun g => g.groupId == g0.groupId) = some g0 := by
  induction gs with
  | nil => cases hmem
  | cons hd tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | hmem_tl
    · simp
    · have hne : (hd.groupId == g0.groupId) = false := by
        cases hbh : (hd.groupId == g0.groupId)
        · rfl
        · exfalso
          have heq := beq_iff_eq.mp hbh
          exact hnd.1 (heq ▸ List.mem_map_of_mem hmem_tl)
      simp only [List.find?_cons, hne]
      exact ih hnd.2 hmem_tl

theorem activeHeadMetaAddr_of_head {st : Pure.MallocngState} {sc gid : Nat}
    {rest : List Nat} {g0 : Pure.GroupDesc}
    (hinv : Pure.MallocngStateInv st)
    (hring : st.activeRings[sc]? = some (gid :: rest))
    (hmem : g0 ∈ st.groups) (hgid : g0.groupId = gid) :
    activeHeadMetaAddr st sc = g0.metaAddr := by
  unfold activeHeadMetaAddr
  rw [List.getD_eq_getElem?_getD, hring]
  dsimp only [Option.getD, List.head?]
  subst hgid
  rw [find_gid_eq_some (inv_groups_nodup hinv).1 hmem]

theorem activeHeadMetaAddr_of_nil {st : Pure.MallocngState} {sc : Nat}
    (hring : st.activeRings[sc]? = some []) :
    activeHeadMetaAddr st sc = 0#64 := by
  unfold activeHeadMetaAddr
  rw [List.getD_eq_getElem?_getD, hring]
  rfl

theorem metaAddr_props_of_inv {st : Pure.MallocngState} {g : Pure.GroupDesc}
    (hinv : Pure.MallocngStateInv st) (hmem : g ∈ st.groups) :
    g.metaAddr ≠ 0#64 ∧ g.metaAddr.toNat % 8 = 0 ∧ g.metaAddr.toNat + 40 ≤ USER_VA_LIMIT := by
  have hwf := inv_groups_wf hinv g hmem
  have hab := metaAddr_align_bound (inv_metaAreas_wf hinv) hwf.2.2.1
  rcases hwf.2.2.1 with ⟨ma, hma, k, hk, hm_eq⟩
  obtain ⟨_, _, hmin, hlim, _⟩ := inv_metaAreas_wf hinv ma hma
  have hnslots : Pure.META_AREA_NSLOTS = 101 := rfl
  have hulim : Pure.PURE_USER_VA_LIMIT = USER_VA_LIMIT := rfl
  have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hpos : 0 < g.metaAddr.toNat := by
    rw [hm_eq, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 24 + 40 * k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : ma.base.toNat + (24 + 40 * k) < 2 ^ 64)]
    omega
  refine ⟨?_, hab.1, hab.2⟩
  intro hz
  rw [hz] at hpos
  simp at hpos

theorem metaAddr_off_bounds {m : BitVec 64}
    (hal : m.toNat % 8 = 0) (hlim : m.toNat + 40 ≤ USER_VA_LIMIT) :
    m.toNat + 8 ≤ 2 ^ 64 ∧
    m.toNat + 16 ≤ 2 ^ 64 ∧
    (m + 8#64).toNat % 8 = 0 ∧
    (m + 8#64).toNat + 8 ≤ 2 ^ 64 ∧
    (m + 28#64).toNat % 4 = 0 ∧
    (m + 28#64).toNat + 4 ≤ 2 ^ 64 := by
  have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
  have h8 : (m + 8#64).toNat = m.toNat + 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : m.toNat + 8 < 2 ^ 64)]
  have h28 : (m + 28#64).toNat = m.toNat + 28 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 28 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : m.toNat + 28 < 2 ^ 64)]
  rw [h8, h28]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem idxOf_eq_some_of_nodup {l : List Nat} (hnd : l.Nodup)
    {i : Nat} (hi : i < l.length) :
    l.idxOf? (l[i]'hi) = some i := by
  induction l generalizing i with
  | nil => cases hi
  | cons hd tl ih =>
    rw [List.nodup_cons] at hnd
    unfold List.idxOf? List.findIdx?
    cases i with
    | zero =>
      simp [List.findIdx?.go]
    | succ i' =>
      have hi' : i' < tl.length := Nat.lt_of_succ_lt_succ hi
      have hne : (hd == tl[i']'hi') = false := by
        cases hbh : (hd == tl[i']'hi')
        · rfl
        · exfalso
          exact hnd.1 ((beq_iff_eq.mp hbh) ▸ List.getElem_mem hi')
      have hgo : ∀ (xs : List Nat) (p : Nat → Bool) (acc : Nat),
          List.findIdx?.go p xs (acc + 1) = (List.findIdx?.go p xs acc).map (· + 1) := by
        intro xs p acc
        induction xs generalizing acc with
        | nil => rfl
        | cons x xs' ihx =>
          simp only [List.findIdx?.go]
          cases p x
          · rw [show acc + 1 + 1 = (acc + 1) + 1 by omega, ihx (acc + 1), ihx acc]
            rfl
          · rfl
      simp only [List.getElem_cons_succ, List.findIdx?.go, hne]
      rw [hgo tl (· == tl[i']'hi') 0]
      have hrec := ih hnd.2 hi'
      unfold List.idxOf? List.findIdx? at hrec
      rw [hrec]
      rfl

theorem idxOf_eq_none_of_not_mem {l : List Nat} {x : Nat} (hnot : x ∉ l) :
    l.idxOf? x = none := by
  have hgo : ∀ (xs : List Nat) (acc : Nat),
      (∀ y ∈ xs, (y == x) = false) → List.findIdx?.go (· == x) xs acc = none := by
    intro xs acc hall
    induction xs generalizing acc with
    | nil => rfl
    | cons y ys ihy =>
      simp only [List.findIdx?.go, hall y List.mem_cons_self]
      exact ihy (acc + 1) fun z hz => hall z (List.mem_cons_of_mem y hz)
  exact hgo l 0 fun y hy => by
    cases hb : (y == x)
    · rfl
    · exfalso; exact hnot ((beq_iff_eq.mp hb) ▸ hy)

theorem dequeueGroupMap_unchanged {gid0 : Nat} {m0 : BitVec 64}
    {rest : List Nat} {restAddrs : List (BitVec 64)} {g : Pure.GroupDesc}
    (hnd : rest.Nodup) (hlen_eq : restAddrs.length = rest.length)
    (hne0 : g.groupId ≠ gid0)
    (hlink : ∀ (j : Nat) (hj : j < rest.length), g.groupId = rest[j]'hj →
      0 < j ∧ j + 1 < rest.length ∧
      g.prevMeta = Pure.ringPrev (m0 :: restAddrs) (j + 1) ∧
      g.nextMeta = Pure.ringNext (m0 :: restAddrs) (j + 1)) :
    Pure.dequeueGroupMap gid0 restAddrs rest g = g := by
  unfold Pure.dequeueGroupMap
  have hb0 : (g.groupId == gid0) = false := beq_eq_false_iff_ne.mpr hne0
  rw [hb0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hmem : g.groupId ∈ rest
  · obtain ⟨j, hj, hgj⟩ := List.mem_iff_getElem.mp hmem
    obtain ⟨hj_pos, hj_lt, hp, hn⟩ := hlink j hj hgj.symm
    have hidx : rest.idxOf? g.groupId = some j := by
      rw [← hgj]
      exact idxOf_eq_some_of_nodup hnd hj
    rw [hidx]
    dsimp only
    have hne_nil : restAddrs.isEmpty = false := by
      cases restAddrs with
      | nil => simp at hlen_eq; omega
      | cons _ _ => rfl
    have hprev_eq : Pure.ringPrev restAddrs j = Pure.ringPrev (m0 :: restAddrs) (j + 1) := by
      unfold Pure.ringPrev
      simp only [hne_nil, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have h1 : (j + restAddrs.length - 1) % restAddrs.length = j - 1 := by
        have heq : j + restAddrs.length - 1 = (j - 1) + 1 * restAddrs.length := by omega
        rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (j + 1 + (restAddrs.length + 1) - 1) % (restAddrs.length + 1) = j := by
        have heq : j + 1 + (restAddrs.length + 1) - 1 = j + 1 * (restAddrs.length + 1) := by omega
        rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
      cases hm : j with
      | zero => omega
      | succ j' => rfl
    have hnext_eq : Pure.ringNext restAddrs j = Pure.ringNext (m0 :: restAddrs) (j + 1) := by
      unfold Pure.ringNext
      simp only [hne_nil, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have h1 : (j + 1) % restAddrs.length = j + 1 := Nat.mod_eq_of_lt (by omega)
      have h2 : (j + 1 + 1) % (restAddrs.length + 1) = j + 2 := Nat.mod_eq_of_lt (by omega)
      rw [h1, h2]
      rfl
    rw [hprev_eq, hnext_eq, ← hp, ← hn]
  · rw [idxOf_eq_none_of_not_mem hmem]

theorem find_map_dequeue_metaAddr (groups : List Pure.GroupDesc) (gid0 : Nat)
    (restAddrs : List (BitVec 64)) (rest : List Nat) (id : Nat) :
    (match (groups.map (Pure.dequeueGroupMap gid0 restAddrs rest)).find? (fun x => x.groupId == id) with
     | some x => x.metaAddr
     | none => 0#64) =
    (match groups.find? (fun x => x.groupId == id) with
     | some x => x.metaAddr
     | none => 0#64) := by
  induction groups with
  | nil => rfl
  | cons g gs ih =>
    have hgid : (Pure.dequeueGroupMap gid0 restAddrs rest g).groupId = g.groupId := by
      unfold Pure.dequeueGroupMap
      split
      · rfl
      · cases rest.idxOf? g.groupId <;> rfl
    have hma : (Pure.dequeueGroupMap gid0 restAddrs rest g).metaAddr = g.metaAddr := by
      unfold Pure.dequeueGroupMap
      split
      · rfl
      · cases rest.idxOf? g.groupId <;> rfl
    simp only [List.map_cons, List.find?_cons, hgid]
    cases g.groupId == id
    · exact ih
    · exact hma

theorem map_physBytes_dequeue (gs : List Pure.GroupDesc)
    (gid0 : Nat) (restAddrs : List (BitVec 64)) (rest : List Nat) :
    ((gs.map (Pure.dequeueGroupMap gid0 restAddrs rest)).map Pure.GroupDesc.physBytes) =
      gs.map Pure.GroupDesc.physBytes := by
  rw [List.map_map]
  apply List.map_congr_left
  intro g _
  dsimp only [Function.comp_apply]
  unfold Pure.dequeueGroupMap Pure.GroupDesc.physBytes
  split
  · rfl
  · cases rest.idxOf? g.groupId <;> rfl

theorem active_addr_lsl3 (ctxAddr : BitVec 64) {sc : Nat} (hsc : sc < 48) :
    ctxAddr + (BitVec.ofNat 64 sc + 10#64) <<< 3 =
      ctxAddr + BitVec.ofNat 64 (0x50 + 8 * sc) := by
  have hfin : ∀ k : Fin 48,
      (BitVec.ofNat 64 k.val + 10#64) <<< 3 = BitVec.ofNat 64 (0x50 + 8 * k.val) := by decide
  rw [hfin ⟨sc, hsc⟩]

theorem active_addr_add10_lsl3 (ctxAddr : BitVec 64) {sc : Nat} (hsc : sc < 48) :
    ctxAddr + BitVec.ofNat 64 (sc + 10) <<< 3 =
      ctxAddr + BitVec.ofNat 64 (0x50 + 8 * sc) := by
  have hfin : ∀ k : Fin 48,
      BitVec.ofNat 64 (k.val + 10) <<< 3 = BitVec.ofNat 64 (0x50 + 8 * k.val) := by decide
  rw [hfin ⟨sc, hsc⟩]

end VerifiedLibraries.Mallocng

end
