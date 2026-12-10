/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.MallocImplMmapBase
public import VerifiedLibraries.Mallocng.Proofs.Pure.TablePoolInv

/-!
# Individual-`mmap` Path (`sc = 63`, `0x1e0 .. 0x454`, `MallocImplMmap`)

Verifies the individual-`mmap` allocation path of `__libc_malloc_impl`
(`MMAP_THRESHOLD ≤ req ≤ MAX_MALLOC_REQ`):
1. `step_mmap63_after_am_244` (`0x244 .. 0x288` + `0x19c .. 0x454`): `sc = 63` `meta` + `group`
   initialization, `mallocImpl_enframe_19c`, `Pure.insertMmap63Group_inv`, and
   `ghostNatMap_insert`.
2. `mallocImpl_mmap_1e0` (`0x1e0 .. 0x454`): `mmap`, `need_locks == 0`, `seq` advance,
   and `__malloc_alloc_meta` composed with `step_mmap63_after_am_244`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. Open-State `sc = 63` Spatial & Step Predicates -/

/-- Granularity-parameterized open-state `Mallocng` heap components (`allocMetaStateSepAt vg`,
    including `ErrnoOwn`, plus `ghostNatMapAuth`, retired fragments, lock/replaced `.bss` words,
    and `groupSepAt vg`s). -/
@[expose] def mmapOpenHeapSepAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat) (physBudget slotsBudget : Nat) : SepProp :=
  allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
  ghostNatMapAuth γ st.allocTable ∗
  sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
  ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
  ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
  sepList (groupSepAt vg) st.groups

/-- Open-state `Mallocng` heap components (`allocMetaStateSep`, including `ErrnoOwn`, plus
    `ghostNatMapAuth`, retired fragments, lock/replaced `.bss` words, and `groupSep`s). -/
@[expose] def mmapOpenHeapSep (γ : GName) (pl : LinkPlacement) (st : Pure.MallocngState)
    (retiredIds : List Nat) (physBudget slotsBudget : Nat) : SepProp :=
  allocMetaStateSep pl st physBudget slotsBudget ∗
  ghostNatMapAuth γ st.allocTable ∗
  sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
  ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
  ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
  sepList groupSep st.groups

@[simp] theorem mmapOpenHeapSepAt_gib64 : mmapOpenHeapSepAt .gib64 = mmapOpenHeapSep := by
  funext γ pl st retiredIds pb sb
  unfold mmapOpenHeapSepAt mmapOpenHeapSep
  simp [allocMetaStateSepAt_gib64, groupSepAt_gib64]

/-- Granularity-parameterized pure state-transition and exact resource-conservation relation for
    the individual-`mmap` (`sc = 63`, `MMAP_THRESHOLD ≤ req ≤ MAX_MALLOC_REQ`) path of
    `__libc_malloc_impl`. -/
@[expose] def Mmap63OpenStepAt (vg : VaGranularity) (fastOnly : Bool)
    (req physBudget slotsBudget : Nat) (st st' : Pure.MallocngState)
    (newG : Pure.GroupDesc) (physRem slotsRem : Nat) : Prop :=
  Pure.MallocngStateInv st' ∧
  4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum +
    physRem ≤ maxHeapPhysInit vg ∧
  (∃ (st2 : Pure.MallocngState) (m grpAddr : BitVec 64) (off : Nat),
    AllocMetaPostPure (advanceSeqState st) st2 m ∧
    let st2_mc : Pure.MallocngState := { st2 with mmapCounter := (st2.mmapCounter + 1) % 2 ^ 32 }
    newG = Pure.mkMmap63Group st2_mc m grpAddr (Arm64.pageAlignUp (req + 20) / 4096) req off ∧
    st' = Pure.insertMmap63GroupState st2_mc newG) ∧
  newG.groupId = st.nextGroupId ∧
  st'.nextGroupId = st.nextGroupId + 1 ∧
  st'.nextAllocId = st.nextAllocId + 1 ∧
  newG.sc = Pure.MMAP_SC ∧
  newG.lastIdx = 0 ∧
  newG.mapPages = Arm64.pageAlignUp (req + 20) / 4096 ∧
  newG.physBytes = Arm64.pageAlignUp (req + 20) ∧
  (∃ off, newG.slots = [.userAlloc st.nextAllocId req off]) ∧
  st'.groups = st.groups ++ [newG] ∧
  st'.activeRings = st.activeRings ∧
  st'.usageByClass = st.usageByClass ∧
  (match vg with
   | .mib64 =>
     (((st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
         st'.metaAreas.length = st.metaAreas.length ∧
         st'.freeMetaRing.length + st'.availMetaCount + 1 =
           st.freeMetaRing.length + st.availMetaCount ∧
         physRem = physBudget - Arm64.pageAlignUp (req + 20) ∧
         slotsRem = slotsBudget - vmaTokenSlotCost .mib64 (Arm64.pageAlignUp (req + 20))) ∨
       (fastOnly = false ∧
         st.freeMetaRing = [] ∧
         st.availMetaCount = 0 ∧
         st'.metaAreas.length = st.metaAreas.length + 1 ∧
         st'.freeMetaRing = [] ∧
         st'.availMetaCount = 100 ∧
         physBudget - Arm64.pageAlignUp (req + 20) - 4096 ≤ physRem ∧
         physRem ≤ physBudget - Arm64.pageAlignUp (req + 20) - 4096 ∧
         slotsBudget - (vmaTokenSlotCost .mib64 (Arm64.pageAlignUp (req + 20)) + 2) ≤ slotsRem ∧
         slotsRem ≤ slotsBudget - vmaTokenSlotCost .mib64 (Arm64.pageAlignUp (req + 20))))
   | _ =>
     (((st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
         st'.metaAreas.length = st.metaAreas.length ∧
         st'.freeMetaRing.length + st'.availMetaCount + 1 =
           st.freeMetaRing.length + st.availMetaCount ∧
         physRem = physBudget - Arm64.pageAlignUp (req + 20) ∧
         slotsRem = slotsBudget - 2) ∨
       (fastOnly = false ∧
         st.freeMetaRing = [] ∧
         st.availMetaCount = 0 ∧
         st'.metaAreas.length = st.metaAreas.length + 1 ∧
         st'.freeMetaRing = [] ∧
         st'.availMetaCount = 100 ∧
         physBudget - Arm64.pageAlignUp (req + 20) - 4096 ≤ physRem ∧
         physRem ≤ physBudget - Arm64.pageAlignUp (req + 20) - 4096 ∧
         slotsBudget - 4 ≤ slotsRem ∧
         slotsRem ≤ slotsBudget - 2)))

theorem Mmap63OpenStepAt.slot_outcome {vg : VaGranularity} {fastOnly : Bool}
    {req physBudget slotsBudget physRem slotsRem : Nat}
    {st st' : Pure.MallocngState} {newG : Pure.GroupDesc}
    (hstep : Mmap63OpenStepAt vg fastOnly req physBudget slotsBudget st st' newG physRem slotsRem) :
    ((st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
      st'.metaAreas.length = st.metaAreas.length ∧
      st'.freeMetaRing.length + st'.availMetaCount + 1 =
        st.freeMetaRing.length + st.availMetaCount ∧
      physRem = physBudget - Arm64.pageAlignUp (req + 20) ∧
      slotsRem = slotsBudget - vmaTokenSlotCost vg (Arm64.pageAlignUp (req + 20))) ∨
    (fastOnly = false ∧
      st.freeMetaRing = [] ∧
      st.availMetaCount = 0 ∧
      st'.metaAreas.length = st.metaAreas.length + 1 ∧
      st'.freeMetaRing = [] ∧
      st'.availMetaCount = 100 ∧
      physBudget - Arm64.pageAlignUp (req + 20) - 4096 ≤ physRem ∧
      physRem ≤ physBudget - Arm64.pageAlignUp (req + 20) - 4096 ∧
      slotsBudget - (vmaTokenSlotCost vg (Arm64.pageAlignUp (req + 20)) + 2) ≤ slotsRem ∧
      slotsRem ≤ slotsBudget - vmaTokenSlotCost vg (Arm64.pageAlignUp (req + 20))) := by
  have hout := hstep.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  cases vg <;> exact hout

/-- Pure state-transition and exact resource-conservation relation for the individual-`mmap`
    (`sc = 63`, `MMAP_THRESHOLD ≤ req ≤ MAX_MALLOC_REQ`) path of `__libc_malloc_impl`. -/
@[expose] def Mmap63OpenStep (fastOnly : Bool) (req physBudget slotsBudget : Nat)
    (st st' : Pure.MallocngState) (newG : Pure.GroupDesc) (physRem slotsRem : Nat) : Prop :=
  Mmap63OpenStepAt .gib64 fastOnly req physBudget slotsBudget st st' newG physRem slotsRem

@[simp] theorem Mmap63OpenStepAt_gib64 : Mmap63OpenStepAt .gib64 = Mmap63OpenStep := rfl

theorem Mmap63OpenStepAt.nextAllocId_eq {vg : VaGranularity} {fastOnly : Bool}
    {req physBudget slotsBudget physRem slotsRem : Nat}
    {st st' : Pure.MallocngState} {newG : Pure.GroupDesc}
    (hstep : Mmap63OpenStepAt vg fastOnly req physBudget slotsBudget st st' newG physRem slotsRem) :
    st'.nextAllocId = st.nextAllocId + 1 ∧
    ∃ off, newG.slots = [.userAlloc st.nextAllocId req off] :=
  ⟨hstep.2.2.2.2.2.1, hstep.2.2.2.2.2.2.2.2.2.2.1⟩

/-- `Mmap63OpenStepAt` preserves `Pure.PoolStructInv`, keeps `slottedUserAllocCount` and
    `slottedUserAllocCountAfter` unchanged, increments `mmap63UserAllocCount` by `1`, and adds
    `pageAlignUp (req + 20)` to `(groups.map physBytes).sum`. -/
theorem Mmap63OpenStepAt.poolStructInv {vg : VaGranularity} {fastOnly : Bool}
    {req physBudget slotsBudget physRem slotsRem : Nat}
    {st st' : Pure.MallocngState} {newG : Pure.GroupDesc}
    (hp : Pure.PoolStructInv st)
    (hstep : Mmap63OpenStepAt vg fastOnly req physBudget slotsBudget st st' newG physRem slotsRem) :
    newG.isAllFree = false ∧
    Pure.PoolStructInv st' ∧
    Pure.slottedUserAllocCount st' = Pure.slottedUserAllocCount st ∧
    Pure.mmap63UserAllocCount st' = Pure.mmap63UserAllocCount st + 1 ∧
    (∀ gidLo, Pure.slottedUserAllocCountAfter st' gidLo = Pure.slottedUserAllocCountAfter st gidLo) ∧
    (st'.groups.map Pure.GroupDesc.physBytes).sum =
      (st.groups.map Pure.GroupDesc.physBytes).sum + Arm64.pageAlignUp (req + 20) := by
  have hslot_out := Mmap63OpenStepAt.slot_outcome hstep
  obtain ⟨_, _, ⟨st2, m, grpAddr, off, ham, hnewG_eq, hst'_eq⟩,
    _, _, _, _, _, _, hpb_eq, _, _, _, _, _⟩ := hstep
  have hadv :
      let s1 := advanceSeqState st
      s1.groups = st.groups ∧ s1.activeRings = st.activeRings ∧ s1.usageByClass = st.usageByClass ∧
      s1.metaAreas = st.metaAreas ∧ s1.freeMetaRing = st.freeMetaRing ∧
      s1.availMetaCount = st.availMetaCount := by
    dsimp only [advanceSeqState]
    cases st.seq == 0xff#8 <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hp1, hsl1, hmm1, hsla1⟩ :=
    Pure.PoolStructInvWithInFlight_of_aux_eq (hp.toInFlight 0)
      hadv.1 hadv.2.1 hadv.2.2.1 (congrArg List.length hadv.2.2.2.1)
      (congrArg List.length hadv.2.2.2.2.1) hadv.2.2.2.2.2
  have hst'_meta : st'.metaAreas = st2.metaAreas ∧ st'.freeMetaRing = st2.freeMetaRing ∧
      st'.availMetaCount = st2.availMetaCount := by
    rw [hst'_eq]; exact ⟨rfl, rfl, rfl⟩
  have hout2 :
      (st2.metaAreas.length = (advanceSeqState st).metaAreas.length ∧
        st2.freeMetaRing.length + st2.availMetaCount + 1 =
          (advanceSeqState st).freeMetaRing.length + (advanceSeqState st).availMetaCount) ∨
      ((advanceSeqState st).availMetaCount = 0 ∧
        st2.metaAreas.length = (advanceSeqState st).metaAreas.length + 1 ∧
        st2.freeMetaRing.length = (advanceSeqState st).freeMetaRing.length ∧
        st2.availMetaCount = 100) := by
    rcases hslot_out with ⟨_, hma, hfm, _, _⟩ | ⟨_, hring0, hav0, hma, hring', hav', _, _, _, _⟩
    · left
      rw [← hst'_meta.1, ← hst'_meta.2.1, ← hst'_meta.2.2,
        hadv.2.2.2.1, hadv.2.2.2.2.1, hadv.2.2.2.2.2]
      exact ⟨hma, hfm⟩
    · right
      rw [← hst'_meta.1, ← hst'_meta.2.1, ← hst'_meta.2.2,
        hadv.2.2.2.1, hadv.2.2.2.2.1, hadv.2.2.2.2.2]
      exact ⟨hav0, hma, by rw [hring', hring0], hav'⟩
  obtain ⟨hp2, hsl2, hmm2, hsla2⟩ := AllocMetaPostPure_poolStructInvWithInFlight hp1 ham hout2
  let st2_mc : Pure.MallocngState := { st2 with mmapCounter := (st2.mmapCounter + 1) % 2 ^ 32 }
  obtain ⟨hp2_mc, hsl2_mc, hmm2_mc, hsla2_mc⟩ :=
    Pure.PoolStructInvWithInFlight_of_aux_eq hp2 rfl rfl rfl rfl rfl rfl
      (st' := st2_mc)
  have hinv2 : Pure.MallocngStateInv st2 := ham.1
  have hinv2_mc : Pure.MallocngStateInv st2_mc := by
    have ⟨_, _, _, _, husg2, hunm2, hbnc2, _⟩ := hinv2
    exact (Pure.updateAuxCounters_inv hinv2 (Nat.mod_lt _ (by decide)) husg2 hunm2 hbnc2).1
  let mapPages := Arm64.pageAlignUp (req + 20) / 4096
  have hpg_mul : mapPages * 4096 = Arm64.pageAlignUp (req + 20) := by
    dsimp only [mapPages]
    unfold Arm64.pageAlignUp PAGE_SIZE
    omega
  have hmp_pos : 0 < mapPages := by
    have : 20 ≤ Arm64.pageAlignUp (req + 20) := by
      unfold Arm64.pageAlignUp PAGE_SIZE; omega
    omega
  obtain ⟨hnf, hp', hsl', hmm', hsla', hsum'⟩ :=
    Pure.PoolStructInv_insertMmap63Group (metaAddr := m) (groupAddr := grpAddr)
      (mapPages := mapPages) (req := req) (off := off) hinv2_mc hp2_mc hmp_pos
  rw [← hnewG_eq] at hnf hp' hsl' hmm' hsla' hsum'
  rw [← hst'_eq] at hp' hsl' hmm' hsla' hsum'
  have hgrps_mc : st2_mc.groups = st.groups := ham.2.2.1.trans hadv.1
  refine ⟨hnf, hp', ?_, ?_, ?_, ?_⟩
  · rw [hsl', hsl2_mc, hsl2, hsl1]
  · rw [hmm', hmm2_mc, hmm2, hmm1]
  · intro gidLo; rw [hsla' gidLo, hsla2_mc gidLo, hsla2 gidLo, hsla1 gidLo]
  · rw [hsum', hgrps_mc, hpg_mul]

theorem Mmap63OpenStep.poolStructInv {fastOnly : Bool}
    {req physBudget slotsBudget physRem slotsRem : Nat}
    {st st' : Pure.MallocngState} {newG : Pure.GroupDesc}
    (hp : Pure.PoolStructInv st)
    (hstep : Mmap63OpenStep fastOnly req physBudget slotsBudget st st' newG physRem slotsRem) :
    newG.isAllFree = false ∧
    Pure.PoolStructInv st' ∧
    Pure.slottedUserAllocCount st' = Pure.slottedUserAllocCount st ∧
    Pure.mmap63UserAllocCount st' = Pure.mmap63UserAllocCount st + 1 ∧
    (∀ gidLo, Pure.slottedUserAllocCountAfter st' gidLo = Pure.slottedUserAllocCountAfter st gidLo) ∧
    (st'.groups.map Pure.GroupDesc.physBytes).sum =
      (st.groups.map Pure.GroupDesc.physBytes).sum + Arm64.pageAlignUp (req + 20) :=
  Mmap63OpenStepAt.poolStructInv hp hstep

/-- Open-state `AbiSpec` exposing `MallocngBlockWithId γ st.nextAllocId ptr req` for
    `__libc_malloc_impl(req)` on `MMAP_THRESHOLD ≤ req ≤ MAX_MALLOC_REQ` at `VaGranularity` `vg`. -/
@[expose] def mallocImplMmapOpenIdSpecAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastOnly : Bool := false) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb0 =>
    let req := rb0.x0.toNat
    (match fastOnly with
     | false =>
       ⌜Pure.MMAP_THRESHOLD ≤ req ∧ req ≤ maxMmapSlotReqAtBudget vg slotsBudget ∧
         Pure.MallocngStateInv st ∧
         Pure.mallocPhysCost req ≤ physBudget ∧
         Pure.mallocSlotsCost req ≤ slotsBudget ∧
         4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
           physBudget ≤ maxHeapPhysInit vg ∧
         metaShiftGuardAt vg st 0⌝
     | true =>
       ⌜Pure.MMAP_THRESHOLD ≤ req ∧ req ≤ maxMmapSlotReqAtBudget vg slotsBudget ∧
         Pure.MallocngStateInv st ∧
         (st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
         Arm64.pageAlignUp (req + 20) ≤ physBudget ∧
         2 ≤ slotsBudget ∧
         4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
           physBudget ≤ maxHeapPhysInit vg⌝) ∗
    mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget
  post := fun rb0 rb' =>
    let req := rb0.x0.toNat
    let ptr := rb'.x0
    ∃ₛ (st' : Pure.MallocngState) (newG : Pure.GroupDesc) (physRem slotsRem : Nat),
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
        Mmap63OpenStepAt vg fastOnly req physBudget slotsBudget st st' newG physRem slotsRem⌝ ∗
      ptsToUninit ptr req ∗
      MallocngBlockWithId γ st.nextAllocId ptr req ∗
      mmapOpenHeapSepAt vg γ pl st' retiredIds physRem slotsRem

@[expose] def mallocImplMmapOpenIdSpec (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastOnly : Bool := false) : AbiSpec :=
  mallocImplMmapOpenIdSpecAt .gib64 γ pl st retiredIds physBudget slotsBudget stackNeed fastOnly

@[simp] theorem mallocImplMmapOpenIdSpecAt_gib64 (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat) (pb sb sn : Nat) (fastOnly : Bool) :
    mallocImplMmapOpenIdSpecAt .gib64 γ pl st retiredIds pb sb sn fastOnly =
      mallocImplMmapOpenIdSpec γ pl st retiredIds pb sb sn fastOnly := rfl

/-- Return postcondition at `rb0.x30` for ID-exposing open-state individual-`mmap` allocation. -/
@[expose] def mmapOpenIdRetPostAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (rb0 : MachineRegs) (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastOnly : Bool := false)
    (retPc : BitVec 64) : SepProp :=
  ⌜retPc = rb0.x30⌝ ∗
  ∃ₛ rb' : MachineRegs,
    ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
    regsOwn rb' ∗
    StackBelow rb0.sp stackNeed ∗
    (mallocImplMmapOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastOnly).post rb0 rb'

@[expose] def mmapOpenIdRetPost (γ : GName) (pl : LinkPlacement) (rb0 : MachineRegs)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastOnly : Bool := false)
    (retPc : BitVec 64) : SepProp :=
  mmapOpenIdRetPostAt .gib64 γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastOnly retPc

@[simp] theorem mmapOpenIdRetPostAt_gib64 (γ : GName) (pl : LinkPlacement) (rb0 : MachineRegs)
    (st : Pure.MallocngState) (retiredIds : List Nat) (pb sb sn : Nat) (fastOnly : Bool) :
    mmapOpenIdRetPostAt .gib64 γ pl rb0 st retiredIds pb sb sn fastOnly =
      mmapOpenIdRetPost γ pl rb0 st retiredIds pb sb sn fastOnly := rfl

/-- Zero-preserving ID-exposing open-state `AbiSpec` for `__libc_malloc_impl(req)` on
    `MMAP_THRESHOLD ≤ req ≤ maxMmapSlotReqAt vg` (`sc = 63`): identical to
    `mallocImplMmapOpenIdSpecAt`, except keeping the freshly `mmap`-ed user payload zero-filled
    (`ptsTo ptr .full (List.replicate req 0#8)`). -/
@[expose] def mallocImplMmapZeroOpenIdSpecAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastOnly : Bool := false) : AbiSpec where
  stackNeed := stackNeed
  pre := (mallocImplMmapOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastOnly).pre
  post := fun rb0 rb' =>
    let req := rb0.x0.toNat
    let ptr := rb'.x0
    ∃ₛ (st' : Pure.MallocngState) (newG : Pure.GroupDesc) (physRem slotsRem : Nat),
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
        Mmap63OpenStepAt vg fastOnly req physBudget slotsBudget st st' newG physRem slotsRem⌝ ∗
      ptsTo ptr .full (List.replicate req 0#8) ∗
      MallocngBlockWithId γ st.nextAllocId ptr req ∗
      mmapOpenHeapSepAt vg γ pl st' retiredIds physRem slotsRem

/-- Return postcondition at `rb0.x30` for zero-preserving ID-exposing individual-`mmap` allocation. -/
@[expose] def mmapOpenZeroIdRetPostAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (rb0 : MachineRegs) (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastOnly : Bool := false)
    (retPc : BitVec 64) : SepProp :=
  ⌜retPc = rb0.x30⌝ ∗
  ∃ₛ rb' : MachineRegs,
    ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
    regsOwn rb' ∗
    StackBelow rb0.sp stackNeed ∗
    (mallocImplMmapZeroOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastOnly).post rb0 rb'

theorem mmapOpenZeroIdRetPostAt_to_uninit (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (rb0 : MachineRegs) (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastOnly : Bool) (retPc : BitVec 64) :
    mmapOpenZeroIdRetPostAt vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastOnly retPc ⊢
      |==> mmapOpenIdRetPostAt vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastOnly retPc := by
  dsimp only [mmapOpenZeroIdRetPostAt, mmapOpenIdRetPostAt,
    mallocImplMmapZeroOpenIdSpecAt, mallocImplMmapOpenIdSpecAt]
  refine pure_sepConj_elim_left fun hret => ?_
  refine sepExists_elim fun rb' => ?_
  refine pure_sepConj_elim_left fun hcs => ?_
  refine Entails.trans (Q := (regsOwn rb' ∗ StackBelow rb0.sp stackNeed) ∗
      ∃ₛ (st' : Pure.MallocngState) (newG : Pure.GroupDesc) (physRem slotsRem : Nat),
        ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
          rb'.x0.toNat + rb0.x0.toNat ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + rb0.x0.toNat ≤ 2 ^ 64 ∧
          Mmap63OpenStepAt vg fastOnly rb0.x0.toNat physBudget slotsBudget st st' newG physRem slotsRem⌝ ∗
        ptsTo rb'.x0 .full (List.replicate rb0.x0.toNat 0#8) ∗
        MallocngBlockWithId γ st.nextAllocId rb'.x0 rb0.x0.toNat ∗
        mmapOpenHeapSepAt vg γ pl st' retiredIds physRem slotsRem) (by sep_perm) ?_
  rw [sepExists_sepConj_right]; refine sepExists_elim fun st' => ?_
  rw [sepExists_sepConj_right]; refine sepExists_elim fun newG => ?_
  rw [sepExists_sepConj_right]; refine sepExists_elim fun physRem => ?_
  rw [sepExists_sepConj_right]; refine sepExists_elim fun slotsRem => ?_
  refine Entails.trans (Q := ptsTo rb'.x0 .full (List.replicate rb0.x0.toNat 0#8) ∗
      (regsOwn rb' ∗ StackBelow rb0.sp stackNeed ∗
        ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
          rb'.x0.toNat + rb0.x0.toNat ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + rb0.x0.toNat ≤ 2 ^ 64 ∧
          Mmap63OpenStepAt vg fastOnly rb0.x0.toNat physBudget slotsBudget st st' newG physRem slotsRem⌝ ∗
        MallocngBlockWithId γ st.nextAllocId rb'.x0 rb0.x0.toNat ∗
        mmapOpenHeapSepAt vg γ pl st' retiredIds physRem slotsRem)) (by sep_perm) ?_
  have hpu : ptsTo rb'.x0 .full (List.replicate rb0.x0.toNat 0#8) ⊢
      |==> ptsToUninit rb'.x0 rb0.x0.toNat := by
    simpa only [List.length_replicate] using
      ptsTo_uninit_of_full rb'.x0 (List.replicate rb0.x0.toNat 0#8)
  refine Entails.trans (mmap63_bupd_sep_left hpu) (bupd_mono ?_)
  refine pure_sepConj_intro_left hret ?_
  refine Entails.trans ?_ (sepExists_intro _ rb')
  refine pure_sepConj_intro_left hcs ?_
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro _ st')))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro _ newG)))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro _ physRem)))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro _ slotsRem)))
  sep_frame

/-- Granularity-parameterized open-state `AbiSpec` for `__libc_malloc_impl(req)` on
    `MMAP_THRESHOLD ≤ req ≤ MAX_MALLOC_REQ`.
    When `fastOnly = true`, requires `freeMetaRing ≠ [] ∨ 0 < availMetaCount`, only
    `pageAlignUp (req + 20) ≤ physBudget`, and `2 ≤ slotsBudget` (zero `16,384` B meta reserve). -/
@[expose] def mallocImplMmapOpenSpecAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastOnly : Bool := false) : AbiSpec where
  stackNeed := stackNeed
  pre := (mallocImplMmapOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastOnly).pre
  post := fun rb0 rb' =>
    let req := rb0.x0.toNat
    let ptr := rb'.x0
    ∃ₛ (st' : Pure.MallocngState) (newG : Pure.GroupDesc) (physRem slotsRem : Nat),
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
        Mmap63OpenStepAt vg fastOnly req physBudget slotsBudget st st' newG physRem slotsRem⌝ ∗
      ptsToUninit ptr req ∗
      MallocngBlock γ ptr req ∗
      mmapOpenHeapSepAt vg γ pl st' retiredIds physRem slotsRem

/-- Open-state `AbiSpec` for `__libc_malloc_impl(req)` on `MMAP_THRESHOLD ≤ req ≤ MAX_MALLOC_REQ`.
    When `fastOnly = true`, requires `freeMetaRing ≠ [] ∨ 0 < availMetaCount`, only
    `pageAlignUp (req + 20) ≤ physBudget`, and `2 ≤ slotsBudget` (zero `16,384` B meta reserve). -/
@[expose] def mallocImplMmapOpenSpec (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastOnly : Bool := false) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb0 =>
    let req := rb0.x0.toNat
    (match fastOnly with
     | false =>
       ⌜Pure.MMAP_THRESHOLD ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ ∧
         Pure.MallocngStateInv st ∧
         Pure.mallocPhysCost req ≤ physBudget ∧
         Pure.mallocSlotsCost req ≤ slotsBudget ∧
         4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
           physBudget ≤ Pure.MAX_HEAP_PHYS_INIT⌝
     | true =>
       ⌜Pure.MMAP_THRESHOLD ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ ∧
         Pure.MallocngStateInv st ∧
         (st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
         Arm64.pageAlignUp (req + 20) ≤ physBudget ∧
         2 ≤ slotsBudget ∧
         4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
           physBudget ≤ Pure.MAX_HEAP_PHYS_INIT⌝) ∗
    mmapOpenHeapSep γ pl st retiredIds physBudget slotsBudget
  post := fun rb0 rb' =>
    let req := rb0.x0.toNat
    let ptr := rb'.x0
    ∃ₛ (st' : Pure.MallocngState) (newG : Pure.GroupDesc) (physRem slotsRem : Nat),
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
        Mmap63OpenStep fastOnly req physBudget slotsBudget st st' newG physRem slotsRem⌝ ∗
      ptsToUninit ptr req ∗
      MallocngBlock γ ptr req ∗
      mmapOpenHeapSep γ pl st' retiredIds physRem slotsRem

@[simp] theorem mallocImplMmapOpenSpecAt_gib64 (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat) (pb sb sn : Nat) (fastOnly : Bool) :
    mallocImplMmapOpenSpecAt .gib64 γ pl st retiredIds pb sb sn fastOnly =
      mallocImplMmapOpenSpec γ pl st retiredIds pb sb sn fastOnly := by
  cases fastOnly <;>
    (unfold mallocImplMmapOpenSpecAt mallocImplMmapOpenIdSpecAt mallocImplMmapOpenSpec
     simp [mmapOpenHeapSepAt_gib64])

/-- Granularity-parameterized return postcondition at `rb0.x30` for open-state individual-`mmap` allocation. -/
@[expose] def mmapOpenRetPostAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (rb0 : MachineRegs) (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastOnly : Bool := false)
    (retPc : BitVec 64) : SepProp :=
  ⌜retPc = rb0.x30⌝ ∗
  ∃ₛ rb' : MachineRegs,
    ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
    regsOwn rb' ∗
    StackBelow rb0.sp stackNeed ∗
    (mallocImplMmapOpenSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastOnly).post rb0 rb'

/-- Return postcondition at `rb0.x30` for open-state individual-`mmap` allocation. -/
@[expose] def mmapOpenRetPost (γ : GName) (pl : LinkPlacement) (rb0 : MachineRegs)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastOnly : Bool := false)
    (retPc : BitVec 64) : SepProp :=
  ⌜retPc = rb0.x30⌝ ∗
  ∃ₛ rb' : MachineRegs,
    ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
    regsOwn rb' ∗
    StackBelow rb0.sp stackNeed ∗
    (mallocImplMmapOpenSpec γ pl st retiredIds physBudget slotsBudget stackNeed fastOnly).post rb0 rb'

@[simp] theorem mmapOpenRetPostAt_gib64 (γ : GName) (pl : LinkPlacement) (rb0 : MachineRegs)
    (st : Pure.MallocngState) (retiredIds : List Nat) (pb sb sn : Nat) (fastOnly : Bool) :
    mmapOpenRetPostAt .gib64 γ pl rb0 st retiredIds pb sb sn fastOnly =
      mmapOpenRetPost γ pl rb0 st retiredIds pb sb sn fastOnly := by
  funext retPc
  unfold mmapOpenRetPostAt mmapOpenRetPost
  simp [mallocImplMmapOpenSpecAt_gib64]

theorem mallocImplMmapOpenIdSpecAt_post_to_open (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastOnly : Bool) (rb0 rb' : MachineRegs) :
    (mallocImplMmapOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastOnly).post rb0 rb' ⊢
    (mallocImplMmapOpenSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastOnly).post rb0 rb' := by
  dsimp only [mallocImplMmapOpenIdSpecAt, mallocImplMmapOpenSpecAt]
  refine sepExists_mono fun st' => sepExists_mono fun newG =>
    sepExists_mono fun physRem => sepExists_mono fun slotsRem => ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ MallocngBlockWithId_to_block))

theorem mmapOpenIdRetPostAt_to_open (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (rb0 : MachineRegs) (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget stackNeed : Nat) (fastOnly : Bool) (retPc : BitVec 64) :
    mmapOpenIdRetPostAt vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastOnly retPc ⊢
    mmapOpenRetPostAt vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastOnly retPc := by
  unfold mmapOpenIdRetPostAt mmapOpenRetPostAt
  exact sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _
      (mallocImplMmapOpenIdSpecAt_post_to_open vg γ pl st retiredIds physBudget slotsBudget
        stackNeed fastOnly rb0 rb'))))

/-! ## 2. `sc = 63` `meta` + `group` Init (`0x244 .. 0x288`) & `enframe` Commit -/

private theorem step_mmap63_after_am_244_id_open_at {vg : VaGranularity}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {γ : GName} {rb0 rb : MachineRegs}
    {st st2 : Pure.MallocngState}
    {m grpAddr : BitVec 64}
    {req mapPages physBudget slotsBudget physAfterAm slotsAfterAm stackNeed : Nat}
    {retiredIds : List Nat} {fastOnly : Bool}
    (hpl : MallocngPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeps : ctx ⊢ deps.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 224 ≤ stackNeed ∧ stackNeed ≤ rb0.sp.toNat)
    (hf : MallocImplFrame rb0 rb)
    (hreq_lo : Pure.MMAP_THRESHOLD ≤ req)
    (hreq_hi : req ≤ Pure.MAX_MALLOC_REQ)
    (hmp_eq : mapPages = Arm64.pageAlignUp (req + 20) / 4096)
    (ham : AllocMetaPostPure (advanceSeqState st) st2 m)
    (hphys_cap_after : 4096 * st2.metaAreas.length +
      ((st.groups.map Pure.GroupDesc.physBytes).sum + mapPages * 4096) +
      physAfterAm ≤ maxHeapPhysInit vg)
    (hstep_out :
      ((st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
        st2.metaAreas.length = st.metaAreas.length ∧
        st2.freeMetaRing.length + st2.availMetaCount + 1 =
          st.freeMetaRing.length + st.availMetaCount ∧
        physAfterAm = physBudget - Arm64.pageAlignUp (req + 20) ∧
        slotsAfterAm = slotsBudget - vmaTokenSlotCost vg (Arm64.pageAlignUp (req + 20))) ∨
      (fastOnly = false ∧
        st.freeMetaRing = [] ∧
        st.availMetaCount = 0 ∧
        st2.metaAreas.length = st.metaAreas.length + 1 ∧
        st2.freeMetaRing = [] ∧
        st2.availMetaCount = 100 ∧
        physBudget - Arm64.pageAlignUp (req + 20) - 4096 ≤ physAfterAm ∧
        physAfterAm ≤ physBudget - Arm64.pageAlignUp (req + 20) - 4096 ∧
        slotsBudget - (vmaTokenSlotCost vg (Arm64.pageAlignUp (req + 20)) + 2) ≤ slotsAfterAm ∧
        slotsAfterAm ≤ slotsBudget - vmaTokenSlotCost vg (Arm64.pageAlignUp (req + 20))))
    (hgrp_min : MMAP_MIN_ADDR ≤ grpAddr.toNat)
    (hgrp_pg : grpAddr.toNat % PAGE_SIZE = 0)
    (hgrp_va : grpAddr.toNat + mapPages * 4096 ≤ USER_VA_LIMIT)
    (hx0_rb0 : rb0.x0.toNat = req)
    (hx0 : rb.x0 = m)
    (hx19 : rb.x19 = grpAddr)
    (hx20 : rb.x20 = BitVec.ofNat 64 req)
    (hx24 : rb.x24 = Arm64.Obj.pageOf (pl.symAddr "__malloc_lock"))
    (hx25 : rb.x25 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id)) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x244#64)
      (ctx ∗ regsOwn rb ∗
        mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
        ptsTo grpAddr .full (List.replicate (mapPages * 4096) 0#8) ∗
        anonRange grpAddr (mapPages * 4096) ∗
        vmaTokenAt vg grpAddr (mapPages * 4096) ∗
        ptsToU64 m .full 0#64 ∗
        ptsToU64 (m + 8#64) .full 0#64 ∗
        ptsToUninit (m + 16#64) 24 ∗
        allocMetaStateSepAt vg pl st2 physAfterAm slotsAfterAm ∗
        ghostNatMapAuth γ st.allocTable ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        sepList (groupSepAt vg) st.groups)
      (mmapOpenZeroIdRetPostAt vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastOnly) := by
  have hpow : USER_VA_LIMIT < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by decide : 48 < 64)
  have hmax_req : Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
  have hthr : Pure.MMAP_THRESHOLD = 131052 := rfl
  have hpg_mul : mapPages * 4096 = Arm64.pageAlignUp (req + 20) := by
    rw [hmp_eq]; unfold Arm64.pageAlignUp PAGE_SIZE; omega
  have hmp_ge32 : 32 ≤ mapPages := by
    rw [hmp_eq]; unfold Arm64.pageAlignUp PAGE_SIZE; omega
  have hmp_lt52 : mapPages < 2 ^ 52 := by
    rw [hmp_eq]; unfold Arm64.pageAlignUp PAGE_SIZE; omega
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  let ctxAddr := pl.atomAddr malloc_contextAtom.id
  have hctx_al := hpl.ctx_align
  have hctx_bnd := hpl.ctx_bound
  have hadv_eq :
      (advanceSeqState st).allocTable = st.allocTable ∧
      (advanceSeqState st).groups = st.groups ∧
      (advanceSeqState st).activeRings = st.activeRings ∧
      (advanceSeqState st).usageByClass = st.usageByClass ∧
      (advanceSeqState st).nextGroupId = st.nextGroupId ∧
      (advanceSeqState st).nextAllocId = st.nextAllocId := by
    unfold advanceSeqState
    cases st.seq == 0xff#8 <;>
      exact ⟨by funext aid; rfl, rfl, rfl, rfl, rfl, rfl⟩
  have ham_keep := ham
  have htbl2 := AllocMetaPostPure_allocTable_eq ham
  obtain ⟨hinv2, hinit2, hgrps2, hrings2, husg2, _, _, _, _, hgid2, haid2, hm_nz, hm_al, _, hm_lim,
    hm_carved, hm_not_free, hm_fresh, _, _⟩ := ham
  have hm_bnd_va : m.toNat + 40 ≤ USER_VA_LIMIT := hm_lim
  have hgrp_nz : grpAddr ≠ 0#64 := by
    intro hz; rw [hz] at hgrp_min; simp [MMAP_MIN_ADDR] at hgrp_min
  refine Reaches.bupd_left
    (mmap63_bupd_sep_right (mmap63_bupd_sep_right (mmap63_bupd_sep_right
      (mmap63_bupd_sep_left (mmap63_zero_page_to_slices_zero grpAddr mapPages (by omega) hgrp_va))))) ?_
  have hm_split : ptsToUninit (m + 16#64) 24 =
      (ptsToUninit (m + 16#64) 8 ∗ ptsToUninit (m + 24#64) 4 ∗
        ptsToUninit (m + 28#64) 4 ∗ ptsToUninit (m + 32#64) 8) := by
    rw [show (24 : Nat) = 8 + (4 + (4 + 8)) from rfl,
        ptsToUninit_add (by decide), show (m + 16#64) + BitVec.ofNat 64 8 = m + 24#64 by bv_omega,
        ptsToUninit_add (by decide), show (m + 24#64) + BitVec.ofNat 64 4 = m + 28#64 by bv_omega,
        ptsToUninit_add (by decide), show (m + 28#64) + BitVec.ofNat 64 4 = m + 32#64 by bv_omega]
  have hm16_al : (m + 16#64).toNat % 8 = 0 ∧ (m + 16#64).toNat + 8 ≤ 2 ^ 64 := by bv_omega
  have hm24_al : (m + 24#64).toNat % 4 = 0 ∧ (m + 24#64).toNat + 4 ≤ 2 ^ 64 := by bv_omega
  have hm28_al : (m + 28#64).toNat % 4 = 0 ∧ (m + 28#64).toNat + 4 ≤ 2 ^ 64 := by bv_omega
  have hm32_al : (m + 32#64).toNat % 8 = 0 ∧ (m + 32#64).toNat + 8 ≤ 2 ^ 64 := by bv_omega
  have hga_al8 : grpAddr.toNat % 8 = 0 ∧ grpAddr.toNat + 8 ≤ 2 ^ 64 := by
    change grpAddr.toNat % 4096 = 0 at hgrp_pg
    exact ⟨by omega, by omega⟩
  have hc0c_al : (ctxAddr + 0x0c#64).toNat % 4 = 0 ∧ (ctxAddr + 0x0c#64).toNat + 4 ≤ 2 ^ 64 := by
    dsimp only [ctxAddr]
    have : (pl.atomAddr malloc_contextAtom.id + 0x0c#64).toNat =
        (pl.atomAddr malloc_contextAtom.id).toNat + 12 := by bv_omega
    exact ⟨by omega, by omega⟩
  rw [hm_split]
  unfold allocMetaStateSepAt
  rw [mallocCtxSep_eq_seqFields]
  conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb, hx0, hx19, hx20, hx24, hx25]
  sym_steps 1
  sym_branch hm_cbz
  · exfalso; exact hm_nz (eq_of_beq hm_cbz)
  · sym_steps 1
    rw [hmca, add_pageOf_lo12Of, ← hmca]
    sym_steps 15
    have hflags_eq :
        (((BitVec.ofNat 64 req + 0x1013#64) &&& 0xfffffffffffff000#64) ||| 0xfe0#64) =
          Pure.packMetaFlags 0 true Pure.MMAP_SC mapPages := by
      rw [hmp_eq]; exact mmap63_packMetaFlags_eq hreq_hi
    have hmc_bv :
        BitVec.ofNat 32 st2.mmapCounter + BitVec.truncate 32 1#64 =
          BitVec.ofNat 32 ((st2.mmapCounter + 1) % 2 ^ 32) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    have htr32_0 : BitVec.truncate 32 0#64 = 0#32 := rfl
    rw [hflags_eq, hmc_bv, htr32_0]
    let st2_mc : Pure.MallocngState := { st2 with mmapCounter := (st2.mmapCounter + 1) % 2 ^ 32 }
    have hinv2_mc : Pure.MallocngStateInv st2_mc ∧ st2_mc.allocTable = st2.allocTable := by
      have hinv2' := hinv2
      obtain ⟨_, _, _, _, husg2, hunm2, hbnc2, _⟩ := hinv2'
      exact Pure.updateAuxCounters_inv hinv2 (Nat.mod_lt _ (by decide)) husg2 hunm2 hbnc2
    let g0 : Pure.GroupDesc :=
      { Pure.mkMmap63Group st2_mc m grpAddr mapPages req 0 with
        slots := [.free (some (0#8, 0#16))] }
    have hg0_stride : g0.stride = mapPages * 4096 - 16 := by
      unfold Pure.GroupDesc.stride Pure.groupStride
      dsimp only [g0, Pure.mkMmap63Group, Pure.MMAP_SC]
      simp
    let g0Rest : SepProp :=
      ptsToU64 m .full 0#64 ∗ ptsToU64 (m + 8#64) .full 0#64 ∗
      ptsToU32 (m + 24#64) .full 0#32 ∗ ptsToU32 (m + 28#64) .full 0#32 ∗
      ptsToU64 grpAddr .full m ∗ ptsTo (grpAddr + 8#64) .full [0#8] ∗
      ptsToUninit (grpAddr + 9#64) 3 ∗
      ptsTo (grpAddr + BitVec.ofNat 64 (mapPages * 4096 - 4)) .full [0#8] ∗
      ptsToUninit (grpAddr + BitVec.ofNat 64 (mapPages * 4096 - 4) + 1#64) 3 ∗
      anonRange grpAddr (mapPages * 4096) ∗
      vmaTokenAt vg grpAddr (mapPages * 4096)
    have hg0_rest : g0Rest ⊢ groupSepEnframeRestAt vg g0 0 := by
      dsimp only [g0Rest]
      have hend_eq : 12 + (0 + 1) * g0.stride = mapPages * 4096 - 4 := by rw [hg0_stride]; omega
      have htail_len : mapPages * 4096 - (13 + (0 + 1) * g0.stride) = 3 := by rw [hg0_stride]; omega
      have hmp_pos : 0 < g0.mapPages := by dsimp only [g0, Pure.mkMmap63Group]; omega
      have hg0_slots : g0.slots = [.free (some (0#8, 0#16))] := rfl
      have hg0_meta : g0.metaAddr = m := rfl
      have hg0_grp : g0.groupAddr = grpAddr := rfl
      have hg0_mp : g0.mapPages = mapPages := rfl
      have hg0_last0 : g0.lastIdx = 0 := rfl
      unfold groupSepEnframeRestAt
      simp only [hmp_pos, ↓reduceIte]
      rw [hg0_slots, hg0_meta, hg0_grp, hg0_last0]
      dsimp only [List.zipIdx, List.take, List.drop, List.nil_append, sepList]
      rw [hg0_mp, hend_eq, htail_len, emp_sepConj]
      dsimp only [g0, Pure.mkMmap63Group]
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ ?_)))))
      refine Entails.trans ?_ (sepExists_intro _ 0#8)
      have hand0 : (0#8 : BitVec 8) &&& 0x1f#8 = BitVec.ofNat 8 (0 % 32) := rfl
      rw [hand0]; sep_frame
    refine reaches_bind_regs fun rb_19c hrb_19c => ?_
    have hf_19c : MallocImplFrame rb0 rb_19c := by
      rw [hrb_19c]; exact ⟨hf.sp_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq,
        hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq, hf.d12_eq, hf.d13_eq, hf.d14_eq, hf.d15_eq⟩
    have hfit0 : req + 4 ≤ g0.stride := by
      rw [hg0_stride, hmp_eq]; unfold Arm64.pageAlignUp PAGE_SIZE; omega
    have hrem_lt : (g0.stride - 4) - req < 2 ^ 31 := by
      rw [hg0_stride, hmp_eq]; unfold Arm64.pageAlignUp PAGE_SIZE; omega
    have hva_g0 : g0.groupAddr.toNat + 12 + (g0.lastIdx + 1) * g0.stride ≤ USER_VA_LIMIT := by
      rw [hg0_stride]; dsimp only [g0, Pure.mkMmap63Group]; omega
    let F_enframe : SepProp :=
      mallocCtxSep ctxAddr st2_mc ∗ brkOwn st2_mc.brkStart st2_mc.brkCur ∗ ErrnoOwn ∗
      protNoneRange st2_mc.availMetaAreaBrk (4096 * st2_mc.availMetaAreas) ∗
      sepList (metaAreaSep st2_mc.secret) st2_mc.metaAreas ∗
      sepList (freeMetaNodeSep st2_mc.freeMetaRing) st2_mc.freeMetaRing.zipIdx ∗
      physMem physAfterAm ∗ vaSlotsAt vg slotsAfterAm ∗
      ghostNatMapAuth γ st.allocTable ∗
      sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ sepList (groupSepAt vg) st.groups
    let retPost := mmapOpenZeroIdRetPostAt vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastOnly
    refine Reaches.mono_pre ?_
      (mallocImpl_enframe_19c_zero_at (onExit := onExit) (ctx := ctx) (F := F_enframe) (post := retPost)
        deps (rb0 := rb0) (rb := rb_19c) (stackNeed := stackNeed)
        (g := g0) (req := req) (allocId := st2_mc.nextAllocId)
        hpl hcode hsc_ro hdeps hsp0 ⟨by omega, hsp_bnd.2⟩ hf_19c
        hm_al hm_bnd_va hgrp_nz rfl rfl (by dsimp only [g0, Pure.mkMmap63Group]; omega) hmp_lt52
        (Nat.zero_lt_succ 0) hfit0 hrem_lt hva_g0
        (by rw [hrb_19c]) (by rw [hrb_19c]) (by rw [hrb_19c]; rfl)
        (by rw [hrb_19c]; rfl) (by rw [hrb_19c])
        fun rb' off hcs hr0 hoff255 hfit_off => ?_)
    · have hseq_mc : mallocCtxSeqRest ctxAddr st2_mc = mallocCtxSeqRest ctxAddr st2 := by
        unfold mallocCtxSeqRest mmapCtxHeadSep mmapCtxMidArrSep mmapCtxBouncesSep mmapCtxEndSep
        rfl
      have hunm_mc : mmap63_unmapSeqSep ctxAddr st2_mc.unmapSeq =
          mmap63_unmapSeqSep ctxAddr st2.unmapSeq := rfl
      dsimp only [F_enframe]
      rw [mallocCtxSep_eq_seqFields ctxAddr st2_mc, hseq_mc, hunm_mc]
      refine Entails.trans
        (Q := g0Rest ∗
          (ctx ∗ regsOwn rb_19c ∗ mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
            ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
            ptsToU64 (m + 16#64) .full grpAddr ∗
            ptsToU64 (m + 32#64) .full (Pure.packMetaFlags 0 true Pure.MMAP_SC mapPages) ∗
            ptsTo (grpAddr + 12#64) .full ([0#8, 0#8] ++ leBytes16 0#16) ∗
            ptsTo (grpAddr + 16#64) .full (List.replicate (mapPages * 4096 - 20) 0#8) ∗
            ptsToU32 (ctxAddr + 0x0c#64) .full (BitVec.ofNat 32 st2_mc.mmapCounter) ∗
            mmap63_unmapSeqSep ctxAddr st2.unmapSeq ∗ mmap63_seqByteSep ctxAddr st2_mc.seq ∗
            mallocCtxSeqRest ctxAddr st2 ∗ brkOwn st2_mc.brkStart st2_mc.brkCur ∗ ErrnoOwn ∗
            protNoneRange st2_mc.availMetaAreaBrk (4096 * st2_mc.availMetaAreas) ∗
            sepList (metaAreaSep st2_mc.secret) st2_mc.metaAreas ∗
            sepList (freeMetaNodeSep st2_mc.freeMetaRing) st2_mc.freeMetaRing.zipIdx ∗
            physMem physAfterAm ∗ vaSlotsAt vg slotsAfterAm ∗
            ghostNatMapAuth γ st.allocTable ∗
            sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
            ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ sepList (groupSepAt vg) st.groups))
        (by dsimp only [g0Rest, st2_mc]; sep_frame) ?_
      refine mmap63_sep_apply_left hg0_rest ?_
      dsimp only [g0, Pure.mkMmap63Group]
      sep_frame
    · let newG := Pure.mkMmap63Group st2_mc m grpAddr mapPages req off
      let st3 := Pure.insertMmap63GroupState st2_mc newG
      have hg'_eq : { g0 with slots := g0.slots.set 0 (.userAlloc st2_mc.nextAllocId req off) } = newG :=
        rfl
      have hgrps_mc : st2_mc.groups = st.groups := hgrps2.trans hadv_eq.2.1
      have hphys_ins :
          4096 * st2_mc.metaAreas.length +
            (st2_mc.groups.map Pure.GroupDesc.physBytes).sum + mapPages * 4096 ≤
            Pure.MAX_HEAP_PHYS_INIT := by
        have hm_mc : st2_mc.metaAreas = st2.metaAreas := rfl
        have hmax_le : maxHeapPhysInit vg ≤ Pure.MAX_HEAP_PHYS_INIT := by cases vg <;> decide
        rw [hm_mc, hgrps_mc]; omega
      have hslack_off : mapPages * 4096 - (16 + 16 * off + req + 4) < 4096 := by
        rw [hmp_eq]; unfold Arm64.pageAlignUp PAGE_SIZE; omega
      have hfit_str : 16 * off + req + 4 ≤ Pure.groupStride Pure.MMAP_SC 0 mapPages := by
        simpa [g0, Pure.mkMmap63Group, Pure.GroupDesc.stride] using hfit_off
      obtain ⟨hinv3, hfresh_aid, htbl3⟩ := Pure.insertMmap63Group_inv hinv2_mc.1 hinit2
        hm_nz hm_carved hm_not_free hm_fresh hgrp_nz hgrp_min hgrp_pg hgrp_va
        (by omega) hoff255 hfit_str hslack_off hphys_ins
      let info : Pure.BlockInfo := {
        ptr := newG.slotAddr 0 + BitVec.ofNat 64 (16 * off)
        reqSize := req
        groupId := st2_mc.nextGroupId
        slotIdx := 0
        offUnits := off
        sc := Pure.MMAP_SC
        mapPages := mapPages }
      have htbl_eq : st.allocTable = st2_mc.allocTable := by
        rw [hinv2_mc.2, htbl2, hadv_eq.1]
      have hghost := ghostNatMap_insert (γ := γ) (m := st.allocTable) (k := st2_mc.nextAllocId)
        (Pure.encodeBlockInfo info) (by rw [htbl_eq]; exact hfresh_aid)
      have hptr_eq : g0.slotAddr 0 + BitVec.ofNat 64 (16 * off) = grpAddr + BitVec.ofNat 64 (16 + 16 * off) := by
        unfold Pure.GroupDesc.slotAddr; dsimp only [g0, Pure.mkMmap63Group]
        simp only [Nat.zero_mul, Nat.add_zero]; bv_omega
      let ptr := g0.slotAddr 0 + BitVec.ofNat 64 (16 * off)
      have hptr_tn : ptr.toNat = grpAddr.toNat + (16 + 16 * off) := by
        dsimp only [ptr]; rw [hptr_eq]
        have : 16 + 16 * off < mapPages * 4096 := by rw [hg0_stride] at hfit_off; omega
        bv_omega
      have hptr_nz : ptr ≠ 0#64 := by
        intro hz; have hzn : ptr.toNat = 0 := by rw [hz]; rfl
        have : 0 < MMAP_MIN_ADDR := by decide
        omega
      have hptr_al16 : ptr.toNat % 16 = 0 := by
        change grpAddr.toNat % 4096 = 0 at hgrp_pg; omega
      have hptr_va : ptr.toNat + req ≤ USER_VA_LIMIT := by
        rw [hg0_stride] at hfit_off; omega
      have hptr_64 : ptr.toNat + req ≤ 2 ^ 64 := by omega
      have hsum3 : (st3.groups.map Pure.GroupDesc.physBytes).sum =
          (st.groups.map Pure.GroupDesc.physBytes).sum + mapPages * 4096 := by
        dsimp only [st3, Pure.insertMmap63GroupState]
        rw [List.map_append, List.sum_append, hgrps_mc]
        simp [newG, Pure.mkMmap63Group, Pure.GroupDesc.physBytes]
      have hcap3 :
          4096 * st3.metaAreas.length + (st3.groups.map Pure.GroupDesc.physBytes).sum +
            physAfterAm ≤ maxHeapPhysInit vg := by
        have hm3_eq : st3.metaAreas = st2.metaAreas := rfl
        rw [hm3_eq, hsum3]; exact hphys_cap_after
      have hgrps_sep :
          (sepList (groupSepAt vg) st.groups ∗ groupSepAt vg newG) =
            sepList (groupSepAt vg) st3.groups := by
        dsimp only [st3, Pure.insertMmap63GroupState]
        rw [← hgrps_mc, sepList_append]
        dsimp only [sepList]; rw [sepConj_emp]
      have hctx_ins := mallocCtxSep_insertMmap63 ctxAddr st2_mc newG hinv2_mc.1
      have hgid_eq : st2_mc.nextGroupId = st.nextGroupId := hgid2.trans hadv_eq.2.2.2.2.1
      have haid_eq : st2_mc.nextAllocId = st.nextAllocId := haid2.trans hadv_eq.2.2.2.2.2
      have hstep3 : Mmap63OpenStepAt vg fastOnly req physBudget slotsBudget st st3 newG physAfterAm slotsAfterAm := by
        refine ⟨hinv3, hcap3, ⟨st2, m, grpAddr, off, ham_keep, hmp_eq ▸ rfl, rfl⟩,
          hgid_eq, by dsimp only [st3, Pure.insertMmap63GroupState]; rw [hgid_eq],
          by dsimp only [st3, Pure.insertMmap63GroupState]; rw [haid_eq],
          rfl, rfl, hmp_eq, ?_, ⟨off, by dsimp only [newG, Pure.mkMmap63Group]; rw [haid_eq]⟩,
          by dsimp only [st3, Pure.insertMmap63GroupState]; rw [hgrps_mc],
          hrings2.trans hadv_eq.2.2.1, husg2.trans hadv_eq.2.2.2.1, by cases vg <;> exact hstep_out⟩
        dsimp only [newG, Pure.mkMmap63Group, Pure.GroupDesc.physBytes]; exact hpg_mul
      dsimp only [F_enframe]
      rw [hg'_eq]
      refine Entails.trans
        (mmap63_bupd_sep_right (mmap63_bupd_sep_right (mmap63_bupd_sep_right
          (mmap63_bupd_sep_right (mmap63_bupd_sep_right (mmap63_bupd_sep_right
            (mmap63_bupd_sep_right (mmap63_bupd_sep_right (mmap63_bupd_sep_right
              (mmap63_bupd_sep_right (mmap63_bupd_sep_right (mmap63_bupd_sep_right
                (mmap63_bupd_sep_right (mmap63_bupd_sep_right
                  (mmap63_bupd_sep_left hghost))))))))))))))) ?_
      refine bupd_mono ?_
      rw [← htbl_eq] at htbl3
      rw [← htbl3]
      dsimp only [retPost, mmapOpenZeroIdRetPostAt, mallocImplMmapZeroOpenIdSpecAt]
      refine pure_sepConj_intro_left rfl ?_
      refine Entails.trans ?_ (sepExists_intro _ rb')
      rw [hx0_rb0, hr0]
      have hpure_post : ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
          ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
          Mmap63OpenStepAt vg fastOnly req physBudget slotsBudget st st3 newG physAfterAm slotsAfterAm :=
        ⟨hptr_nz, hptr_al16, hptr_va, hptr_64, hstep3⟩
      have hblk_intro :
          ghostNatMapFrag γ st2_mc.nextAllocId .full (Pure.encodeBlockInfo info) ⊢
            MallocngBlockWithId γ st.nextAllocId ptr req := by
        rw [haid_eq]
        unfold MallocngBlockWithId
        refine Entails.trans ?_ (sepExists_intro _ info)
        have hp_blk : ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
            info.ptr = ptr ∧ info.reqSize = req :=
          ⟨hptr_nz, hptr_al16, hptr_64, rfl, rfl⟩
        sep_frame
      let heapPre : SepProp :=
        ghostNatMapAuth γ st3.allocTable ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
        mallocCtxSep ctxAddr st2_mc ∗ ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        brkOwn st2_mc.brkStart st2_mc.brkCur ∗ ErrnoOwn ∗
        protNoneRange st2_mc.availMetaAreaBrk (4096 * st2_mc.availMetaAreas) ∗
        sepList (metaAreaSep st2_mc.secret) st2_mc.metaAreas ∗
        sepList (freeMetaNodeSep st2_mc.freeMetaRing) st2_mc.freeMetaRing.zipIdx ∗
        (sepList (groupSepAt vg) st.groups ∗ groupSepAt vg newG) ∗
        physMem physAfterAm ∗ vaSlotsAt vg slotsAfterAm
      have hheap_open : heapPre ⊢ mmapOpenHeapSepAt vg γ pl st3 retiredIds physAfterAm slotsAfterAm := by
        dsimp only [heapPre, mmapOpenHeapSepAt]
        unfold allocMetaStateSepAt
        rw [hgrps_sep, ← hctx_ins]
        dsimp only [st3, Pure.insertMmap63GroupState]
        sep_frame
      refine Entails.trans
        (Q := ghostNatMapFrag γ st2_mc.nextAllocId .full (Pure.encodeBlockInfo info) ∗
          (heapPre ∗ (regsOwn rb' ∗ StackBelow rb0.sp stackNeed ∗
            ptsTo ptr .full (List.replicate req 0#8))))
        (by dsimp only [heapPre]; sep_frame) ?_
      refine mmap63_sep_apply_left hblk_intro ?_
      refine Entails.trans
        (Q := heapPre ∗
          (MallocngBlockWithId γ st.nextAllocId ptr req ∗ regsOwn rb' ∗
            StackBelow rb0.sp stackNeed ∗ ptsTo ptr .full (List.replicate req 0#8)))
        (by dsimp only [heapPre]; sep_perm) ?_
      refine mmap63_sep_apply_left hheap_open ?_
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro _ st3))))
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro _ newG))))
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro _ physAfterAm))))
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro _ slotsAfterAm))))
      sep_frame

/-! ## 3. Open-State & Closed-Heap `0x1e0 .. 0x454` Individual-`mmap` Path -/

/-- Zero-preserving ID-exposing open-state `0x1e0 .. 0x454` individual-`mmap` (`sc = 63`) allocator
    path for `MMAP_THRESHOLD ≤ req ≤ maxMmapSlotReqAt vg` at `VaGranularity` `vg`, in both
    standard-budget (`fastOnly = false`) and zero-overhead fast-meta (`fastOnly = true`) modes. -/
theorem mallocImpl_mmap_1e0_zero_id_open_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)}
    {secureByte : BitVec 8}
    {γ : GName} {rb0 rb : MachineRegs}
    {st : Pure.MallocngState} {retiredIds : List Nat}
    {req physBudget slotsBudget stackNeed : Nat}
    (fastOnly : Bool := false)
    (hpl : MallocngPlacement pl)
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 224 ≤ stackNeed ∧ stackNeed ≤ rb0.sp.toNat)
    (hf : MallocImplFrame rb0 rb)
    (hinv : Pure.MallocngStateInv st)
    (hreq_lo : Pure.MMAP_THRESHOLD ≤ req)
    (hreq_hi : req ≤ maxMmapSlotReqAtBudget vg slotsBudget)
    (hphys_cap : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg)
    (hbudget : match fastOnly with
      | false => Pure.mallocPhysCost req ≤ physBudget ∧ Pure.mallocSlotsCost req ≤ slotsBudget ∧
          metaShiftGuardAt vg st 0
      | true => (st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
          Arm64.pageAlignUp (req + 20) ≤ physBudget ∧ 2 ≤ slotsBudget)
    (hx0_rb0 : rb0.x0.toNat = req)
    (hx20 : rb.x20 = BitVec.ofNat 64 req) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x1e0#64)
      (ctx ∗ regsOwn rb ∗
        mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
        mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget)
      (mmapOpenZeroIdRetPostAt vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastOnly) := by
  have hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  have hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  have hdeps : ctx ⊢ deps.Ctx :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  have hlibc_ctx : ctx ⊢ LibcPostInitCtx (pl.symAddr "__libc") auxvPtr secureByte :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx MallocngLibcAuxvCtx; sep_frame)
  have hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] :=
    Entails.trans hlibc_ctx need_locks_zero_of_libcCtx
  let pgLen := Arm64.pageAlignUp (req + 20)
  let mapPages := pgLen / 4096
  let slotCost := vmaTokenSlotCost vg pgLen
  have hpow : USER_VA_LIMIT < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by decide : 48 < 64)
  have hreq_slot_hi : req ≤ maxMmapSlotReqAt vg :=
    Nat.le_trans hreq_hi (maxMmapSlotReqAtBudget_le_maxMmapSlotReqAt vg slotsBudget)
  have hreq_max : req ≤ Pure.MAX_MALLOC_REQ := Nat.le_trans hreq_slot_hi (maxMmapSlotReqAt_le_max vg)
  have hmax_req : Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
  have hthr : Pure.MMAP_THRESHOLD = 131052 := rfl
  have hcost_p : Pure.mallocPhysCost req = pgLen + 16384 := by
    unfold Pure.mallocPhysCost; simp only [Nat.not_lt.mpr hreq_lo, ↓reduceIte]; rfl
  have hcost_s : Pure.mallocSlotsCost req = 12 := by
    unfold Pure.mallocSlotsCost; simp only [Nat.not_lt.mpr hreq_lo, ↓reduceIte]
  have hpg_mul : mapPages * 4096 = pgLen := by
    dsimp only [mapPages, pgLen]; unfold Arm64.pageAlignUp PAGE_SIZE; omega
  have hpg_le_pb : pgLen ≤ physBudget := by
    cases fastOnly
    · dsimp only at hbudget; have := hbudget.1; omega
    · exact hbudget.2.1
  have h2_le_sb : 2 ≤ slotsBudget := by
    cases fastOnly
    · dsimp only at hbudget; have := hbudget.2.1; omega
    · exact hbudget.2.2
  have hva_guard : largeVaReserveGuardAt vg pgLen slotsBudget :=
    largeVaReserveGuardAt_of_le_maxMmapSlotReqAtBudget hreq_hi
  have hslot_le_sb : slotCost ≤ slotsBudget :=
    vmaTokenSlotCost_le_of_guard h2_le_sb hva_guard
  have hslot_le6 : slotCost ≤ 6 := vmaTokenSlotCost_le_six vg pgLen
  have hres_le_sb : vg.largeMmapReserve pgLen ≤ (slotsBudget - slotCost) + slotCost := by
    rw [Nat.sub_add_cancel hslot_le_sb]
    exact largeMmapReserve_le_of_guard (by omega) hva_guard
  have hphys_split : physMem physBudget = (physMem pgLen ∗ physMem (physBudget - pgLen)) := by
    conv => lhs; rw [show physBudget = pgLen + (physBudget - pgLen) by omega]
    rw [physMem_add]
  have hslots_eq : vaSlotsAt vg slotsBudget =
      vaSlotsAt vg ((slotsBudget - slotCost) +
        vmaTokenSlotCost vg (Arm64.pageAlignUp (BitVec.ofNat 64 (req + 20)).toNat)) := by
    have hlen_tn0 : (BitVec.ofNat 64 (req + 20)).toNat = req + 20 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : req + 20 < 2 ^ 64)]
    rw [hlen_tn0, Nat.sub_add_cancel hslot_le_sb]
  let sp' := rb0.sp - 0x50#64
  have hsp'_al : sp'.toNat % 16 = 0 := sp_sub80_al16 hsp0 (by omega)
  have hlen_bv : BitVec.ofNat 64 req + 0x14#64 = BitVec.ofNat 64 (req + 20) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hlen_tn : (BitVec.ofNat 64 (req + 20)).toNat = req + 20 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : req + 20 < 2 ^ 64)]
  have hpg_slot : Arm64.pageAlignUp (req + 20) ≤ vg.maxLargeVmaBytes := by
    cases vg with
    | gib64 =>
      change Arm64.pageAlignUp (req + 20) ≤ 2 ^ 36
      unfold Arm64.pageAlignUp PAGE_SIZE; omega
    | gib2 =>
      change Arm64.pageAlignUp (req + 20) ≤ 2 ^ 31
      have hmax2 : maxMmapSlotReqAt .gib2 = 2 ^ 31 - 4096 := rfl
      unfold Arm64.pageAlignUp PAGE_SIZE; omega
    | gib1 =>
      change Arm64.pageAlignUp (req + 20) ≤ 2 ^ 30 + 2 ^ 17
      have hmax1 : maxMmapSlotReqAt .gib1 = 2 ^ 30 + 2 ^ 17 - 4096 := rfl
      unfold Arm64.pageAlignUp PAGE_SIZE; omega
    | mib512 =>
      change Arm64.pageAlignUp (req + 20) ≤ 2 ^ 29
      have hmax512 : maxMmapSlotReqAt .mib512 = 2 ^ 29 - 4096 := rfl
      unfold Arm64.pageAlignUp PAGE_SIZE; omega
    | mib256 =>
      change Arm64.pageAlignUp (req + 20) ≤ 2 ^ 28 + 2 ^ 17
      have hmax3 : maxMmapSlotReqAt .mib256 = 2 ^ 28 + 2 ^ 17 - 4096 := rfl
      unfold Arm64.pageAlignUp PAGE_SIZE; omega
    | mib64 =>
      change Arm64.pageAlignUp (req + 20) ≤ 2 ^ 28 + 2 ^ 17
      have hmax4 : maxMmapSlotReqAt .mib64 = 2 ^ 28 + 2 ^ 17 - 4096 := rfl
      unfold Arm64.pageAlignUp PAGE_SIZE; omega
  have hmmap_ok : AbiCallOk onExit (pl.symAddr "__mmap") ctx
      (VerifiedLibraries.MuslRust.mmapAnonRwZeroVmaLargeSpecAt vg (slotsBudget - slotCost)) := by
    rw [hpl.sym_mmap_alias]
    exact AbiCallOk.mono_ctx hdeps (deps.mmap_anon_rw_zero_vma_large_ok (slotsBudget - slotCost))
  have hven_mmap := hpl.ven_mi_mmap
  unfold mmapOpenHeapSepAt allocMetaStateSepAt
  rw [hphys_split, hslots_eq]
  have hpg_arg : pgLen = Arm64.pageAlignUp (BitVec.ofNat 64 (req + 20)).toNat := by rw [hlen_tn]
  unfold mallocImplStackSep
  conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb, hf.sp_eq, hx20]
  sym_steps 7
  rw [hlen_bv]
  have hmmap_pre :
      True ∧
      0 < (BitVec.ofNat 64 (req + 20)).toNat ∧
      Arm64.pageAlignUp (BitVec.ofNat 64 (req + 20)).toNat ≤ vg.maxLargeVmaBytes ∧
      vg.largeMmapReserve (Arm64.pageAlignUp (BitVec.ofNat 64 (req + 20)).toNat) ≤
        (slotsBudget - slotCost) + vmaTokenSlotCost vg (Arm64.pageAlignUp (BitVec.ofNat 64 (req + 20)).toNat) ∧
      BitVec.truncate 32 3#64 = 3#32 ∧
      (BitVec.truncate 32 34#64 = 34#32 ∨ BitVec.truncate 32 34#64 = 131106#32) ∧
      BitVec.truncate 32 18446744073709551615#64 = 4294967295#32 ∧
      True := by
    rw [hlen_tn]; exact ⟨trivial, by omega, hpg_slot, hres_le_sb, rfl, Or.inl rfl, rfl, trivial⟩
  rw [hpg_arg]
  sym_call hmmap_ok
  rw [← hpg_arg]
  refine Reaches.assert_pure (φ := MMAP_MIN_ADDR ≤ rb_ret.x0.toNat ∧
      rb_ret.x0.toNat % PAGE_SIZE = 0 ∧
      rb_ret.x0.toNat + pgLen ≤ USER_VA_LIMIT) (by sep_frame) ?_
  rintro ⟨hgrp_min, hgrp_pg, hgrp_va⟩
  let grpAddr := rb_ret.x0
  apply Reaches.dupl_pers
  have hlibc3_bnd : (pl.symAddr "__libc" + 3#64).toNat + 1 ≤ 2 ^ 64 := by
    have := hpl.libc_bound; bv_omega
  refine Reaches.mono_pre (sepConj_mono_left _ hnl0) ?_
  sym_steps 2
  sym_branch hcmn
  · exfalso
    have hlt : grpAddr.toNat + 1 < 2 ^ 64 := by
      dsimp only [grpAddr, pgLen] at hgrp_va ⊢
      have : 1 ≤ Arm64.pageAlignUp (req + 20) := by unfold Arm64.pageAlignUp PAGE_SIZE; omega
      omega
    have hadd_nz : grpAddr + 1#64 ≠ 0#64 := by
      intro hz; have hzn : (grpAddr + 1#64).toNat = 0 := by rw [hz]; rfl
      rw [BitVec.toNat_add] at hzn
      change (grpAddr.toNat + 1) % 2 ^ 64 = 0 at hzn
      rw [Nat.mod_eq_of_lt hlt] at hzn; omega
    exact absurd (eq_of_beq hcmn) hadd_nz
  · sym_steps 5
    refine reaches_bind_regs fun rb_224 hrb_224 => ?_
    have hf_224 : MallocImplFrame rb0 rb_224 := by
      rw [hrb_224]; exact ⟨rfl, hf.x26_eq, hf.x27_eq, hf.x28_eq,
        hcs.d8_eq.trans hf.d8_eq, hcs.d9_eq.trans hf.d9_eq,
        hcs.d10_eq.trans hf.d10_eq, hcs.d11_eq.trans hf.d11_eq,
        hcs.d12_eq.trans hf.d12_eq, hcs.d13_eq.trans hf.d13_eq,
        hcs.d14_eq.trans hf.d14_eq, hcs.d15_eq.trans hf.d15_eq⟩
    let F_am : SepProp :=
      ptsToU32 (pl.atomAddr malloc_contextAtom.id + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗
      mallocCtxSeqRest (pl.atomAddr malloc_contextAtom.id) st ∗
      brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
      protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
      sepList (metaAreaSep st.secret) st.metaAreas ∗
      sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
      physMem (physBudget - pgLen) ∗ vaSlotsAt vg (slotsBudget - slotCost)
    let F_rest : SepProp :=
      mallocImplStackSep rb0 sp' stackNeed ∗
      ptsTo grpAddr .full (List.replicate pgLen 0#8) ∗ anonRange grpAddr pgLen ∗
      vmaTokenAt vg grpAddr pgLen ∗
      ghostNatMapAuth γ st.allocTable ∗
      sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      sepList (groupSepAt vg) st.groups
    rw [mallocCtxSep_eq_seqFields (pl.atomAddr malloc_contextAtom.id) st]
    refine Reaches.mono_pre
      (P' := ctx ∗ regsOwn rb_224 ∗
        mmap63_unmapSeqSep (pl.atomAddr malloc_contextAtom.id) st.unmapSeq ∗
        mmap63_seqByteSep (pl.atomAddr malloc_contextAtom.id) st.seq ∗ (F_am ∗ F_rest))
      (by dsimp only [F_am, F_rest, mallocImplStackSep, sp', grpAddr, pgLen]; sep_frame) ?_
    refine step_seq_advance_224_to_240 hpl hcode hf_224 fun rb_240 hf_240 h19 h20 _ h24 h25 => ?_
    let st1 := advanceSeqState st
    obtain ⟨hinv1, htbl1, hma1, hgrps1⟩ := advanceSeqState_inv hinv
    have hst1_meta : st1.freeMetaRing = st.freeMetaRing ∧ st1.availMetaCount = st.availMetaCount := by
      dsimp only [st1]; unfold advanceSeqState; cases st.seq == 0xff#8 <;> exact ⟨rfl, rfl⟩
    have hcode_ar : (ctx ∗ anonRange grpAddr pgLen) ⊢
        CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl :=
      Entails.trans (sepConj_elim_left _ _) hcode
    have hven_am := hpl.ven_mi_am
    have hsp_240 : rb_240.sp = sp' := hf_240.sp_eq
    have hsp_240_al : rb_240.sp.toNat % 16 = 0 := by rw [hsp_240]; exact hsp'_al
    refine Reaches.mono_pre
      (P' := allocMetaStateSepAt vg pl st1 (physBudget - pgLen) (slotsBudget - slotCost) ∗ (ctx ∗ regsOwn rb_240 ∗ F_rest))
      (by
        refine Entails.trans
          (Q := (mmap63_unmapSeqSep (pl.atomAddr malloc_contextAtom.id) st1.unmapSeq ∗
            mmap63_seqByteSep (pl.atomAddr malloc_contextAtom.id) st1.seq ∗ F_am) ∗
            (ctx ∗ regsOwn rb_240 ∗ F_rest))
          (by sep_perm) ?_
        exact mmap63_sep_apply_left
          (advanceSeqState_to_allocMetaStateSepAt vg pl st (physBudget - pgLen) (slotsBudget - slotCost))
          (Entails.refl _)) ?_
    by_cases hfast : st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount
    · have hfast1 : st1.freeMetaRing ≠ [] ∨ 0 < st1.availMetaCount := by
        rwa [hst1_meta.1, hst1_meta.2]
      have ham_ok : AbiCallOk onExit (pl.symAddr "__malloc_alloc_meta")
          (ctx ∗ anonRange grpAddr pgLen) (allocMetaFastSpecAt vg pl st1 (physBudget - pgLen) (slotsBudget - slotCost)) := by
        rw [hpl.sym_alloc_meta]
        exact AbiCallOk.mono_ctx (Entails.trans (sepConj_elim_left _ _) hctx)
          (malloc_alloc_meta_fast_core_atom_ok_at deps auxvPtr pairs randPtr rand16 secureByte st1
            (physBudget - pgLen) (slotsBudget - slotCost) hpl)
      have ham_cap1 : 4096 * st1.metaAreas.length +
          (st1.groups.map Pure.GroupDesc.physBytes).sum + (physBudget - pgLen) ≤ maxHeapPhysInit vg := by
        rw [hma1, hgrps1]; omega
      have ham_pre : Pure.MallocngStateInv st1 ∧
          (st1.freeMetaRing ≠ [] ∨ 0 < st1.availMetaCount) ∧
          4096 * st1.metaAreas.length +
            (st1.groups.map Pure.GroupDesc.physBytes).sum + (physBudget - pgLen) ≤ maxHeapPhysInit vg :=
        ⟨hinv1, hfast1, ham_cap1⟩
      dsimp only [F_rest, mallocImplStackSep]
      conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb_240, hsp_240]
      sym_call ham_ok
      conv => lhs; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine Reaches.exists_left fun st2 => Reaches.exists_left fun physBudget' =>
        Reaches.exists_left fun slotsBudget' => ?_
      refine Reaches.assert_pure (φ := AllocMetaPostPure st1 st2 rb_ret.x0 ∧
          (physBudget - pgLen) - 4096 ≤ physBudget' ∧ physBudget' ≤ physBudget - pgLen ∧
          (slotsBudget - slotCost) - 2 ≤ slotsBudget' ∧ slotsBudget' ≤ slotsBudget - slotCost ∧
          4096 * st2.metaAreas.length + (st2.groups.map Pure.GroupDesc.physBytes).sum +
            physBudget' ≤ maxHeapPhysInit vg)
        (by sep_frame) ?_
      rintro ⟨ham_post, _, _, _, _, _⟩
      refine Reaches.assert_pure
        (φ := AllocMetaStepOutcome true st1 st2 (physBudget - pgLen) (slotsBudget - slotCost) physBudget' slotsBudget')
        (by sep_frame) ?_
      intro hout
      rcases hout with ⟨_, hma2, hcnt2, rfl, rfl⟩ | ⟨hfalse, _⟩
      · have hcs' : CalleeSavedPreserved rb_240 rb_ret := by
          rw [AtomSep.MachineRegs.eta_eq rb_240, hsp_240]; exact hcs
        have hf_244 : MallocImplFrame rb0 rb_ret := MallocImplFrame.of_call hf_240 hcs'
        have hx19_244 : rb_ret.x19 = grpAddr := by rw [hcs'.x19_eq, h19, hrb_224]
        have hx20_244 : rb_ret.x20 = BitVec.ofNat 64 req := by rw [hcs'.x20_eq, h20, hrb_224]
        have hx24_244 : rb_ret.x24 = Arm64.Obj.pageOf (pl.symAddr "__malloc_lock") := by rw [hcs'.x24_eq, h24, hrb_224]
        have hx25_244 : rb_ret.x25 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id) := hcs'.x25_eq.trans h25
        have hcap_after : 4096 * st2.metaAreas.length +
            ((st.groups.map Pure.GroupDesc.physBytes).sum + mapPages * 4096) +
            (physBudget - pgLen) ≤ maxHeapPhysInit vg := by
          rw [hma2, hma1, hpg_mul]; omega
        have hgo_after := step_mmap63_after_am_244_id_open_at (onExit := onExit) (ctx := ctx) deps
          (γ := γ) (rb0 := rb0) (rb := rb_ret) (st := st) (st2 := st2)
          (m := rb_ret.x0) (grpAddr := grpAddr) (req := req) (mapPages := mapPages)
          (physBudget := physBudget) (slotsBudget := slotsBudget)
          (physAfterAm := physBudget - pgLen) (slotsAfterAm := slotsBudget - slotCost)
          (stackNeed := stackNeed) (retiredIds := retiredIds) (fastOnly := fastOnly)
          hpl hcode hsc_ro hdeps hsp0 hsp_bnd hf_244 hreq_lo hreq_max rfl
          ham_post hcap_after
          (Or.inl ⟨hfast, hma2.trans (congrArg List.length hma1),
            by rwa [← hst1_meta.1, ← hst1_meta.2], rfl, rfl⟩)
          hgrp_min hgrp_pg (by rw [hpg_mul]; exact hgrp_va) hx0_rb0 rfl hx19_244 hx20_244 hx24_244 hx25_244
        refine Reaches.mono_pre ?_ hgo_after
        unfold mallocImplStackSep; rw [hpg_mul]
        conv => rhs; rw [AtomSep.MachineRegs.eta_eq rb_ret,
          hcs.x19_eq, hcs.x20_eq, hcs.x21_eq, hcs.x22_eq, hcs.x23_eq, hcs.x24_eq,
          hcs.x25_eq, hcs.x26_eq, hcs.x27_eq, hcs.x28_eq, hcs.x29_eq, hcs.sp_eq]
        sep_frame
      · nomatch hfalse
    · cases fastOnly
      · dsimp only at hbudget
        obtain ⟨hphys_cost, hslots_cost, hmeta_guard⟩ := hbudget
        have hring0 : st.freeMetaRing = [] := Classical.byContradiction fun h => hfast (Or.inl h)
        have hav0 : st.availMetaCount = 0 :=
          Classical.byContradiction fun h => hfast (Or.inr (Nat.pos_of_ne_zero h))
        have ham_ok : AbiCallOk onExit (pl.symAddr "__malloc_alloc_meta")
            (ctx ∗ anonRange grpAddr pgLen)
            (allocMetaSpecAt vg pl st1 (physBudget - pgLen) (slotsBudget - slotCost)) := by
          rw [hpl.sym_alloc_meta]
          exact AbiCallOk.mono_ctx (Entails.trans (sepConj_elim_left _ _) hctx)
            (malloc_alloc_meta_core_atom_ok_at deps auxvPtr pairs randPtr rand16 secureByte
              st1 (physBudget - pgLen) (slotsBudget - slotCost) hpl)
        have ham_cap1 : 4096 * st1.metaAreas.length +
            (st1.groups.map Pure.GroupDesc.physBytes).sum + (physBudget - pgLen) ≤
            maxHeapPhysInit vg := by
          rw [hma1, hgrps1]; omega
        have ham_guard1 : metaShiftGuardAt vg st1 0 :=
          metaShiftGuardAt_mono hmeta_guard (by rw [hma1]; omega)
        have ham_pre : Pure.MallocngStateInv st1 ∧ 16384 ≤ physBudget - pgLen ∧
            4 ≤ slotsBudget - slotCost ∧
            4096 * st1.metaAreas.length +
              (st1.groups.map Pure.GroupDesc.physBytes).sum + (physBudget - pgLen) ≤
              maxHeapPhysInit vg ∧
            metaShiftGuardAt vg st1 0 :=
          ⟨hinv1, by omega, by omega, ham_cap1, ham_guard1⟩
        dsimp only [F_rest, mallocImplStackSep]
        conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb_240, hsp_240]
        sym_call ham_ok
        conv => lhs; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
        refine Reaches.exists_left fun st2 => Reaches.exists_left fun physBudget' =>
          Reaches.exists_left fun slotsBudget' => ?_
        refine Reaches.assert_pure (φ := AllocMetaPostPure st1 st2 rb_ret.x0 ∧
            (physBudget - pgLen) - 4096 ≤ physBudget' ∧ physBudget' ≤ physBudget - pgLen ∧
            (slotsBudget - slotCost) - 2 ≤ slotsBudget' ∧ slotsBudget' ≤ slotsBudget - slotCost ∧
            4096 * st2.metaAreas.length + (st2.groups.map Pure.GroupDesc.physBytes).sum +
              physBudget' ≤ maxHeapPhysInit vg) (by sep_frame) ?_
        rintro ⟨ham_post, hpb_lo, hpb_hi, hsb_lo, hsb_hi, hcap2⟩
        refine Reaches.assert_pure
          (φ := AllocMetaStepOutcome false st1 st2 (physBudget - pgLen) (slotsBudget - slotCost)
            physBudget' slotsBudget') (by sep_frame) ?_
        intro hout
        rcases hout with ⟨hfast1, _⟩ | ⟨_, hma2, hring2, hav2, _, _, _, _⟩
        · exfalso; rw [hst1_meta.1, hst1_meta.2] at hfast1; exact hfast hfast1
        · have hcs' : CalleeSavedPreserved rb_240 rb_ret := by
            rw [AtomSep.MachineRegs.eta_eq rb_240, hsp_240]; exact hcs
          have hf_244 : MallocImplFrame rb0 rb_ret := MallocImplFrame.of_call hf_240 hcs'
          have hx19_244 : rb_ret.x19 = grpAddr := by rw [hcs'.x19_eq, h19, hrb_224]
          have hx20_244 : rb_ret.x20 = BitVec.ofNat 64 req := by rw [hcs'.x20_eq, h20, hrb_224]
          have hx24_244 : rb_ret.x24 = Arm64.Obj.pageOf (pl.symAddr "__malloc_lock") := by rw [hcs'.x24_eq, h24, hrb_224]
          have hx25_244 : rb_ret.x25 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id) := hcs'.x25_eq.trans h25
          let physRem := physBudget - pgLen - 4096
          have hcap_after : 4096 * st2.metaAreas.length +
              ((st.groups.map Pure.GroupDesc.physBytes).sum + mapPages * 4096) +
              physRem ≤ maxHeapPhysInit vg := by
            dsimp only [physRem]; rw [hma2, hma1, hpg_mul]; omega
          have ham_weaken : allocMetaStateSepAt vg pl st2 physBudget' slotsBudget' ⊢
              allocMetaStateSepAt vg pl st2 physRem slotsBudget' := by
            unfold allocMetaStateSepAt; dsimp only [physRem]
            conv => lhs; rw [show physBudget' = (physBudget - pgLen - 4096) +
              (physBudget' - (physBudget - pgLen - 4096)) by omega]
            rw [physMem_add]; sep_frame
          have hgo_after := step_mmap63_after_am_244_id_open_at (onExit := onExit) (ctx := ctx) deps
            (γ := γ) (rb0 := rb0) (rb := rb_ret) (st := st) (st2 := st2)
            (m := rb_ret.x0) (grpAddr := grpAddr) (req := req) (mapPages := mapPages)
            (physBudget := physBudget) (slotsBudget := slotsBudget)
            (physAfterAm := physRem) (slotsAfterAm := slotsBudget')
            (stackNeed := stackNeed) (retiredIds := retiredIds) (fastOnly := false)
            hpl hcode hsc_ro hdeps hsp0 hsp_bnd hf_244 hreq_lo hreq_max rfl
            ham_post hcap_after
            (Or.inr ⟨rfl, hring0, hav0, by rw [hma2, hma1],
              by rw [hring2, hst1_meta.1, hring0], hav2, Nat.le_refl _, Nat.le_refl _,
              by omega, hsb_hi⟩)
            hgrp_min hgrp_pg (by rw [hpg_mul]; exact hgrp_va) hx0_rb0 rfl hx19_244 hx20_244 hx24_244 hx25_244
          refine Reaches.mono_pre ?_ hgo_after
          unfold mallocImplStackSep; rw [hpg_mul]
          conv => rhs; rw [AtomSep.MachineRegs.eta_eq rb_ret,
            hcs.x19_eq, hcs.x20_eq, hcs.x21_eq, hcs.x22_eq, hcs.x23_eq, hcs.x24_eq,
            hcs.x25_eq, hcs.x26_eq, hcs.x27_eq, hcs.x28_eq, hcs.x29_eq, hcs.sp_eq]
          refine Entails.trans
            (Q := allocMetaStateSepAt vg pl st2 physBudget' slotsBudget' ∗
              (ctx ∗ regsOwn _ ∗
                (ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
                  ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
                  ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
                  ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
                  ptsToU64 (sp' + 0x40#64) .full rb0.x25 ∗ ptsToUninit (sp' + 0x48#64) 8 ∗
                  StackBelow sp' (stackNeed - 80)) ∗
                ptsTo grpAddr .full (List.replicate pgLen 0#8) ∗ anonRange grpAddr pgLen ∗
                vmaTokenAt vg grpAddr pgLen ∗ ptsToU64 rb_ret.x0 .full 0#64 ∗
                ptsToU64 (rb_ret.x0 + 8#64) .full 0#64 ∗ ptsToUninit (rb_ret.x0 + 16#64) 24 ∗
                ghostNatMapAuth γ st.allocTable ∗
                sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
                ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
                ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
                sepList (groupSepAt vg) st.groups))
            (by sep_frame) ?_
          refine mmap63_sep_apply_left ham_weaken ?_
          sep_frame
      · exact absurd hbudget.1 hfast

/-- ID-exposing open-state `0x1e0 .. 0x454` individual-`mmap` (`sc = 63`) allocator path for
    `MMAP_THRESHOLD ≤ req ≤ MAX_MALLOC_REQ` at `VaGranularity` `vg`, in both standard-budget
    (`fastOnly = false`) and zero-overhead fast-meta (`fastOnly = true`) modes. -/
theorem mallocImpl_mmap_1e0_id_open_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)}
    {secureByte : BitVec 8}
    {γ : GName} {rb0 rb : MachineRegs}
    {st : Pure.MallocngState} {retiredIds : List Nat}
    {req physBudget slotsBudget stackNeed : Nat}
    (fastOnly : Bool := false)
    (hpl : MallocngPlacement pl)
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 224 ≤ stackNeed ∧ stackNeed ≤ rb0.sp.toNat)
    (hf : MallocImplFrame rb0 rb)
    (hinv : Pure.MallocngStateInv st)
    (hreq_lo : Pure.MMAP_THRESHOLD ≤ req)
    (hreq_hi : req ≤ maxMmapSlotReqAtBudget vg slotsBudget)
    (hphys_cap : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg)
    (hbudget : match fastOnly with
      | false => Pure.mallocPhysCost req ≤ physBudget ∧ Pure.mallocSlotsCost req ≤ slotsBudget ∧
          metaShiftGuardAt vg st 0
      | true => (st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
          Arm64.pageAlignUp (req + 20) ≤ physBudget ∧ 2 ≤ slotsBudget)
    (hx0_rb0 : rb0.x0.toNat = req)
    (hx20 : rb.x20 = BitVec.ofNat 64 req) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x1e0#64)
      (ctx ∗ regsOwn rb ∗
        mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
        mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget)
      (mmapOpenIdRetPostAt vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastOnly) :=
  Reaches.bupd_post
    (Reaches.mono_post
      (mmapOpenZeroIdRetPostAt_to_uninit vg γ pl rb0 st retiredIds physBudget slotsBudget
        stackNeed fastOnly)
      (mallocImpl_mmap_1e0_zero_id_open_ok_at deps fastOnly hpl hctx hsp0 hsp_bnd hf hinv
        hreq_lo hreq_hi hphys_cap hbudget hx0_rb0 hx20))

theorem mallocImpl_mmap_1e0_id_open_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement} (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    {γ : GName} {rb0 rb : MachineRegs} {st : Pure.MallocngState} {retiredIds : List Nat}
    {req physBudget slotsBudget stackNeed : Nat} (fastOnly : Bool := false)
    (hpl : MallocngPlacement pl)
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bnd : 224 ≤ stackNeed ∧ stackNeed ≤ rb0.sp.toNat)
    (hf : MallocImplFrame rb0 rb) (hinv : Pure.MallocngStateInv st)
    (hreq_lo : Pure.MMAP_THRESHOLD ≤ req) (hreq_hi : req ≤ Pure.MAX_MALLOC_REQ)
    (hphys_cap : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ Pure.MAX_HEAP_PHYS_INIT)
    (hbudget : match fastOnly with
      | false => Pure.mallocPhysCost req ≤ physBudget ∧ Pure.mallocSlotsCost req ≤ slotsBudget
      | true => (st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
          Arm64.pageAlignUp (req + 20) ≤ physBudget ∧ 2 ≤ slotsBudget)
    (hx0_rb0 : rb0.x0.toNat = req) (hx20 : rb.x20 = BitVec.ofNat 64 req) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x1e0#64)
      (ctx ∗ regsOwn rb ∗ mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
        mmapOpenHeapSep γ pl st retiredIds physBudget slotsBudget)
      (mmapOpenIdRetPost γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastOnly) := by
  simpa [mmapOpenHeapSepAt_gib64, mmapOpenIdRetPostAt_gib64] using
    mallocImpl_mmap_1e0_id_open_ok_at (γ := γ) (retiredIds := retiredIds)
      deps.toAtGib64.toCore fastOnly hpl
      (Entails.trans hctx (MallocngCodeRodataCtx_to_core pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)) hsp0 hsp_bnd hf hinv
      hreq_lo hreq_hi hphys_cap
      (by cases fastOnly; exact ⟨hbudget.1, hbudget.2, trivial⟩; exact hbudget)
      hx0_rb0 hx20

/--Granularity-parameterized open-state `0x1e0 .. 0x454` individual-`mmap` (`sc = 63`) path
    (existential `MallocngBlock` wrapper around `mallocImpl_mmap_1e0_id_open_ok_at`). -/
theorem mallocImpl_mmap_1e0_open_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement} (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    {γ : GName} {rb0 rb : MachineRegs} {st : Pure.MallocngState} {retiredIds : List Nat}
    {req physBudget slotsBudget stackNeed : Nat} (fastOnly : Bool := false)
    (hpl : MallocngPlacement pl)
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bnd : 224 ≤ stackNeed ∧ stackNeed ≤ rb0.sp.toNat)
    (hf : MallocImplFrame rb0 rb) (hinv : Pure.MallocngStateInv st)
    (hreq_lo : Pure.MMAP_THRESHOLD ≤ req) (hreq_hi : req ≤ maxMmapSlotReqAtBudget vg slotsBudget)
    (hphys_cap : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg)
    (hbudget : match fastOnly with
      | false => Pure.mallocPhysCost req ≤ physBudget ∧ Pure.mallocSlotsCost req ≤ slotsBudget ∧
          metaShiftGuardAt vg st 0
      | true => (st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
          Arm64.pageAlignUp (req + 20) ≤ physBudget ∧ 2 ≤ slotsBudget)
    (hx0_rb0 : rb0.x0.toNat = req) (hx20 : rb.x20 = BitVec.ofNat 64 req) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x1e0#64)
      (ctx ∗ regsOwn rb ∗ mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
        mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget)
      (mmapOpenRetPostAt vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastOnly) :=
  Reaches.mono_post (mmapOpenIdRetPostAt_to_open vg γ pl rb0 st retiredIds physBudget slotsBudget
    stackNeed fastOnly)
    (mallocImpl_mmap_1e0_id_open_ok_at deps fastOnly hpl hctx hsp0 hsp_bnd hf hinv hreq_lo hreq_hi
      hphys_cap hbudget hx0_rb0 hx20)

theorem mallocImpl_mmap_1e0_open_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement} (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    {γ : GName} {rb0 rb : MachineRegs} {st : Pure.MallocngState} {retiredIds : List Nat}
    {req physBudget slotsBudget stackNeed : Nat} (fastOnly : Bool := false)
    (hpl : MallocngPlacement pl)
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bnd : 224 ≤ stackNeed ∧ stackNeed ≤ rb0.sp.toNat)
    (hf : MallocImplFrame rb0 rb) (hinv : Pure.MallocngStateInv st)
    (hreq_lo : Pure.MMAP_THRESHOLD ≤ req) (hreq_hi : req ≤ Pure.MAX_MALLOC_REQ)
    (hphys_cap : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ Pure.MAX_HEAP_PHYS_INIT)
    (hbudget : match fastOnly with
      | false => Pure.mallocPhysCost req ≤ physBudget ∧ Pure.mallocSlotsCost req ≤ slotsBudget
      | true => (st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
          Arm64.pageAlignUp (req + 20) ≤ physBudget ∧ 2 ≤ slotsBudget)
    (hx0_rb0 : rb0.x0.toNat = req) (hx20 : rb.x20 = BitVec.ofNat 64 req) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x1e0#64)
      (ctx ∗ regsOwn rb ∗ mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
        mmapOpenHeapSep γ pl st retiredIds physBudget slotsBudget)
      (mmapOpenRetPost γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastOnly) := by
  simpa [mmapOpenHeapSepAt_gib64, mmapOpenRetPostAt_gib64] using
    mallocImpl_mmap_1e0_open_ok_at (γ := γ) (retiredIds := retiredIds)
      deps.toAtGib64.toCore fastOnly hpl
      (Entails.trans hctx (MallocngCodeRodataCtx_to_core pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)) hsp0 hsp_bnd hf hinv
      hreq_lo hreq_hi hphys_cap
      (by cases fastOnly; exact ⟨hbudget.1, hbudget.2, trivial⟩; exact hbudget)
      hx0_rb0 hx20

theorem mallocImpl_mmap_1e0_fast_open_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement} (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    {γ : GName} {rb0 rb : MachineRegs} {st : Pure.MallocngState} {retiredIds : List Nat}
    {req physBudget slotsBudget stackNeed : Nat}
    (hpl : MallocngPlacement pl)
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bnd : 224 ≤ stackNeed ∧ stackNeed ≤ rb0.sp.toNat)
    (hf : MallocImplFrame rb0 rb) (hinv : Pure.MallocngStateInv st)
    (hfast : st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount)
    (hreq_lo : Pure.MMAP_THRESHOLD ≤ req) (hreq_hi : req ≤ maxMmapSlotReqAtBudget vg slotsBudget)
    (hphys : Arm64.pageAlignUp (req + 20) ≤ physBudget) (hslots : 2 ≤ slotsBudget)
    (hphys_cap : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg)
    (hx0_rb0 : rb0.x0.toNat = req) (hx20 : rb.x20 = BitVec.ofNat 64 req) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x1e0#64)
      (ctx ∗ regsOwn rb ∗ mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
        mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget)
      (mmapOpenRetPostAt vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed true) :=
  mallocImpl_mmap_1e0_open_ok_at deps true hpl hctx hsp0 hsp_bnd hf hinv hreq_lo hreq_hi hphys_cap
    ⟨hfast, hphys, hslots⟩ hx0_rb0 hx20

/-- Fast-meta zero-overhead (`freeMetaRing ≠ [] ∨ 0 < availMetaCount`) open-state `0x1e0 .. 0x454`
    individual-`mmap` path, requiring only `pageAlignUp (req + 20) ≤ physBudget` and `2 ≤ slotsBudget`. -/
theorem mallocImpl_mmap_1e0_fast_open_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)}
    {secureByte : BitVec 8}
    {γ : GName} {rb0 rb : MachineRegs}
    {st : Pure.MallocngState} {retiredIds : List Nat}
    {req physBudget slotsBudget stackNeed : Nat}
    (hpl : MallocngPlacement pl)
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 224 ≤ stackNeed ∧ stackNeed ≤ rb0.sp.toNat)
    (hf : MallocImplFrame rb0 rb)
    (hinv : Pure.MallocngStateInv st)
    (hfast : st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount)
    (hreq_lo : Pure.MMAP_THRESHOLD ≤ req)
    (hreq_hi : req ≤ Pure.MAX_MALLOC_REQ)
    (hphys : Arm64.pageAlignUp (req + 20) ≤ physBudget)
    (hslots : 2 ≤ slotsBudget)
    (hphys_cap : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ Pure.MAX_HEAP_PHYS_INIT)
    (hx0_rb0 : rb0.x0.toNat = req)
    (hx20 : rb.x20 = BitVec.ofNat 64 req) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x1e0#64)
      (ctx ∗ regsOwn rb ∗
        mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
        mmapOpenHeapSep γ pl st retiredIds physBudget slotsBudget)
      (mmapOpenRetPost γ pl rb0 st retiredIds physBudget slotsBudget stackNeed true) :=
  mallocImpl_mmap_1e0_open_ok deps true hpl hctx hsp0 hsp_bnd hf hinv hreq_lo hreq_hi hphys_cap
    ⟨hfast, hphys, hslots⟩ hx0_rb0 hx20

/-- Granularity-parameterized top-level `0x1e0 .. 0x454` individual-`mmap` (`sc = 63`) allocator
    path for `MMAP_THRESHOLD ≤ req ≤ MAX_MALLOC_REQ` (closed `MallocngHeapAt vg` corollary). -/
theorem mallocImpl_mmap_1e0_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    {γ : GName} {rb0 rb : MachineRegs} {req physAvail slotsAvail stackNeed : Nat}
    (hpl : MallocngPlacement pl)
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bnd : 224 ≤ stackNeed ∧ stackNeed ≤ rb0.sp.toNat)
    (hf : MallocImplFrame rb0 rb) (hreq_lo : Pure.MMAP_THRESHOLD ≤ req)
    (hreq_hi : req ≤ maxMmapSlotReqAt vg)
    (hphys_cost : Pure.mallocPhysCost req ≤ physAvail)
    (hslots_cost : Pure.mallocSlotsCost req ≤ slotsAvail)
    (hx0_rb0 : rb0.x0.toNat = req) (hx20 : rb.x20 = BitVec.ofNat 64 req)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      metaShiftGuardAt vg st 0 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega)
    (hva_guard : largeVaReserveGuardAt vg (Arm64.pageAlignUp (req + 20)) slotsAvail := by
        simp only [largeVaReserveGuardAt_gib64, largeVaReserveGuardAt_gib2,
          largeVaReserveGuardAt_gib1, largeVaReserveGuardAt_mib512,
          largeVaReserveGuardAt_mib256, largeVaReserveGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x1e0#64)
      (ctx ∗ regsOwn rb ∗ mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
        MallocngHeapAt vg γ pl physAvail slotsAvail)
      (fun retPc =>
        ⌜retPc = rb0.x30⌝ ∗
        ∃ₛ rb' : MachineRegs,
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp stackNeed ∗
          (mallocNonOomSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ)
            physAvail slotsAvail stackNeed).post rb0 rb') := by
  conv => lhs; unfold MallocngHeapAt; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun st => Reaches.exists_left fun physExtra =>
    Reaches.exists_left fun slotsExtra => Reaches.exists_left fun retiredIds => ?_
  refine Reaches.assert_pure (φ := Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + physExtra ≤ maxHeapPhysInit vg) (by sep_frame) ?_
  rintro ⟨hinv, hphys_cap⟩
  have hreq_hi' : req ≤ maxMmapSlotReqAtBudget vg (slotsAvail + slotsExtra) :=
    le_maxMmapSlotReqAtBudget_of_guard hreq_hi
      (largeVaReserveGuardAt_mono hva_guard (Nat.le_refl _) (Nat.le_add_right _ _))
  have hopen := mallocImpl_mmap_1e0_open_ok_at (vg := vg) (onExit := onExit) (ctx := ctx) deps false
    (γ := γ) (rb0 := rb0) (rb := rb) (st := st) (retiredIds := retiredIds)
    (req := req) (physBudget := physAvail + physExtra) (slotsBudget := slotsAvail + slotsExtra)
    (stackNeed := stackNeed) hpl hctx hsp0 hsp_bnd hf hinv hreq_lo hreq_hi'
    (by omega) ⟨by omega, by omega, hmeta_guard st physExtra hinv hphys_cap⟩ hx0_rb0 hx20
  refine Reaches.mono_pre
    (show _ ⊢ ctx ∗ regsOwn rb ∗ mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
        mmapOpenHeapSepAt vg γ pl st retiredIds (physAvail + physExtra) (slotsAvail + slotsExtra) by
      unfold mmapOpenHeapSepAt allocMetaStateSepAt; sep_frame) ?_
  refine Reaches.mono_post (fun retPc => ?_) hopen
  dsimp only [mmapOpenRetPostAt, mallocImplMmapOpenSpecAt, mallocNonOomSpec]
  refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
  refine sepExists_elim fun st' => sepExists_elim fun newG =>
    sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
  refine pure_sepConj_elim_left fun ⟨hptr_nz, hptr_al16, hptr_va, hptr_64, hstep⟩ => ?_
  have hout := Mmap63OpenStepAt.slot_outcome hstep
  obtain ⟨hinv', hcap', _⟩ := hstep
  have hrem_le : physAvail - Pure.mallocPhysCost rb0.x0.toNat ≤ physRem ∧
      slotsAvail - Pure.mallocSlotsCost rb0.x0.toNat ≤ slotsRem := by
    have hcost_p : Pure.mallocPhysCost req = Arm64.pageAlignUp (req + 20) + 16384 := by
      unfold Pure.mallocPhysCost; simp only [Nat.not_lt.mpr hreq_lo, ↓reduceIte]; rfl
    have hcost_s : Pure.mallocSlotsCost req = 12 := by
      unfold Pure.mallocSlotsCost; simp only [Nat.not_lt.mpr hreq_lo, ↓reduceIte]
    have hsc_le6 : vmaTokenSlotCost vg (Arm64.pageAlignUp (req + 20)) ≤ 6 :=
      vmaTokenSlotCost_le_six vg (Arm64.pageAlignUp (req + 20))
    rw [hx0_rb0] at hout ⊢
    rcases hout with ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, hpb_lo, _, hsb_lo, _⟩ <;> omega
  have hheap_fold : mmapOpenHeapSepAt vg γ pl st' retiredIds physRem slotsRem ⊢
      MallocngHeapAt vg γ pl (physAvail - Pure.mallocPhysCost rb0.x0.toNat)
        (slotsAvail - Pure.mallocSlotsCost rb0.x0.toNat) := by
    unfold mmapOpenHeapSepAt allocMetaStateSepAt MallocngHeapAt
    refine Entails.trans ?_ (sepExists_intro _ st')
    refine Entails.trans ?_ (sepExists_intro _ (physRem - (physAvail - Pure.mallocPhysCost rb0.x0.toNat)))
    refine Entails.trans ?_ (sepExists_intro _ (slotsRem - (slotsAvail - Pure.mallocSlotsCost rb0.x0.toNat)))
    refine Entails.trans ?_ (sepExists_intro _ retiredIds)
    rw [show (physAvail - Pure.mallocPhysCost rb0.x0.toNat) +
          (physRem - (physAvail - Pure.mallocPhysCost rb0.x0.toNat)) = physRem by omega,
        show (slotsAvail - Pure.mallocSlotsCost rb0.x0.toNat) +
          (slotsRem - (slotsAvail - Pure.mallocSlotsCost rb0.x0.toNat)) = slotsRem by omega]
    have hp_hp : Pure.MallocngStateInv st' ∧
        4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum +
          (physAvail - Pure.mallocPhysCost rb0.x0.toNat) +
          (physRem - (physAvail - Pure.mallocPhysCost rb0.x0.toNat)) ≤
          maxHeapPhysInit vg := ⟨hinv', by omega⟩
    sep_frame
  have hp_post : rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
      rb'.x0.toNat + rb0.x0.toNat ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + rb0.x0.toNat ≤ 2 ^ 64 :=
    ⟨hptr_nz, hptr_al16, hptr_va, hptr_64⟩
  refine Entails.trans
    (Q := mmapOpenHeapSepAt vg γ pl st' retiredIds physRem slotsRem ∗
      (ptsToUninit rb'.x0 rb0.x0.toNat ∗ MallocngBlock γ rb'.x0 rb0.x0.toNat))
    (by sep_perm) ?_
  refine mmap63_sep_apply_left hheap_fold ?_
  sep_frame

/-- Top-level `0x1e0 .. 0x454` individual-`mmap` (`sc = 63`) allocator path for
    `MMAP_THRESHOLD ≤ req ≤ MAX_MALLOC_REQ` (closed `MallocngHeap` corollary). -/
theorem mallocImpl_mmap_1e0 {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement} (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    {γ : GName} {rb0 rb : MachineRegs} {req physAvail slotsAvail stackNeed : Nat}
    (hpl : MallocngPlacement pl)
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bnd : 224 ≤ stackNeed ∧ stackNeed ≤ rb0.sp.toNat)
    (hf : MallocImplFrame rb0 rb) (hreq_lo : Pure.MMAP_THRESHOLD ≤ req)
    (hreq_hi : req ≤ Pure.MAX_MALLOC_REQ)
    (hphys_cost : Pure.mallocPhysCost req ≤ physAvail)
    (hslots_cost : Pure.mallocSlotsCost req ≤ slotsAvail)
    (hx0_rb0 : rb0.x0.toNat = req) (hx20 : rb.x20 = BitVec.ofNat 64 req) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x1e0#64)
      (ctx ∗ regsOwn rb ∗ mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
        MallocngHeap γ pl physAvail slotsAvail)
      (fun retPc =>
        ⌜retPc = rb0.x30⌝ ∗
        ∃ₛ rb' : MachineRegs,
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp stackNeed ∗
          (mallocNonOomSpec (MallocngHeap γ pl) (MallocngBlock γ)
            physAvail slotsAvail stackNeed).post rb0 rb') := by
  simpa [MallocngHeapAt_gib64] using
    mallocImpl_mmap_1e0_at deps.toAtGib64.toCore hpl
      (Entails.trans hctx (MallocngCodeRodataCtx_to_core pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)) hsp0 hsp_bnd hf hreq_lo hreq_hi
      hphys_cost hslots_cost hx0_rb0 hx20

/-! ## 4. Prologue (`0x00 .. 0x38`) & Symbol-Level Open-State `__libc_malloc_impl` (`sc = 63`) -/

private theorem stack80_split_mmap (sp' : BitVec 64) :
    ptsToUninit sp' 80 = (ptsToUninit sp' 16 ∗ ptsToUninit (sp' + 0x10#64) 16 ∗
      ptsToUninit (sp' + 0x20#64) 16 ∗ ptsToUninit (sp' + 0x30#64) 16 ∗
      ptsToUninit (sp' + 0x40#64) 8 ∗ ptsToUninit (sp' + 0x48#64) 8) := by
  have h0 : (80 : Nat) = 16 + (16 + (16 + (16 + (8 + 8)))) := rfl
  rw [h0, ptsToUninit_add (by decide), ptsToUninit_add (by decide),
      ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
  have a1 : (sp' + BitVec.ofNat 64 16) + BitVec.ofNat 64 16 = sp' + 0x20#64 := by rw [BitVec.add_assoc]; rfl
  have a2 : (sp' + 0x20#64) + BitVec.ofNat 64 16 = sp' + 0x30#64 := by rw [BitVec.add_assoc]; rfl
  have a3 : (sp' + 0x30#64) + BitVec.ofNat 64 16 = sp' + 0x40#64 := by rw [BitVec.add_assoc]; rfl
  have a4 : (sp' + 0x40#64) + BitVec.ofNat 64 8 = sp' + 0x48#64 := by rw [BitVec.add_assoc]; rfl
  change (ptsToUninit sp' 16 ∗ ptsToUninit (sp' + 0x10#64) 16 ∗
    ptsToUninit ((sp' + BitVec.ofNat 64 16) + BitVec.ofNat 64 16) 16 ∗
    ptsToUninit (((sp' + BitVec.ofNat 64 16) + BitVec.ofNat 64 16) + BitVec.ofNat 64 16) 16 ∗
    ptsToUninit ((((sp' + BitVec.ofNat 64 16) + BitVec.ofNat 64 16) + BitVec.ofNat 64 16) + BitVec.ofNat 64 16) 8 ∗
    ptsToUninit (((((sp' + BitVec.ofNat 64 16) + BitVec.ofNat 64 16) + BitVec.ofNat 64 16) + BitVec.ofNat 64 16) +
      BitVec.ofNat 64 8) 8) = _
  rw [a1, a2, a3, a4]

private theorem mov_movk_max_req_mmap_eq :
    (0xffffffffffffeffe#64 &&& 0x0000ffffffffffff#64) ||| 0x7fff000000000000#64 = 0x7fffffffffffeffe#64 := by
  apply BitVec.eq_of_toNat_eq; rfl

private theorem mov_movk_thr_mmap_eq :
    (0xffeb#64 &&& 0xffffffff0000ffff#64) ||| 0x10000#64 = 0x1ffeb#64 := by
  apply BitVec.eq_of_toNat_eq; rfl

/-- Generalized `__libc_malloc_impl` prologue stepper (`0x00 .. 0x38`) for any `80 ≤ stackNeed`. -/
theorem step_mallocImpl_prologue_00_to_38 {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx] {pl : LinkPlacement} {rb0 : MachineRegs}
    {req stackNeed : Nat} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_need : 80 ≤ stackNeed) (hsp_bound : stackNeed ≤ rb0.sp.toNat)
    (hx0 : rb0.x0.toNat = req) (_hreq_lo : 1 ≤ req) (hreq_hi : req ≤ Pure.MAX_MALLOC_REQ)
    (hmmap : Pure.MMAP_THRESHOLD ≤ req → ∀ rb1 : MachineRegs, MallocImplFrame rb0 rb1 →
      rb1.x20 = BitVec.ofNat 64 req → Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x1e0#64)
        (ctx ∗ regsOwn rb1 ∗ mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗ F) post)
    (hslot : req < Pure.MMAP_THRESHOLD → ∀ rb1 : MachineRegs, MallocImplFrame rb0 rb1 →
      rb1.x20 = BitVec.ofNat 64 req → Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x3c#64)
        (ctx ∗ regsOwn rb1 ∗ mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗ F) post) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackNeed ∗ F) post := by
  have hx0_bv : rb0.x0 = BitVec.ofNat 64 req := by rw [← hx0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hmax_val : Pure.MAX_MALLOC_REQ ≤ 0x7fffffffffffeffe := by decide
  have hthr_eq : Pure.MMAP_THRESHOLD = 131052 := rfl
  have hsp'_al : (rb0.sp - 80#64).toNat % 16 = 0 := sp_sub80_al16 hsp0 (by omega)
  have hsp_sub : (rb0.sp - 80#64).toNat = rb0.sp.toNat - 80 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 80 ≤ rb0.sp.toNat; omega))]; rfl
  have hsp_lt : (rb0.sp - 80#64).toNat + 80 ≤ 2 ^ 64 := by have := rb0.sp.isLt; omega
  have h40_tn : ((rb0.sp - 80#64) + 0x40#64).toNat = (rb0.sp - 80#64).toNat + 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change (rb0.sp - 80#64).toNat + 64 < 2 ^ 64; omega)]; rfl
  have h40_al : ((rb0.sp - 80#64) + 0x40#64).toNat % 8 = 0 := by omega
  have h40_lt : ((rb0.sp - 80#64) + 0x40#64).toNat + 8 ≤ 2 ^ 64 := by omega
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb0 ∗ (⌜80 ≤ rb0.sp.toNat⌝ ∗ StackBelow (rb0.sp - 80#64) (stackNeed - 80) ∗
      ptsToUninit (rb0.sp - 80#64) 80) ∗ F)
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (stackBelow_alloc hsp_need)))) ?_
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb0 ∗ ptsToUninit (rb0.sp - 80#64) 80 ∗ StackBelow (rb0.sp - 80#64) (stackNeed - 80) ∗ F)
    (by sep_frame) ?_
  rw [stack80_split_mmap (rb0.sp - 80#64)]
  conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb0, hx0_bv]
  sym_steps 5; sym_branch hbhi
  · exfalso
    have hlt_bv : ((0xffffffffffffeffe#64 &&& 0x0000ffffffffffff#64) ||| 0x7fff000000000000#64) <
        BitVec.ofNat 64 req := by simpa using hbhi
    rw [mov_movk_max_req_mmap_eq, BitVec.lt_def] at hlt_bv
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : req < 2 ^ 64)] at hlt_bv; omega
  · sym_steps 8; sym_branch hb_mmap
    · have hlt_bv : ((0xffeb#64 &&& 0xffffffff0000ffff#64) ||| 0x10000#64) < BitVec.ofNat 64 req := by simpa using hb_mmap
      rw [mov_movk_thr_mmap_eq, BitVec.lt_def] at hlt_bv
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : req < 2 ^ 64)] at hlt_bv
      refine reaches_bind_regs fun rb1 hrb1 => Reaches.mono_pre (by unfold mallocImplStackSep ptsToU64; sep_frame)
        (hmmap (by omega) rb1 (by rw [hrb1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (by rw [hrb1]))
    · have hle_bv : ¬ (((0xffeb#64 &&& 0xffffffff0000ffff#64) ||| 0x10000#64) < BitVec.ofNat 64 req) := by simpa using hb_mmap
      rw [mov_movk_thr_mmap_eq, BitVec.lt_def] at hle_bv
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : req < 2 ^ 64)] at hle_bv
      refine reaches_bind_regs fun rb1 hrb1 => Reaches.mono_pre (by unfold mallocImplStackSep ptsToU64; sep_frame)
        (hslot (by omega) rb1 (by rw [hrb1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (by rw [hrb1]))

/-- Core (non-`mremap`, non-`realloc`) zero-preserving ID-exposing open-state symbol-level
    `AbiCallOk` for `__libc_malloc_impl(req)` on `MMAP_THRESHOLD ≤ req ≤ maxMmapSlotReqAt vg`. -/
theorem libc_malloc_impl_mmap_zero_id_core_open_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4880) (fastOnly : Bool := false)
    (hsp_need : 224 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocImplMmapZeroOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastOnly) := by
  rw [hpl.sym_libc_malloc_impl]; apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  change Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id)
    (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackNeed ∗
      (mallocImplMmapZeroOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastOnly).pre rb0)
    (mmapOpenZeroIdRetPostAt vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastOnly)
  have hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  rw [stackBelow_split_bottom (Nat.le_refl stackNeed)]
  refine Reaches.assert_pure (φ := stackNeed ≤ rb0.sp.toNat) (by sep_frame) fun hsp_bound => ?_
  cases fastOnly
  · dsimp only [mallocImplMmapZeroOpenIdSpecAt, mallocImplMmapOpenIdSpecAt]
    refine Reaches.assert_pure
      (φ := Pure.MMAP_THRESHOLD ≤ rb0.x0.toNat ∧ rb0.x0.toNat ≤ maxMmapSlotReqAtBudget vg slotsBudget ∧
        Pure.MallocngStateInv st ∧ Pure.mallocPhysCost rb0.x0.toNat ≤ physBudget ∧
        Pure.mallocSlotsCost rb0.x0.toNat ≤ slotsBudget ∧
        4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
          physBudget ≤ maxHeapPhysInit vg ∧
        metaShiftGuardAt vg st 0)
      (by sep_frame)
      fun ⟨hreq_lo, hreq_hi, hinv, hphys_cost, hslots_cost, hphys_cap, hmeta_guard⟩ => ?_
    have hreq_max : rb0.x0.toNat ≤ Pure.MAX_MALLOC_REQ :=
      Nat.le_trans hreq_hi (maxMmapSlotReqAtBudget_le_max vg slotsBudget)
    have hthr : Pure.MMAP_THRESHOLD = 131052 := rfl
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackNeed ∗
        mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget by sep_frame) ?_
    refine step_mallocImpl_prologue_00_to_38 hcode hsp0 (by omega) hsp_bound rfl (by omega) hreq_max ?_ ?_
    · intro hge rb1 hf1 hx20_1
      exact mallocImpl_mmap_1e0_zero_id_open_ok_at deps false hpl hctx hsp0 ⟨hsp_need, hsp_bound⟩
        hf1 hinv hge hreq_hi hphys_cap ⟨hphys_cost, hslots_cost, hmeta_guard⟩ rfl hx20_1
    · intro hlt; omega
  · dsimp only [mallocImplMmapZeroOpenIdSpecAt, mallocImplMmapOpenIdSpecAt]
    refine Reaches.assert_pure
      (φ := Pure.MMAP_THRESHOLD ≤ rb0.x0.toNat ∧ rb0.x0.toNat ≤ maxMmapSlotReqAtBudget vg slotsBudget ∧
        Pure.MallocngStateInv st ∧ (st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
        Arm64.pageAlignUp (rb0.x0.toNat + 20) ≤ physBudget ∧ 2 ≤ slotsBudget ∧
        4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
          physBudget ≤ maxHeapPhysInit vg)
      (by sep_frame) fun ⟨hreq_lo, hreq_hi, hinv, hfast, hphys, hslots, hphys_cap⟩ => ?_
    have hreq_max : rb0.x0.toNat ≤ Pure.MAX_MALLOC_REQ :=
      Nat.le_trans hreq_hi (maxMmapSlotReqAtBudget_le_max vg slotsBudget)
    have hthr : Pure.MMAP_THRESHOLD = 131052 := rfl
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackNeed ∗
        mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget by sep_frame) ?_
    refine step_mallocImpl_prologue_00_to_38 hcode hsp0 (by omega) hsp_bound rfl (by omega) hreq_max ?_ ?_
    · intro hge rb1 hf1 hx20_1
      exact mallocImpl_mmap_1e0_zero_id_open_ok_at deps true hpl hctx hsp0 ⟨hsp_need, hsp_bound⟩
        hf1 hinv hge hreq_hi hphys_cap ⟨hfast, hphys, hslots⟩ rfl hx20_1
    · intro hlt; omega

/-- Zero-preserving ID-exposing open-state symbol-level `AbiCallOk` for `__libc_malloc_impl(req)`
    on `MMAP_THRESHOLD ≤ req ≤ maxMmapSlotReqAt vg` (`sc = 63`) at `VaGranularity` `vg`. -/
theorem libc_malloc_impl_mmap_zero_id_open_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4880) (fastOnly : Bool := false)
    (hsp_need : 224 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocImplMmapZeroOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastOnly) :=
  libc_malloc_impl_mmap_zero_id_core_open_ok_at hpl deps.toCore
    (Entails.trans hctx (MallocngCodeRodataCtx_to_core pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte))
    st retiredIds physBudget slotsBudget stackNeed fastOnly hsp_need

/-- Core ID-exposing open-state symbol-level `AbiCallOk` for `__libc_malloc_impl(req)` on
    `MMAP_THRESHOLD ≤ req ≤ MAX_MALLOC_REQ` (`sc = 63`) at `VaGranularity` `vg`. -/
theorem libc_malloc_impl_mmap_id_core_open_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4880) (fastOnly : Bool := false)
    (hsp_need : 224 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocImplMmapOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastOnly) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  exact Reaches.bupd_post
    (Reaches.mono_post
      (mmapOpenZeroIdRetPostAt_to_uninit vg γ pl rb0 st retiredIds physBudget slotsBudget
        stackNeed fastOnly)
      (libc_malloc_impl_mmap_zero_id_core_open_ok_at hpl deps hctx st retiredIds physBudget slotsBudget
        stackNeed fastOnly hsp_need rb0 stackNeed hsp0 (Nat.le_refl _)))

/-- ID-exposing open-state symbol-level `AbiCallOk` for `__libc_malloc_impl(req)` on
    `MMAP_THRESHOLD ≤ req ≤ MAX_MALLOC_REQ` (`sc = 63`) at `VaGranularity` `vg`. -/
theorem libc_malloc_impl_mmap_id_open_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4880) (fastOnly : Bool := false)
    (hsp_need : 224 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocImplMmapOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastOnly) :=
  libc_malloc_impl_mmap_id_core_open_ok_at hpl deps.toCore
    (Entails.trans hctx (MallocngCodeRodataCtx_to_core pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte))
    st retiredIds physBudget slotsBudget stackNeed fastOnly hsp_need

theorem libc_malloc_impl_mmap_id_open_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4880) (fastOnly : Bool := false)
    (hsp_need : 224 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocImplMmapOpenIdSpec γ pl st retiredIds physBudget slotsBudget stackNeed fastOnly) :=
  libc_malloc_impl_mmap_id_open_ok_at hpl deps.toAtGib64 hctx st retiredIds physBudget slotsBudget
    stackNeed fastOnly hsp_need

/-- Core granularity-parameterized open-state symbol-level `AbiCallOk` for
    `__libc_malloc_impl(req)` on `MMAP_THRESHOLD ≤ req ≤ MAX_MALLOC_REQ` (`sc = 63`). -/
theorem libc_malloc_impl_mmap_core_open_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4880) (fastOnly : Bool := false)
    (hsp_need : 224 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocImplMmapOpenSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastOnly) :=
  AbiCallOk.conseq
    (spec := mallocImplMmapOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastOnly)
    (Nat.le_refl _) (fun _ => Entails.rfl)
    (mallocImplMmapOpenIdSpecAt_post_to_open vg γ pl st retiredIds physBudget slotsBudget stackNeed fastOnly)
    (libc_malloc_impl_mmap_id_core_open_ok_at hpl deps hctx st retiredIds physBudget slotsBudget
      stackNeed fastOnly hsp_need)

/-- Granularity-parameterized open-state symbol-level `AbiCallOk` for `__libc_malloc_impl(req)` on
    `MMAP_THRESHOLD ≤ req ≤ MAX_MALLOC_REQ` (`sc = 63`), derived from `libc_malloc_impl_mmap_id_open_ok_at`. -/
theorem libc_malloc_impl_mmap_open_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4880) (fastOnly : Bool := false)
    (hsp_need : 224 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocImplMmapOpenSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastOnly) :=
  libc_malloc_impl_mmap_core_open_ok_at hpl deps.toCore
    (Entails.trans hctx (MallocngCodeRodataCtx_to_core pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte))
    st retiredIds physBudget slotsBudget stackNeed fastOnly hsp_need

/-- Open-state symbol-level `AbiCallOk` for `__libc_malloc_impl(req)` on `MMAP_THRESHOLD ≤ req`
    (`sc = 63`), supporting both standard-budget (`fastOnly = false`) and zero-overhead fast-meta
    (`fastOnly = true`) modes. -/
theorem libc_malloc_impl_mmap_open_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4880) (fastOnly : Bool := false)
    (hsp_need : 224 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocImplMmapOpenSpec γ pl st retiredIds physBudget slotsBudget stackNeed fastOnly) := by
  simpa [mallocImplMmapOpenSpecAt_gib64] using
    libc_malloc_impl_mmap_open_ok_at (γ := γ) hpl deps.toAtGib64 hctx st retiredIds physBudget
      slotsBudget stackNeed fastOnly hsp_need

theorem libc_malloc_impl_mmap_fast_open_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4880)
    (hsp_need : 224 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocImplMmapOpenSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed true) :=
  libc_malloc_impl_mmap_open_ok_at hpl deps hctx st retiredIds physBudget slotsBudget stackNeed true hsp_need

/-- Fast-meta zero-overhead (`freeMetaRing ≠ [] ∨ 0 < availMetaCount`) symbol-level `AbiCallOk`
    for `__libc_malloc_impl(req)` on `MMAP_THRESHOLD ≤ req ≤ MAX_MALLOC_REQ`. -/
theorem libc_malloc_impl_mmap_fast_open_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4880)
    (hsp_need : 224 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocImplMmapOpenSpec γ pl st retiredIds physBudget slotsBudget stackNeed true) :=
  libc_malloc_impl_mmap_open_ok hpl deps hctx st retiredIds physBudget slotsBudget stackNeed true hsp_need

end VerifiedLibraries.Mallocng

end
