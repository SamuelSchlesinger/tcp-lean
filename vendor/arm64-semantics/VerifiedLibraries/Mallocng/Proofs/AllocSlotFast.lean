/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.AllocMeta
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotMask
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotTrimPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.TablePoolInv
public import VerifiedLibraries.Mallocng.Proofs.Pure.OpenPoolPure

/-!
# Fast Pop & Empty-Head Dequeue in `alloc_slot` (`AllocSlotFast`)

Defines `allocSlotSpec`, `step_noReloc_read_uninit`, `mallocCtxMetaFieldsSep`, and verifies the
common epilogue (`0x240 .. 0x250`), fast `avail_mask` pop (`0x208 .. 0x250`), `bounces` decrement
(`0x200 .. 0x204`, `0x254 .. 0x274`), and empty-head circular-ring dequeue (`0x44 .. 0xa4`) of
`alloc_slotAtom`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. Uninit-Read Helper (`step_noReloc_read_uninit`) & `allocSlotSpec` -/

/-- Spatial representation of head group `g` right after `alloc_slot` pops the lowest set bit of
    `g.availMask` in RAM (`[m + 0x18] = popLowestBit32 g.availMask`) while keeping `g.availMask`
    unpopped in the pure `MallocngState` so `MallocngStateInv` holds unchanged until the caller
    commits `slots[idx]`. -/
def groupSepPoppedAt (vg : VaGranularity) (g : Pure.GroupDesc) : SepProp :=
  groupSepAt vg { g with availMask := Pure.popLowestBit32 g.availMask }

abbrev groupSepPopped (g : Pure.GroupDesc) : SepProp := groupSepPoppedAt .gib64 g

/-- True when `g` is a trimmed single-slot root-`mmap` group (`sc < 48`, `lastIdx = 0`,
    `0 < mapPages`, `mapPages * 4096 - 16 < sizeClassStride sc`), i.e., the exact slotted case
    where strong `__malloc_allzerop` returns `1` and `calloc` skips `mal0_clear`. -/
def isTrimmedSingleMmapGroup (g : Pure.GroupDesc) : Bool :=
  decide (g.sc < 48 ∧ g.lastIdx = 0 ∧ 0 < g.mapPages ∧
    g.mapPages * 4096 - 16 < Pure.sizeClassStride g.sc)

/-- Spatial representation of head group `g` right after `alloc_slot` pops the lowest set bit of
    `g.availMask` in RAM (`[m + 0x18] = popLowestBit32 g.availMask`). For trimmed single-slot
    root-`mmap` groups (`isTrimmedSingleMmapGroup g = true`), slot 0 is preserved as freshly
    `mmap`-ed zero bytes `[g + 12 .. g + mapPages * 4096 - 4)` instead of `slotSep` uninitialized
    bytes so `enframe` preserves zero-initialization for `calloc`. -/
def groupSepPoppedForSlotAt (vg : VaGranularity) (g : Pure.GroupDesc) : SepProp :=
  if isTrimmedSingleMmapGroup g then
    let gPop := { g with availMask := Pure.popLowestBit32 g.availMask }
    let cnt := gPop.lastIdx + 1
    let endAll := gPop.groupAddr + BitVec.ofNat 64 (12 + cnt * gPop.stride)
    ptsToU64 gPop.metaAddr .full gPop.prevMeta ∗
    ptsToU64 (gPop.metaAddr + 8#64) .full gPop.nextMeta ∗
    ptsToU64 (gPop.metaAddr + 16#64) .full gPop.groupAddr ∗
    ptsToU32 (gPop.metaAddr + 24#64) .full gPop.availMask ∗
    ptsToU32 (gPop.metaAddr + 28#64) .full gPop.freedMask ∗
    ptsToU64 (gPop.metaAddr + 32#64) .full
      (Pure.packMetaFlags gPop.lastIdx gPop.freeable gPop.sc gPop.mapPages) ∗
    ptsToU64 gPop.groupAddr .full gPop.metaAddr ∗
    (∃ₛ activeByte : BitVec 8,
      ⌜activeByte &&& 0x1f#8 = BitVec.ofNat 8 (gPop.activeIdx % 32)⌝ ∗
      ptsTo (gPop.groupAddr + 8#64) .full [activeByte]) ∗
    ptsToUninit (gPop.groupAddr + 9#64) 3 ∗
    ptsTo (gPop.groupAddr + 12#64) .full ([0#8, 0#8] ++ leBytes16 0#16) ∗
    ptsTo (gPop.groupAddr + 16#64) .full (List.replicate (gPop.mapPages * 4096 - 20) 0#8) ∗
    (ptsTo endAll .full [0#8] ∗
     ptsToUninit (endAll + 1#64) (gPop.mapPages * 4096 - (13 + cnt * gPop.stride)) ∗
     anonRange gPop.groupAddr (gPop.mapPages * 4096) ∗
     vmaTokenAt vg gPop.groupAddr (gPop.mapPages * 4096))
  else
    groupSepPoppedAt vg g

theorem slotSep_with_availMask (g : Pure.GroupDesc) (m : BitVec 32) :
    slotSep { g with availMask := m } = slotSep g := by
  funext pair
  rfl

/-- Steps a pure load instruction at non-relocated offset `off` inside `atom` reading an
    uninitialized `width`-byte slice `ptsToUninit addr width` via `deps.read_uninit_in_ctx`
    and `AtomSep.BV.evalMemRead_sound`. -/
theorem step_evalMemRead_uninit_in_ctx {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {pc nextPc : BitVec 64} {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {inst : Instr} {rb : MachineRegs}
    {addr : BitVec 64} {width : Nat}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hsp : AtomSep.checkMemSPAligned inst rb = true)
    (had : AtomSep.evalMemReadAddr? pc inst rb = some (addr, width))
    (hcont : ∀ bs : List (BitVec 8), bs.length = width →
      ∃ rb' : MachineRegs,
        AtomSep.evalMemReadFinish? pc inst rb bs = some (nextPc, rb') ∧
        Reaches onExit nextPc (ctx ∗ regsOwn rb' ∗ ptsToUninit addr width ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsToUninit addr width ∗ R) post := by
  refine deps.read_uninit_in_ctx (nextPc := nextPc) width hcode halign hdec (fun bs hlen => ?_)
    (by intro h; subst h; simp [AtomSep.evalMemReadAddr?] at had)
  obtain ⟨rb', hfin, hnext⟩ := hcont bs hlen
  refine ⟨rb', fun s hrun hpc hrb hcan hbytes hread8 => ?_, hnext⟩
  exact AtomSep.evalMemRead_sound hsp had hlen hfin s
    hrun hpc hrb (by simpa [hlen] using hcan) (by simpa [hlen] using hbytes) hread8

/-- Atom-offset wrapper around `step_evalMemRead_uninit_in_ctx` for non-relocated loads. -/
theorem step_noReloc_read_uninit {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {off : Nat} {inst : Instr} {rb : MachineRegs}
    {addr : BitVec 64} {width : Nat}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ atom.bytes.length)
    (hnone : relocSiteAt atom.relocs off = none)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some inst)
    (hsp : AtomSep.checkMemSPAligned inst rb = true)
    (had : AtomSep.evalMemReadAddr? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb =
      some (addr, width))
    (hcont : ∀ bs : List (BitVec 8), bs.length = width →
      ∃ rb' : MachineRegs,
        AtomSep.evalMemReadFinish? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb bs =
          some (pl.atomAddr atom.id + BitVec.ofNat 64 off + 4#64, rb') ∧
        Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off + 4#64)
          (ctx ∗ regsOwn rb' ∗ ptsToUninit addr width ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ ptsToUninit addr width ∗ R) post := by
  have hw := Entails.trans hctx
    (codeAtomLoaded_word_noReloc hoff_align hoff_bound hnone halign_atom)
  have hal_ent : (ctx ∗ regsOwn rb ∗ ptsToUninit addr width ∗ R) ⊢
      ⌜(pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0⌝ :=
    Entails.trans (sepConj_mono_left _ hw) (by sep_frame)
  refine Reaches.assert_pure hal_ent fun hal => ?_
  have hcode : ctx ⊢ codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (leBytes32 (word32OfBytesLE atom.bytes off)) :=
    Entails.trans hw (by sep_frame)
  exact step_evalMemRead_uninit_in_ctx deps hcode hal hdec hsp had hcont

/-- Stack budget of `alloc_slot(sc, req)` (`96` B per recursion frame + `144` B for
    `__malloc_alloc_meta` at the deepest level, `≤ 816` B for all `sc < 48`). -/
def allocSlotStackNeed (sc : Nat) : Nat :=
  240 + 96 * Pure.allocSlotMaxDepth sc

theorem allocSlotStackNeed_le_816 (sc : Nat) : allocSlotStackNeed sc ≤ 816 := by
  have h := Pure.allocSlotMaxDepth_le_6 sc
  unfold allocSlotStackNeed
  omega

/-- Spatial state owned by `alloc_slot` at granularity `vg`: `allocMetaStateSepAt vg` plus all live `groupSepAt vg`s. -/
def allocSlotStateSepAt (vg : VaGranularity) (pl : LinkPlacement) (st : Pure.MallocngState)
    (physBudget slotsBudget : Nat) : SepProp :=
  allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
  sepList (groupSepAt vg) st.groups

abbrev allocSlotStateSep (pl : LinkPlacement) (st : Pure.MallocngState)
    (physBudget slotsBudget : Nat) : SepProp :=
  allocSlotStateSepAt .gib64 pl st physBudget slotsBudget

/-- Post-`alloc_slot` group list spatial ownership at granularity `vg`: identical to
    `sepList (groupSepAt vg) st'.groups` except that `st'.groups[gPos]` is owned via
    `groupSepPoppedForSlotAt vg g` (`[m + 0x18] = popLowestBit32 g.availMask` in RAM, and
    slot 0 kept zero-filled when `isTrimmedSingleMmapGroup g = true`). -/
def allocSlotGroupsPostSepAt (vg : VaGranularity) (st' : Pure.MallocngState) (gPos : Nat) : SepProp :=
  match st'.groups[gPos]? with
  | some g =>
      sepList (groupSepAt vg) (st'.groups.take gPos) ∗
      groupSepPoppedForSlotAt vg g ∗
      sepList (groupSepAt vg) (st'.groups.drop (gPos + 1))
  | none =>
      sepList (groupSepAt vg) st'.groups

abbrev allocSlotGroupsPostSep (st' : Pure.MallocngState) (gPos : Nat) : SepProp :=
  allocSlotGroupsPostSepAt .gib64 st' gPos

theorem allocSlotGroupsPostSepAt_eq_extract_popped (vg : VaGranularity)
    (st' : Pure.MallocngState) {gPos : Nat} (hgPos : gPos < st'.groups.length) :
    allocSlotGroupsPostSepAt vg st' gPos =
      (groupSepPoppedForSlotAt vg (st'.groups[gPos]'hgPos) ∗
        sepList (groupSepAt vg) (st'.groups.take gPos ++ st'.groups.drop (gPos + 1))) := by
  unfold allocSlotGroupsPostSepAt
  rw [List.getElem?_eq_getElem hgPos, sepList_append]
  dsimp only
  sep_perm

theorem allocSlotGroupsPostSepAt_eq_of_not_trimmed (vg : VaGranularity)
    (st' : Pure.MallocngState) {gPos : Nat} (hgPos : gPos < st'.groups.length)
    (hnt : isTrimmedSingleMmapGroup (st'.groups[gPos]'hgPos) = false) :
    allocSlotGroupsPostSepAt vg st' gPos =
      sepList (groupSepAt vg)
        (st'.groups.set gPos { st'.groups[gPos]'hgPos with
          availMask := Pure.popLowestBit32 (st'.groups[gPos]'hgPos).availMask }) := by
  rw [allocSlotGroupsPostSepAt_eq_extract_popped vg st' hgPos,
      ← sepList_set (groupSepAt vg) st'.groups gPos hgPos]
  unfold groupSepPoppedForSlotAt groupSepPoppedAt
  simp [hnt]

theorem allocSlotGroupsPostSepAt_eq_append_singleton (vg : VaGranularity)
    (st' : Pure.MallocngState) (prevGroups : List Pure.GroupDesc) (newG : Pure.GroupDesc)
    (hgrps : st'.groups = prevGroups ++ [newG]) :
    allocSlotGroupsPostSepAt vg st' prevGroups.length =
      (sepList (groupSepAt vg) prevGroups ∗ groupSepPoppedForSlotAt vg newG) := by
  have hgPos : prevGroups.length < st'.groups.length := by rw [hgrps, List.length_append]; simp
  rw [allocSlotGroupsPostSepAt_eq_extract_popped vg st' hgPos]
  have hget : st'.groups[prevGroups.length]'hgPos = newG := by simp [hgrps]
  have htake : st'.groups.take prevGroups.length = prevGroups := by
    rw [hgrps, List.take_left]
  have hdrop : st'.groups.drop (prevGroups.length + 1) = [] := by
    rw [hgrps, List.drop_eq_nil_iff]; simp
  rw [hget, htake, hdrop, List.append_nil, sepConj_comm]

/-- Fast-pool precondition for `alloc_slot(sc, req)` when `fastSmall = true`:
    bounded all-non-free class usage (`< 8`), sufficient pre-carved `meta` slots
    (`allocSlotMaxDepth sc + 1 ≤ freeMetaRing.length + availMetaCount`), and one of:
    1. trimmed singleton root `mmap` (`39 ≤ sc`, `1 ≤ req`, `pageAlignUp (req + 20) < sizeClassStride sc + 16`),
    2. `SwissTable` small-chain class (`isSwissSmallChainSc sc = true`, `32768 ≤ physBudget`) or
       medium retained class (`sc ∈ {32, 36}`, `maxSmallRootPhys sc ≤ physBudget`), or
    3. non-empty head group `(availMask ||| freedMask) ≠ 0#32` in `activeRings[sc]`. -/
def AllocSlotFastSmallPre (sc req : Nat) (st : Pure.MallocngState)
    (physBudget slotsBudget : Nat) : Prop :=
  (∀ c < 48, (∀ g ∈ st.groups, g.sc = c → g.availMask = 0#32 ∧ g.freedMask = 0#32) →
    (st.usageByClass.getD c 0#64).toNat < 8) ∧
  Pure.allocSlotMaxDepth sc + 1 ≤ st.freeMetaRing.length + st.availMetaCount ∧
  (((39 ≤ sc ∧ 1 ≤ req ∧ Arm64.pageAlignUp (req + 20) < Pure.sizeClassStride sc + 16 ∧
      Arm64.pageAlignUp (req + 20) ≤ physBudget ∧ 2 ≤ slotsBudget)) ∨
    ((((Pure.isSwissSmallChainSc sc = true ∧
          ((∀ g0 ∈ st.groups, g0.sc = sc → g0.availMask = 0#32 ∧ g0.freedMask = 0#32) →
            (if sc ≤ 23 then 8192 else Pure.maxSmallRootPhys sc) ≤ physBudget)) ∨
        ((sc = 32 ∨ sc = 36) ∧
          ((∀ g0 ∈ st.groups, g0.sc = sc → g0.availMask = 0#32 ∧ g0.freedMask = 0#32) →
            Pure.maxSmallRootPhys sc ≤ physBudget))) ∧
      Pure.sizeClassStride sc + 16 ≤ Arm64.pageAlignUp (req + 20) ∧
      2 ≤ slotsBudget)) ∨
    (∃ (gPos0 : Nat) (hg0 : gPos0 < st.groups.length) (rest0 : List Nat),
      st.activeRings[sc]? = some ((st.groups[gPos0]'hg0).groupId :: rest0) ∧
      ((st.groups[gPos0]'hg0).availMask ||| (st.groups[gPos0]'hg0).freedMask) ≠ 0#32))

/-- Sharp postcondition of `alloc_slot(sc, req)` when `fastSmall = true`:
    `0` new `meta_area` pages, exact `meta` slot conservation, and either `0` root `mmap`s or
    exactly `1` new root `mmap` group `newG` at a class with zero free slots in `st`. -/
def AllocSlotFastSmallPost (sc req : Nat) (st st' : Pure.MallocngState)
    (gPos physBudget slotsBudget physBudget' slotsBudget' : Nat) : Prop :=
  st'.metaAreas.length = st.metaAreas.length ∧
  st'.groups.length + st'.freeMetaRing.length + st'.availMetaCount =
    st.groups.length + st.freeMetaRing.length + st.availMetaCount ∧
  (((∀ g' ∈ st'.groups, 0 < g'.mapPages → ∃ g0 ∈ st.groups, g'.groupId = g0.groupId) ∧
      (st'.groups.map Pure.GroupDesc.physBytes).sum =
        (st.groups.map Pure.GroupDesc.physBytes).sum ∧
      physBudget' = physBudget ∧
      slotsBudget' = slotsBudget) ∨
    (∃ newG ∈ st'.groups,
      0 < newG.mapPages ∧
      st.nextGroupId ≤ newG.groupId ∧
      (∀ g0 ∈ st.groups, g0.sc = newG.sc → g0.availMask = 0#32 ∧ g0.freedMask = 0#32) ∧
      (∀ g' ∈ st'.groups, 0 < g'.mapPages →
        g'.groupId = newG.groupId ∨ ∃ g0 ∈ st.groups, g'.groupId = g0.groupId) ∧
      (st'.groups.map Pure.GroupDesc.physBytes).sum =
        (st.groups.map Pure.GroupDesc.physBytes).sum + newG.physBytes ∧
      physBudget' + newG.physBytes = physBudget ∧
      slotsBudget' + 2 = slotsBudget ∧
      ((39 ≤ sc ∧ 1 ≤ req ∧ Arm64.pageAlignUp (req + 20) < Pure.sizeClassStride sc + 16 →
          gPos < st'.groups.length ∧ st'.groups[gPos]? = some newG ∧
          newG.sc = sc ∧ newG.lastIdx = 0 ∧
          newG.physBytes = Arm64.pageAlignUp (req + 20) ∧
          newG.stride < Pure.sizeClassStride sc) ∧
        ((Pure.isSwissSmallChainSc sc = true ∨ sc = 32) ∧
            Pure.sizeClassStride sc + 16 ≤ Arm64.pageAlignUp (req + 20) →
          Pure.isSwissRetainedRootSc newG.sc = true ∧
          newG.sc ≤ 32 ∧
          (Pure.isSwissSmallChainSc sc = true → newG.sc ≤ 29) ∧
          1 ≤ newG.lastIdx ∧
          (newG.sc % 4 = 0 ∨ newG.sc % 4 = 2 → 2 ≤ newG.lastIdx) ∧
          Pure.sizeClassStride newG.sc ≤ newG.stride ∧
          newG.physBytes ≤ Pure.maxSmallRootPhys newG.sc) ∧
        (sc = 36 ∧ Pure.sizeClassStride sc + 16 ≤ Arm64.pageAlignUp (req + 20) →
          Pure.isSwissRetainedRootSc newG.sc = true ∧
          newG.sc = 36 ∧
          Pure.sizeClassStride 36 ≤ newG.stride ∧
          newG.physBytes ≤ Pure.maxSmallRootPhys 36 ∧
          (2 ≤ newG.lastIdx ∨
            (gPos < st'.groups.length ∧ st'.groups[gPos]? = some newG ∧
              newG.lastIdx = 0 ∧ newG.physBytes = Arm64.pageAlignUp (req + 20)))))))

/-- Tighter physical-memory consumption cap under `∀ c < 48, usageByClass[c] < 8`
    (used by `InitHeap` and `StdoutBorrow` when `fastSmall = false`). -/
def smallUsagePhysCap (sc req : Nat) : Nat :=
  if sc ≤ 23 then 4096 * (Pure.allocSlotMaxDepth sc + 1) + 16384
  else 4096 +
    (if 39 ≤ sc ∧ 1 ≤ req ∧ Arm64.pageAlignUp (req + 20) < Pure.sizeClassStride sc + 16 then
      Arm64.pageAlignUp (req + 20)
    else Pure.maxSmallRootPhys sc)

/-- Standard (`fastSmall = false`) budget and open-trace postcondition of `alloc_slot(sc, req)`. -/
def AllocSlotStdPost (sc req : Nat) (st st' : Pure.MallocngState)
    (physBudget slotsBudget physBudget' slotsBudget' : Nat) : Prop :=
  physBudget - Pure.allocSlotPhysNeed sc req ≤ physBudget' ∧
  slotsBudget - Pure.allocSlotSlotsNeed sc ≤ slotsBudget' ∧
  ((∀ c < 48, (∀ g ∈ st.groups, g.sc = c → g.availMask = 0#32 ∧ g.freedMask = 0#32) →
      (st.usageByClass.getD c 0#64).toNat < 8) →
    physBudget - smallUsagePhysCap sc req ≤ physBudget') ∧
  Pure.AllocSlotOpenTrace sc req st st' physBudget slotsBudget physBudget' slotsBudget'

/-- Group-level correspondence across `alloc_slot`: every post-group either descends from a
pre-group (preserving `groupId`, `sc`, `lastIdx`, `mapPages`, `stride`, and `.userAlloc` request
list) or is a freshly allocated empty group (`st.nextGroupId ≤ g'.groupId`), and every pre-group
still exists in `st'.groups` with unchanged `(groupId, sc, lastIdx, mapPages, stride)`. -/
def AllocSlotGroupsRel (st st' : Pure.MallocngState) : Prop :=
  (∀ g' ∈ st'.groups,
    (∃ g0 ∈ st.groups,
      g'.groupId = g0.groupId ∧ g'.sc = g0.sc ∧ g'.lastIdx = g0.lastIdx ∧
      g'.mapPages = g0.mapPages ∧ g'.stride = g0.stride ∧
      (g'.slots.filterMap fun sl => match sl with | .userAlloc _ r _ => some r | _ => none) =
        (g0.slots.filterMap fun sl => match sl with | .userAlloc _ r _ => some r | _ => none)) ∨
    (st.nextGroupId ≤ g'.groupId ∧
      (g'.slots.filterMap fun sl => match sl with | .userAlloc _ r _ => some r | _ => none) = [])) ∧
  (∀ g0 ∈ st.groups, ∃ g' ∈ st'.groups,
    g'.groupId = g0.groupId ∧ g'.sc = g0.sc ∧ g'.lastIdx = g0.lastIdx ∧
    g'.mapPages = g0.mapPages ∧ g'.stride = g0.stride)

/-- Structural invariant, user-alloc count, group preservation, and mode-specific budget bundle
    threaded across all `alloc_slot` return cut-points. -/
def AllocSlotExtraPost (fastSmall : Bool) (sc req : Nat) (st st' : Pure.MallocngState)
    (gPos physBudget slotsBudget physBudget' slotsBudget' : Nat) : Prop :=
  (∀ k, Pure.PoolStructInvWithInFlight st k → Pure.PoolStructInvExceptAt st' gPos k) ∧
  Pure.slottedUserAllocCount st' = Pure.slottedUserAllocCount st ∧
  Pure.mmap63UserAllocCount st' = Pure.mmap63UserAllocCount st ∧
  (∀ gidLo, Pure.slottedUserAllocCountAfter st' gidLo = Pure.slottedUserAllocCountAfter st gidLo) ∧
  st.nextGroupId ≤ st'.nextGroupId ∧
  AllocSlotGroupsRel st st' ∧
  (if fastSmall then
    AllocSlotFastSmallPost sc req st st' gPos physBudget slotsBudget physBudget' slotsBudget'
  else
    AllocSlotStdPost sc req st st' physBudget slotsBudget physBudget' slotsBudget')

theorem AllocSlotExtraPost_refl (fastSmall : Bool) (sc req : Nat) (st : Pure.MallocngState)
    (gPos physBudget slotsBudget : Nat) :
    AllocSlotExtraPost fastSmall sc req st st gPos physBudget slotsBudget physBudget slotsBudget := by
  refine ⟨fun _ hp => hp.toExceptAt gPos, rfl, rfl, fun _ => rfl, Nat.le_refl _,
    ⟨fun g' hg' => Or.inl ⟨g', hg', rfl, rfl, rfl, rfl, rfl, rfl⟩,
     fun g0 hg0 => ⟨g0, hg0, rfl, rfl, rfl, rfl, rfl⟩⟩, ?_⟩
  cases fastSmall
  · exact ⟨Nat.sub_le _ _, Nat.sub_le _ _, fun _ => Nat.sub_le _ _,
      Pure.AllocSlotOpenTrace_refl sc req st physBudget slotsBudget⟩
  · exact ⟨rfl, rfl, Or.inl ⟨fun g' hg' _ => ⟨g', hg', rfl⟩, rfl, rfl, rfl⟩⟩

theorem AllocSlotExtraPost_set_bounces {fastSmall : Bool} {sc req : Nat}
    {st st' : Pure.MallocngState} {gPos physBudget slotsBudget physBudget' slotsBudget' : Nat}
    (b' : List (BitVec 8))
    (h : AllocSlotExtraPost fastSmall sc req st st' gPos physBudget slotsBudget physBudget' slotsBudget') :
    AllocSlotExtraPost fastSmall sc req st { st' with bounces := b' } gPos
      physBudget slotsBudget physBudget' slotsBudget' := by
  rcases h with ⟨hpool, hsl, hmm, hsla, hng, hgrps, hmode⟩
  refine ⟨fun k hp => ?_, hsl, hmm, hsla, hng, hgrps, ?_⟩
  · have hp' := hpool k hp
    exact ⟨hp'.1, hp'.2, hp'.3, hp'.4, hp'.5⟩
  · cases fastSmall
    · exact ⟨hmode.1, hmode.2.1, hmode.2.2.1, Pure.AllocSlotOpenTrace_set_bounces b' hmode.2.2.2⟩
    · exact hmode

theorem AllocSlotExtraPost_of_no_mmap (fastSmall : Bool) (sc req : Nat)
    {st st' : Pure.MallocngState} {gPos physBudget slotsBudget : Nat}
    (hpool : ∀ k, Pure.PoolStructInvWithInFlight st k → Pure.PoolStructInvExceptAt st' gPos k)
    (hsl : Pure.slottedUserAllocCount st' = Pure.slottedUserAllocCount st)
    (hmm : Pure.mmap63UserAllocCount st' = Pure.mmap63UserAllocCount st)
    (hsla : ∀ gidLo, Pure.slottedUserAllocCountAfter st' gidLo = Pure.slottedUserAllocCountAfter st gidLo)
    (hng : st.nextGroupId ≤ st'.nextGroupId)
    (hslot_rel : Pure.GroupsSlotRel st.groups st'.groups)
    (hma : st'.metaAreas.length = st.metaAreas.length)
    (hcnt : st'.groups.length + st'.freeMetaRing.length + st'.availMetaCount =
      st.groups.length + st.freeMetaRing.length + st.availMetaCount)
    (hphys_sum : (st'.groups.map Pure.GroupDesc.physBytes).sum =
      (st.groups.map Pure.GroupDesc.physBytes).sum) :
    AllocSlotExtraPost fastSmall sc req st st' gPos physBudget slotsBudget physBudget slotsBudget := by
  have hgrps : ∀ g' ∈ st'.groups, ∃ g0 ∈ st.groups,
      g'.groupId = g0.groupId ∧ g'.sc = g0.sc ∧ g'.lastIdx = g0.lastIdx ∧
      g'.mapPages = g0.mapPages ∧ g'.stride = g0.stride ∧
      (g'.slots.filterMap fun sl => match sl with | .userAlloc _ r _ => some r | _ => none) =
        (g0.slots.filterMap fun sl => match sl with | .userAlloc _ r _ => some r | _ => none) := by
    intro g' hg'
    obtain ⟨i, hi1, rfl⟩ := List.mem_iff_getElem.mp hg'
    have hi0 : i < st.groups.length := hslot_rel.1 ▸ hi1
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hslot_rel.2 i hi1 hi0
    exact ⟨st.groups[i]'hi0, List.getElem_mem hi0, e1, e2, e3, e4, e5, by rw [e6]⟩
  have hfwd : ∀ g0 ∈ st.groups, ∃ g' ∈ st'.groups,
      g'.groupId = g0.groupId ∧ g'.sc = g0.sc ∧ g'.lastIdx = g0.lastIdx ∧
      g'.mapPages = g0.mapPages ∧ g'.stride = g0.stride := by
    intro g0 hg0
    obtain ⟨i, hi0, rfl⟩ := List.mem_iff_getElem.mp hg0
    have hi1 : i < st'.groups.length := hslot_rel.1.symm ▸ hi0
    obtain ⟨e1, e2, e3, e4, e5, _⟩ := hslot_rel.2 i hi1 hi0
    exact ⟨st'.groups[i]'hi1, List.getElem_mem hi1, e1, e2, e3, e4, e5⟩
  refine ⟨hpool, hsl, hmm, hsla, hng, ⟨fun g' hg' => Or.inl (hgrps g' hg'), hfwd⟩, ?_⟩
  cases fastSmall
  · refine ⟨Nat.sub_le _ _, Nat.sub_le _ _, fun _ => Nat.sub_le _ _,
      Pure.AllocSlotOpenTrace_of_no_mmap sc req hslot_rel hma ?_⟩
    have := hslot_rel.1; omega
  · refine ⟨hma, hcnt, Or.inl ⟨fun g' hg' _ => ?_, hphys_sum, rfl, rfl⟩⟩
    obtain ⟨g0, hg0, hgid, _⟩ := hgrps g' hg'
    exact ⟨g0, hg0, hgid⟩

/-- Open-state `AbiSpec` for `alloc_slot(int sc, size_t req)` at granularity `vg`. -/
def allocSlotSpecAt (vg : VaGranularity) (pl : LinkPlacement) (sc req : Nat) (st : Pure.MallocngState)
    (physBudget slotsBudget : Nat) (fastSmall : Bool := false) : AbiSpec where
  stackNeed := allocSlotStackNeed sc
  pre := fun rb =>
    ⌜sc < 48 ∧
      req < Pure.MMAP_THRESHOLD ∧
      req + 4 ≤ Pure.sizeClassStride sc ∧
      rb.x0.truncate 32 = BitVec.ofNat 32 sc ∧
      rb.x1 = BitVec.ofNat 64 req ∧
      Pure.MallocngStateInv st ∧
      (if fastSmall then
        AllocSlotFastSmallPre sc req st physBudget slotsBudget
      else
        Pure.allocSlotPhysNeed sc req ≤ physBudget ∧
        Pure.allocSlotSlotsNeed sc ≤ slotsBudget ∧
        metaShiftGuardAt vg st (if sc ≤ 23 then 25 - sc else 1)) ∧
      4096 * st.metaAreas.length +
        (st.groups.map Pure.GroupDesc.physBytes).sum +
        physBudget ≤ maxHeapPhysInit vg⌝ ∗
    allocSlotStateSepAt vg pl st physBudget slotsBudget
  post := fun _rb rb' =>
    ∃ₛ (st' : Pure.MallocngState) (gPos : Nat) (rest : List Nat) (physBudget' slotsBudget' : Nat),
      ⌜∃ (hgPos : gPos < st'.groups.length),
        let g := st'.groups[gPos]'hgPos
        Pure.AllocSlotPostOk sc req st' gPos ∧
        Pure.AllocSlotMetaMono st st' ∧
        st'.activeRings[sc]? = some (g.groupId :: rest) ∧
        (∀ k, k < sc → st'.activeRings[k]? = st.activeRings[k]?) ∧
        st'.allocTable = st.allocTable ∧
        g.availMask ≠ 0#32 ∧
        rb'.x0 = BitVec.ofNat 64 (Pure.ctz32Pure g.availMask) ∧
        (∀ k, Pure.PoolStructInvWithInFlight st k → Pure.PoolStructInvExceptAt st' gPos k) ∧
        Pure.slottedUserAllocCount st' = Pure.slottedUserAllocCount st ∧
        Pure.mmap63UserAllocCount st' = Pure.mmap63UserAllocCount st ∧
        (∀ gidLo, Pure.slottedUserAllocCountAfter st' gidLo = Pure.slottedUserAllocCountAfter st gidLo) ∧
        st.nextGroupId ≤ st'.nextGroupId ∧
        AllocSlotGroupsRel st st' ∧
        (if fastSmall then
          AllocSlotFastSmallPost sc req st st' gPos physBudget slotsBudget physBudget' slotsBudget'
        else
          AllocSlotStdPost sc req st st' physBudget slotsBudget physBudget' slotsBudget') ∧
        physBudget' ≤ physBudget ∧
        slotsBudget' ≤ slotsBudget ∧
        4096 * st'.metaAreas.length +
          (st'.groups.map Pure.GroupDesc.physBytes).sum +
          physBudget' ≤ maxHeapPhysInit vg⌝ ∗
      allocMetaStateSepAt vg pl st' physBudget' slotsBudget' ∗
      allocSlotGroupsPostSepAt vg st' gPos

abbrev allocSlotSpec (pl : LinkPlacement) (sc req : Nat) (st : Pure.MallocngState)
    (physBudget slotsBudget : Nat) (fastSmall : Bool := false) : AbiSpec :=
  allocSlotSpecAt .gib64 pl sc req st physBudget slotsBudget fastSmall

theorem allocSlotMetaMono_of_metaAreas_eq {st0 st1 st2 : Pure.MallocngState}
    (hmono : Pure.AllocSlotMetaMono st0 st1) (heq : st2.metaAreas = st1.metaAreas) :
    Pure.AllocSlotMetaMono st0 st2 :=
  fun ma0 hma0 => by rw [heq]; exact hmono ma0 hma0

#derive_abi_frames allocSlotSpecAt

#derive_abi_frames allocSlotSpec

/-- Return postcondition of `alloc_slot` under `AbiCallOk.of_exact_stack` at granularity `vg`. -/
def allocSlotRetPostAt (vg : VaGranularity) (pl : LinkPlacement) (rb0 : MachineRegs) (sc req : Nat)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (fastSmall : Bool := false) (retPc : BitVec 64) : SepProp :=
  ⌜retPc = rb0.x30⌝ ∗
  ∃ₛ rb' : MachineRegs,
    ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
    regsOwn rb' ∗
    StackBelow rb0.sp (allocSlotStackNeed sc) ∗
    (allocSlotSpecAt vg pl sc req st physBudget slotsBudget fastSmall).post rb0 rb'

abbrev allocSlotRetPost (pl : LinkPlacement) (rb0 : MachineRegs) (sc req : Nat)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (fastSmall : Bool := false) (retPc : BitVec 64) : SepProp :=
  allocSlotRetPostAt .gib64 pl rb0 sc req st physBudget slotsBudget fastSmall retPc

/-! ## 2. `.rodata` Table Helpers, Opaque Context Bundle, & Stack Frame Predicates -/

private theorem sizeClassSlice_fin (i : Fin 48) :
    (malloc_size_classesAtom.bytes.drop (2 * i.val)).take 2 =
      leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits i.val)) := by
  revert i; decide

theorem roData_sizeClass_u16 {pl : LinkPlacement} {sc : Nat} (hsc : sc < 48) :
    RODataAtomLoaded malloc_size_classesAtom pl ⊢
      ptsToU16 (pl.atomAddr malloc_size_classesAtom.id + BitVec.ofNat 64 (2 * sc)) .discarded
        (BitVec.ofNat 16 (Pure.sizeClassUnits sc)) := by
  have hex := roDataAtomLoaded_extract_slice (atom := malloc_size_classesAtom) (pl := pl)
    (off := 2 * sc) (len := 2) (by change 2 * sc + 2 ≤ 96; omega)
  unfold ptsToU16
  rw [← sizeClassSlice_fin ⟨sc, hsc⟩]
  exact hex

private theorem debruijn32Slice_fin (i : Fin 32) :
    (Pure.debruijn32Bytes.drop i.val).take 1 = [Pure.debruijn32Bytes.getD i.val 0#8] := by
  revert i; decide

private theorem medCntSlice_fin (i : Fin 4) :
    (Pure.medCntTabBytes.drop i.val).take 1 = [Pure.medCntTabBytes.getD i.val 0#8] := by
  revert i; decide

private theorem smallCntSlice_fin (i : Fin 27) :
    (Pure.smallCntTabBytes.drop i.val).take 1 = [Pure.smallCntTabBytes.getD i.val 0#8] := by
  revert i; decide

theorem roData_debruijn4681_u8 {pl : LinkPlacement} {idx : Nat} (hidx : idx < 32) :
    RODataAtomLoaded debruijn32_4681Atom pl ⊢
      ptsToU8 (pl.atomAddr debruijn32_4681Atom.id + BitVec.ofNat 64 idx) .discarded
        (Pure.debruijn32Bytes.getD idx 0#8) := by
  have hex := roDataAtomLoaded_extract_slice (atom := debruijn32_4681Atom) (pl := pl)
    (off := idx) (len := 1) (by change idx + 1 ≤ 32; omega)
  unfold ptsToU8
  rw [debruijn32_4681Atom_bytes_eq, debruijn32Slice_fin ⟨idx, hidx⟩] at hex
  exact hex

theorem roData_debruijn5048_u8 {pl : LinkPlacement} {idx : Nat} (hidx : idx < 32) :
    RODataAtomLoaded debruijn32_5048Atom pl ⊢
      ptsToU8 (pl.atomAddr debruijn32_5048Atom.id + BitVec.ofNat 64 idx) .discarded
        (Pure.debruijn32Bytes.getD idx 0#8) := by
  have hex := roDataAtomLoaded_extract_slice (atom := debruijn32_5048Atom) (pl := pl)
    (off := idx) (len := 1) (by change idx + 1 ≤ 32; omega)
  unfold ptsToU8
  rw [debruijn32_5048Atom_bytes_eq, debruijn32Slice_fin ⟨idx, hidx⟩] at hex
  exact hex

theorem roData_medCnt_u8 {pl : LinkPlacement} {idx : Nat} (hidx : idx < 4) :
    RODataAtomLoaded med_cnt_tabAtom pl ⊢
      ptsToU8 (pl.atomAddr med_cnt_tabAtom.id + BitVec.ofNat 64 idx) .discarded
        (Pure.medCntTabBytes.getD idx 0#8) := by
  have hex := roDataAtomLoaded_extract_slice (atom := med_cnt_tabAtom) (pl := pl)
    (off := idx) (len := 1) (by change idx + 1 ≤ 4; omega)
  unfold ptsToU8
  rw [med_cnt_tabAtom_bytes_eq, medCntSlice_fin ⟨idx, hidx⟩] at hex
  exact hex

theorem roData_smallCnt_u8 {pl : LinkPlacement} {idx : Nat} (hidx : idx < 27) :
    RODataAtomLoaded small_cnt_tabAtom pl ⊢
      ptsToU8 (pl.atomAddr small_cnt_tabAtom.id + BitVec.ofNat 64 idx) .discarded
        (Pure.smallCntTabBytes.getD idx 0#8) := by
  have hex := roDataAtomLoaded_extract_slice (atom := small_cnt_tabAtom) (pl := pl)
    (off := idx) (len := 1) (by change idx + 1 ≤ 27; omega)
  unfold ptsToU8
  rw [small_cnt_tabAtom_bytes_eq, smallCntSlice_fin ⟨idx, hidx⟩] at hex
  exact hex

/-- Opaque array wrappers for `mallocCtxSep` so `sym_steps` and `sep_perm` never WHNF-expand
    `List.range 48` or `List.range 32` into 160 atoms. -/
def mallocCtxActiveSep (ctxAddr : BitVec 64) (st : Pure.MallocngState) : SepProp :=
  sepList (fun sc => ptsToU64 (ctxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)) .full
    (activeHeadMetaAddr st sc)) (List.range 48)

def mallocCtxActiveRestSep (ctxAddr : BitVec 64) (st : Pure.MallocngState) (sc : Nat) : SepProp :=
  sepList (fun i => ptsToU64 (ctxAddr + BitVec.ofNat 64 (0x50 + 8 * i)) .full
    (activeHeadMetaAddr st i)) ((List.range 48).take sc ++ (List.range 48).drop (sc + 1))

def mallocCtxUsageSep (ctxAddr : BitVec 64) (st : Pure.MallocngState) : SepProp :=
  sepList (fun sc => ptsToU64 (ctxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc)) .full
    (st.usageByClass.getD sc 0#64)) (List.range 48)

def mallocCtxUsageRestSep (ctxAddr : BitVec 64) (st : Pure.MallocngState) (sc : Nat) : SepProp :=
  sepList (fun i => ptsToU64 (ctxAddr + BitVec.ofNat 64 (0x1d0 + 8 * i)) .full
    (st.usageByClass.getD i 0#64)) ((List.range 48).take sc ++ (List.range 48).drop (sc + 1))

def mallocCtxUnmapSep (ctxAddr : BitVec 64) (st : Pure.MallocngState) : SepProp :=
  sepList (fun i => ptsTo (ctxAddr + BitVec.ofNat 64 (0x350 + i)) .full
    [st.unmapSeq.getD i 0#8]) (List.range 32)

def mallocCtxUnmapRestSep (ctxAddr : BitVec 64) (st : Pure.MallocngState) (idx : Nat) : SepProp :=
  sepList (fun i => ptsTo (ctxAddr + BitVec.ofNat 64 (0x350 + i)) .full
    [st.unmapSeq.getD i 0#8]) ((List.range 32).take idx ++ (List.range 32).drop (idx + 1))

def mallocCtxBouncesSep (ctxAddr : BitVec 64) (st : Pure.MallocngState) : SepProp :=
  sepList (fun i => ptsTo (ctxAddr + BitVec.ofNat 64 (0x370 + i)) .full
    [st.bounces.getD i 0#8]) (List.range 32)

def mallocCtxBouncesRestSep (ctxAddr : BitVec 64) (st : Pure.MallocngState) (idx : Nat) : SepProp :=
  sepList (fun i => ptsTo (ctxAddr + BitVec.ofNat 64 (0x370 + i)) .full
    [st.bounces.getD i 0#8]) ((List.range 32).take idx ++ (List.range 32).drop (idx + 1))

private theorem sepList_congr_not_mem {f g : Nat → SepProp} {l : List Nat} {k : Nat}
    (hnot : k ∉ l) (hfg : ∀ i, i ≠ k → f i = g i) :
    sepList f l = sepList g l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hne : x ≠ k := fun hxeq => hnot (hxeq ▸ List.Mem.head xs)
    have hxs : k ∉ xs := fun hm => hnot (List.Mem.tail x hm)
    simp only [sepList_cons, hfg x hne, ih hxs]

private theorem not_mem_range_remove (n k : Nat) :
    k ∉ (List.range n).take k ++ (List.range n).drop (k + 1) := by
  intro hmem
  rw [List.mem_append] at hmem
  rcases hmem with ht | hd
  · obtain ⟨j, hj, heq⟩ := List.getElem_of_mem ht
    simp at hj heq; omega
  · obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hd
    simp at hj heq; omega

theorem mallocCtxActiveSep_extract (ctxAddr : BitVec 64) (st : Pure.MallocngState)
    {sc : Nat} (hsc : sc < 48) :
    mallocCtxActiveSep ctxAddr st =
      (ptsToU64 (ctxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)) .full (activeHeadMetaAddr st sc) ∗
        mallocCtxActiveRestSep ctxAddr st sc) := by
  unfold mallocCtxActiveSep mallocCtxActiveRestSep
  have hlen : sc < (List.range 48).length := by simp [hsc]
  rw [sepList_extract _ (List.range 48) sc hlen]
  simp

theorem mallocCtxActiveRestSep_congr (ctxAddr : BitVec 64) {st st' : Pure.MallocngState} {sc : Nat}
    (h : ∀ i, i ≠ sc → activeHeadMetaAddr st' i = activeHeadMetaAddr st i) :
    mallocCtxActiveRestSep ctxAddr st' sc = mallocCtxActiveRestSep ctxAddr st sc := by
  unfold mallocCtxActiveRestSep
  exact sepList_congr_not_mem (not_mem_range_remove 48 sc) fun i hi => by rw [h i hi]

theorem mallocCtxUsageSep_extract (ctxAddr : BitVec 64) (st : Pure.MallocngState)
    {sc : Nat} (hsc : sc < 48) :
    mallocCtxUsageSep ctxAddr st =
      (ptsToU64 (ctxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc)) .full (st.usageByClass.getD sc 0#64) ∗
        mallocCtxUsageRestSep ctxAddr st sc) := by
  unfold mallocCtxUsageSep mallocCtxUsageRestSep
  have hlen : sc < (List.range 48).length := by simp [hsc]
  rw [sepList_extract _ (List.range 48) sc hlen]
  simp

theorem mallocCtxUsageRestSep_congr (ctxAddr : BitVec 64) {st st' : Pure.MallocngState} {sc : Nat}
    (h : ∀ i, i ≠ sc → st'.usageByClass.getD i 0#64 = st.usageByClass.getD i 0#64) :
    mallocCtxUsageRestSep ctxAddr st' sc = mallocCtxUsageRestSep ctxAddr st sc := by
  unfold mallocCtxUsageRestSep
  exact sepList_congr_not_mem (not_mem_range_remove 48 sc) fun i hi => by rw [h i hi]

theorem mallocCtxUnmapSep_extract (ctxAddr : BitVec 64) (st : Pure.MallocngState)
    {idx : Nat} (hidx : idx < 32) :
    mallocCtxUnmapSep ctxAddr st =
      (ptsTo (ctxAddr + BitVec.ofNat 64 (0x350 + idx)) .full [st.unmapSeq.getD idx 0#8] ∗
        mallocCtxUnmapRestSep ctxAddr st idx) := by
  unfold mallocCtxUnmapSep mallocCtxUnmapRestSep
  have hlen : idx < (List.range 32).length := by simp [hidx]
  rw [sepList_extract _ (List.range 32) idx hlen]
  simp

theorem mallocCtxBouncesSep_extract (ctxAddr : BitVec 64) (st : Pure.MallocngState)
    {idx : Nat} (hidx : idx < 32) :
    mallocCtxBouncesSep ctxAddr st =
      (ptsTo (ctxAddr + BitVec.ofNat 64 (0x370 + idx)) .full [st.bounces.getD idx 0#8] ∗
        mallocCtxBouncesRestSep ctxAddr st idx) := by
  unfold mallocCtxBouncesSep mallocCtxBouncesRestSep
  have hlen : idx < (List.range 32).length := by simp [hidx]
  rw [sepList_extract _ (List.range 32) idx hlen]
  simp

theorem mallocCtxBouncesRestSep_congr (ctxAddr : BitVec 64) {st st' : Pure.MallocngState} {idx : Nat}
    (h : ∀ i, i ≠ idx → st'.bounces.getD i 0#8 = st.bounces.getD i 0#8) :
    mallocCtxBouncesRestSep ctxAddr st' idx = mallocCtxBouncesRestSep ctxAddr st idx := by
  unfold mallocCtxBouncesRestSep
  exact sepList_congr_not_mem (not_mem_range_remove 32 idx) fun i hi => by rw [h i hi]

/-- Contiguous prefix/mid/tail bundles of `allocMetaStateSep` untouched directly by `alloc_slot`,
    keeping `allocMetaStateSep_eq_slotFields` order-preserving (`simp only [sepConj_assoc]`). -/
def mallocCtxHeadSep (ctxAddr : BitVec 64) (st : Pure.MallocngState) : SepProp :=
  ptsToU64 ctxAddr .full st.secret ∗
  ptsToU32 (ctxAddr + 0x08#64) .full (BitVec.ofNat 32 st.initDone)

def mallocCtxMidSep (ctxAddr : BitVec 64) (st : Pure.MallocngState) : SepProp :=
  ptsToU64 (ctxAddr + 0x10#64) .full (st.freeMetaRing.headD 0#64) ∗
  ptsTo (ctxAddr + 0x18#64) .full
    (leBytes64 st.availMeta ++ leBytes64 (BitVec.ofNat 64 st.availMetaCount)) ∗
  ptsTo (ctxAddr + 0x28#64) .full
    (leBytes64 (BitVec.ofNat 64 st.availMetaAreas) ++ leBytes64 (BitVec.ofNat 64 st.metaAllocShift)) ∗
  ptsToU64 (ctxAddr + 0x38#64) .full st.metaAreaHead ∗
  ptsToU64 (ctxAddr + 0x40#64) .full st.metaAreaTail ∗
  ptsToU64 (ctxAddr + 0x48#64) .full st.availMetaAreaBrk

def mallocCtxTailSepAt (vg : VaGranularity) (ctxAddr : BitVec 64) (st : Pure.MallocngState)
    (physBudget slotsBudget : Nat) : SepProp :=
  ptsTo (ctxAddr + 0x391#64) .full (List.replicate 7 0#8) ∗
  ptsToU64 (ctxAddr + 0x398#64) .full st.ctxBrk ∗
  brkOwn st.brkStart st.brkCur ∗
  ErrnoOwn ∗
  protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
  sepList (metaAreaSep st.secret) st.metaAreas ∗
  sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
  physMem physBudget ∗
  vaSlotsAt vg slotsBudget

abbrev mallocCtxTailSep (ctxAddr : BitVec 64) (st : Pure.MallocngState)
    (physBudget slotsBudget : Nat) : SepProp :=
  mallocCtxTailSepAt .gib64 ctxAddr st physBudget slotsBudget

theorem allocMetaStateSep_eq_slotFields {vg : VaGranularity} (pl : LinkPlacement) (st : Pure.MallocngState)
    (physBudget slotsBudget : Nat) :
    let ctxAddr := pl.atomAddr malloc_contextAtom.id
    allocMetaStateSepAt vg pl st physBudget slotsBudget =
      (mallocCtxHeadSep ctxAddr st ∗
        ptsToU32 (ctxAddr + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗
        mallocCtxMidSep ctxAddr st ∗
        mallocCtxActiveSep ctxAddr st ∗
        mallocCtxUsageSep ctxAddr st ∗
        mallocCtxUnmapSep ctxAddr st ∗
        mallocCtxBouncesSep ctxAddr st ∗
        ptsTo (ctxAddr + 0x390#64) .full [st.seq] ∗
        mallocCtxTailSepAt vg ctxAddr st physBudget slotsBudget) := by
  intro ctxAddr
  dsimp only [ctxAddr]
  unfold allocMetaStateSepAt mallocCtxSep mallocCtxHeadSep mallocCtxMidSep mallocCtxTailSepAt
    mallocCtxActiveSep mallocCtxUsageSep mallocCtxUnmapSep mallocCtxBouncesSep
  simp only [sepConj_assoc]

theorem mallocCtxHeadSep_congr (ctxAddr : BitVec 64) {st st' : Pure.MallocngState}
    (hsec : st'.secret = st.secret) (hinit : st'.initDone = st.initDone) :
    mallocCtxHeadSep ctxAddr st' = mallocCtxHeadSep ctxAddr st := by
  unfold mallocCtxHeadSep; rw [hsec, hinit]

theorem mallocCtxMidSep_congr (ctxAddr : BitVec 64) {st st' : Pure.MallocngState}
    (hfree : st'.freeMetaRing = st.freeMetaRing)
    (havm : st'.availMeta = st.availMeta)
    (havc : st'.availMetaCount = st.availMetaCount)
    (hava : st'.availMetaAreas = st.availMetaAreas)
    (hshf : st'.metaAllocShift = st.metaAllocShift)
    (hmah : st'.metaAreaHead = st.metaAreaHead)
    (hmat : st'.metaAreaTail = st.metaAreaTail)
    (habrk : st'.availMetaAreaBrk = st.availMetaAreaBrk) :
    mallocCtxMidSep ctxAddr st' = mallocCtxMidSep ctxAddr st := by
  unfold mallocCtxMidSep; rw [hfree, havm, havc, hava, hshf, hmah, hmat, habrk]

theorem mallocCtxTailSep_congr {vg : VaGranularity} (ctxAddr : BitVec 64) {st st' : Pure.MallocngState}
    {physBudget slotsBudget : Nat}
    (hsec : st'.secret = st.secret)
    (hfree : st'.freeMetaRing = st.freeMetaRing)
    (hava : st'.availMetaAreas = st.availMetaAreas)
    (habrk : st'.availMetaAreaBrk = st.availMetaAreaBrk)
    (hcb : st'.ctxBrk = st.ctxBrk)
    (hbs : st'.brkStart = st.brkStart)
    (hbc : st'.brkCur = st.brkCur)
    (hmas : st'.metaAreas = st.metaAreas) :
    mallocCtxTailSepAt vg ctxAddr st' physBudget slotsBudget =
      mallocCtxTailSepAt vg ctxAddr st physBudget slotsBudget := by
  unfold mallocCtxTailSepAt; rw [hsec, hfree, hava, habrk, hcb, hbs, hbc, hmas]

attribute [irreducible] mallocCtxActiveSep mallocCtxActiveRestSep
  mallocCtxUsageSep mallocCtxUsageRestSep
  mallocCtxUnmapSep mallocCtxUnmapRestSep
  mallocCtxBouncesSep mallocCtxBouncesRestSep
  mallocCtxHeadSep mallocCtxMidSep mallocCtxTailSepAt

theorem inv_metaAreas_wf {st : Pure.MallocngState} (hinv : Pure.MallocngStateInv st) :
    ∀ ma ∈ st.metaAreas, ma.base ≠ 0#64 ∧ ma.base.toNat % 4096 = 0 ∧
      Pure.PURE_MMAP_MIN_ADDR ≤ ma.base.toNat ∧
      ma.base.toNat + 4096 ≤ Pure.PURE_USER_VA_LIMIT ∧
      ma.carvedSlots ≤ Pure.META_AREA_NSLOTS := by
  unfold Pure.MallocngStateInv at hinv
  rcases hinv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hma, _⟩
  exact hma

theorem inv_groups_wf {st : Pure.MallocngState} (hinv : Pure.MallocngStateInv st) :
    ∀ g ∈ st.groups, Pure.GroupWf st g := by
  unfold Pure.MallocngStateInv at hinv
  rcases hinv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwf, _⟩
  exact hwf

theorem inv_activeRings_wf {st : Pure.MallocngState} (hinv : Pure.MallocngStateInv st) :
    st.activeRings.length = 48 ∧
    ∀ (sc : Nat) (hsc : sc < st.activeRings.length),
      let ring := st.activeRings[sc]'hsc
      ring.Nodup ∧
      (∀ gid ∈ ring, ∃ g ∈ st.groups, g.groupId = gid ∧ g.sc = sc) ∧
      (∀ gid ∈ ring.drop 1, ∀ g ∈ st.groups, g.groupId = gid →
        g.availMask = 0#32 ∧ g.freedMask ≠ 0#32) ∧
      (∀ (i : Nat) (hi : i < ring.length), ∀ g ∈ st.groups, g.groupId = ring[i]'hi →
        let ringAddrs := ring.map fun gid =>
          match st.groups.find? (fun x => x.groupId == gid) with
          | some x => x.metaAddr
          | none => 0#64
        g.prevMeta = Pure.ringPrev ringAddrs i ∧ g.nextMeta = Pure.ringNext ringAddrs i) := by
  unfold Pure.MallocngStateInv at hinv
  rcases hinv with ⟨_, _, _, _, _, _, _, hlen, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hring, _⟩
  exact ⟨hlen, hring⟩

theorem inv_groups_nodup {st : Pure.MallocngState} (hinv : Pure.MallocngStateInv st) :
    (st.groups.map Pure.GroupDesc.groupId).Nodup ∧
    (st.groups.map Pure.GroupDesc.metaAddr).Nodup := by
  unfold Pure.MallocngStateInv at hinv
  rcases hinv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hg1, hg2, _⟩
  exact ⟨hg1, hg2⟩

/-- Derive `8`-byte alignment and `40`-byte VA bound of any carved `metaAddr` from `MallocngStateInv`
    (or `AllocSlotPostOk`). -/
theorem metaAddr_align_bound {st : Pure.MallocngState} {m : BitVec 64}
    (hma_inv : ∀ ma ∈ st.metaAreas, ma.base ≠ 0#64 ∧ ma.base.toNat % 4096 = 0 ∧
      Pure.PURE_MMAP_MIN_ADDR ≤ ma.base.toNat ∧
      ma.base.toNat + 4096 ≤ Pure.PURE_USER_VA_LIMIT ∧
      ma.carvedSlots ≤ Pure.META_AREA_NSLOTS)
    (hcarved : ∃ ma ∈ st.metaAreas, ∃ k < ma.carvedSlots,
      m = ma.base + BitVec.ofNat 64 (24 + 40 * k)) :
    m.toNat % 8 = 0 ∧ m.toNat + 40 ≤ USER_VA_LIMIT := by
  rcases hcarved with ⟨ma, hmem, k, hk, rfl⟩
  obtain ⟨_, hpg, _, hlim, hcs⟩ := hma_inv ma hmem
  have hnslots : Pure.META_AREA_NSLOTS = 101 := rfl
  have hulim : Pure.PURE_USER_VA_LIMIT = USER_VA_LIMIT := rfl
  have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hadd : (ma.base + BitVec.ofNat 64 (24 + 40 * k)).toNat = ma.base.toNat + (24 + 40 * k) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 24 + 40 * k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : ma.base.toNat + (24 + 40 * k) < 2 ^ 64)]
  rw [hadd]
  exact ⟨by omega, by omega⟩

theorem metaAddr_align_bound_of_postOk {sc req gPos : Nat} {st : Pure.MallocngState}
    (hok : Pure.AllocSlotPostOk sc req st gPos)
    (hgPos : gPos < st.groups.length) :
    (st.groups[gPos]'hgPos).metaAddr.toNat % 8 = 0 ∧
    (st.groups[gPos]'hgPos).metaAddr.toNat + 40 ≤ USER_VA_LIMIT := by
  rcases hok with ⟨hinv, _⟩ | ⟨st₁, metaAddr, groupAddr, mapPages, hdr3, hw, hst', hgPos_eq⟩
  · have hwf := inv_groups_wf hinv (st.groups[gPos]'hgPos) (List.getElem_mem hgPos)
    exact metaAddr_align_bound (inv_metaAreas_wf hinv) hwf.2.2.1
  · subst hst' hgPos_eq
    have hinv₁ := hw.2.2.1
    have hg_eq :
        ((Pure.insertRootMmapGroupState st₁ sc
          (Pure.mkRootMmapGroup st₁ metaAddr groupAddr sc 0 0 mapPages hdr3)).groups[
          st₁.groups.length]'hgPos).metaAddr = metaAddr := by
      simp [Pure.insertRootMmapGroupState, Pure.mkRootMmapGroup]
    rw [hg_eq]
    exact metaAddr_align_bound (inv_metaAreas_wf hinv₁) hw.2.2.2.2.2.2.1

theorem isTrimmedSingleMmapGroup_false_of_inv {st : Pure.MallocngState} {gPos : Nat}
    (hinv : Pure.MallocngStateInv st) (hgPos : gPos < st.groups.length)
    (hmask : (st.groups[gPos]'hgPos).availMask ≠ 0#32) :
    isTrimmedSingleMmapGroup (st.groups[gPos]'hgPos) = false := by
  unfold isTrimmedSingleMmapGroup
  rw [decide_eq_false_iff_not]
  rintro ⟨hsc48, hl0, hmp, hlt⟩
  have hgw := inv_groups_wf hinv (st.groups[gPos]'hgPos) (List.getElem_mem hgPos)
  have hstr_ge := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hsc48 (Or.inl hmask)
  have hstr_mp : (st.groups[gPos]'hgPos).stride = (st.groups[gPos]'hgPos).mapPages * 4096 - 16 := by
    unfold Pure.GroupDesc.stride Pure.groupStride
    simp [hl0, hmp]
  omega

theorem sp_sub96_aligned16 {sp0 : BitVec 64}
    (h16 : sp0.toNat % 16 = 0) (hbound : 0x60 ≤ sp0.toNat) :
    (sp0 - 0x60#64).toNat % 16 = 0 := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simpa using hbound))]
  change (sp0.toNat - 96) % 16 = 0
  omega

/-- Callee-saved registers preserved on the fast path of `alloc_slot`. -/
structure AllocSlotFrameFast (rb0 rb : MachineRegs) : Prop where
  sp_eq : rb.sp = rb0.sp - 0x60#64
  x19_eq : rb.x19 = rb0.x19
  x20_eq : rb.x20 = rb0.x20
  x27_eq : rb.x27 = rb0.x27
  x28_eq : rb.x28 = rb0.x28
  d8_eq : rb.simd.v8.truncate 64 = rb0.simd.v8.truncate 64
  d9_eq : rb.simd.v9.truncate 64 = rb0.simd.v9.truncate 64
  d10_eq : rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64
  d11_eq : rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64
  d12_eq : rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64
  d13_eq : rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64
  d14_eq : rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64
  d15_eq : rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64

/-- `sp` and `d8 .. d15` preservation when all `x19 .. x30` are spilled on `sp'`. -/
structure AllocSlotSimd (rb0 rb : MachineRegs) : Prop where
  sp_eq : rb.sp = rb0.sp - 0x60#64
  d8_eq : rb.simd.v8.truncate 64 = rb0.simd.v8.truncate 64
  d9_eq : rb.simd.v9.truncate 64 = rb0.simd.v9.truncate 64
  d10_eq : rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64
  d11_eq : rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64
  d12_eq : rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64
  d13_eq : rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64
  d14_eq : rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64
  d15_eq : rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64

theorem AllocSlotSimd.of_fast {rb0 rb : MachineRegs} (hf : AllocSlotFrameFast rb0 rb) :
    AllocSlotSimd rb0 rb :=
  ⟨hf.sp_eq, hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq, hf.d12_eq, hf.d13_eq, hf.d14_eq, hf.d15_eq⟩

theorem AllocSlotSimd.of_call {rb0 rb rb' : MachineRegs}
    (hs : AllocSlotSimd rb0 rb) (hcal : CalleeSavedPreserved rb rb') :
    AllocSlotSimd rb0 rb' :=
  ⟨hcal.sp_eq.trans hs.sp_eq, hcal.d8_eq.trans hs.d8_eq, hcal.d9_eq.trans hs.d9_eq,
    hcal.d10_eq.trans hs.d10_eq, hcal.d11_eq.trans hs.d11_eq, hcal.d12_eq.trans hs.d12_eq,
    hcal.d13_eq.trans hs.d13_eq, hcal.d14_eq.trans hs.d14_eq, hcal.d15_eq.trans hs.d15_eq⟩

def allocSlotFastStackSep (rb0 : MachineRegs) (sp' : BitVec 64) (sc : Nat) : SepProp :=
  ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsToUninit (sp' + 0x10#64) 16 ∗
  ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
  ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
  ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
  ptsToUninit (sp' + 0x50#64) 16 ∗
  StackBelow sp' (allocSlotStackNeed sc - 96)

def allocSlotFullStackSep (rb0 : MachineRegs) (sp' : BitVec 64) (sc : Nat) : SepProp :=
  ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
  ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
  ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
  ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
  ptsTo (sp' + 0x50#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
  StackBelow sp' (allocSlotStackNeed sc - 96)

/-! ## 3. Cut-Points F1 & F2 (`0x240 .. 0x250` Epilogue & `0x208 .. 0x250` Fast Pop) -/

/-- Steps `alloc_slot+0x240 .. 0x250` (`ldp x21..x26; ldp x29, x30, [sp], #0x60; ret`) to
    `allocSlotRetPost`. -/
theorem allocSlot_epilogue_240 {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs}
    {sc req : Nat} {st st' : Pure.MallocngState}
    {gPos : Nat} {rest : List Nat}
    {physBudget slotsBudget physBudget' slotsBudget' : Nat}
    {fastSmall : Bool}
    (hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : allocSlotStackNeed sc ≤ rb0.sp.toNat)
    (hf : AllocSlotFrameFast rb0 rb)
    (hgPos : gPos < st'.groups.length)
    (hok : Pure.AllocSlotPostOk sc req st' gPos)
    (hmono : Pure.AllocSlotMetaMono st st')
    (hring : st'.activeRings[sc]? = some ((st'.groups[gPos]'hgPos).groupId :: rest))
    (hring_lt : ∀ k, k < sc → st'.activeRings[k]? = st.activeRings[k]?)
    (htbl : st'.allocTable = st.allocTable)
    (hmask_ne : (st'.groups[gPos]'hgPos).availMask ≠ 0#32)
    (hx0 : rb.x0 = BitVec.ofNat 64 (Pure.ctz32Pure (st'.groups[gPos]'hgPos).availMask))
    (hextra : AllocSlotExtraPost fastSmall sc req st st' gPos physBudget slotsBudget physBudget' slotsBudget')
    (hphys_hi : physBudget' ≤ physBudget)
    (hslots_hi : slotsBudget' ≤ slotsBudget)
    (hphys_cap : 4096 * st'.metaAreas.length +
      (st'.groups.map Pure.GroupDesc.physBytes).sum +
      physBudget' ≤ maxHeapPhysInit vg) :
    let sp' := rb0.sp - 0x60#64
    Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x240#64)
      (ctx ∗ regsOwn rb ∗
        allocSlotFastStackSep rb0 sp' sc ∗
        allocMetaStateSepAt vg pl st' physBudget' slotsBudget' ∗
        allocSlotGroupsPostSepAt vg st' gPos)
      (allocSlotRetPostAt vg pl rb0 sc req st physBudget slotsBudget fastSmall) := by
  intro sp'
  have hneed_ge : 240 ≤ allocSlotStackNeed sc := by unfold allocSlotStackNeed; omega
  have hsp_al : sp'.toNat % 16 = 0 := sp_sub96_aligned16 hsp0 (by omega)
  have hrb : rb = { rb with sp := sp',
                            x0 := BitVec.ofNat 64 (Pure.ctz32Pure (st'.groups[gPos]'hgPos).availMask) } := by
    rw [AtomSep.MachineRegs.eta_eq rb, hf.sp_eq, hx0]
  rcases hf with ⟨_, hx19, hx20, hx27, hx28, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  have hstep :
      Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x240#64)
        (ctx ∗ regsOwn rb ∗
          ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsToUninit (sp' + 0x10#64) 16 ∗
          ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
          ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
          ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
          ptsToUninit (sp' + 0x50#64) 16 ∗
          StackBelow sp' (allocSlotStackNeed sc - 96) ∗
          (allocMetaStateSepAt vg pl st' physBudget' slotsBudget' ∗
            allocSlotGroupsPostSepAt vg st' gPos))
        (fun retPc =>
          ⌜retPc = rb0.x30⌝ ∗
          ∃ₛ rb' : MachineRegs,
            ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
            regsOwn rb' ∗
            ⌜rb'.x0 = BitVec.ofNat 64 (Pure.ctz32Pure (st'.groups[gPos]'hgPos).availMask)⌝ ∗
            StackBelow rb0.sp (allocSlotStackNeed sc) ∗
            (allocMetaStateSepAt vg pl st' physBudget' slotsBudget' ∗
              allocSlotGroupsPostSepAt vg st' gPos)) := by
    rw [hrb]
    sym_steps 4
    have hsp_back : sp' + 96#64 = rb0.sp := by
      dsimp only [sp']; bv_omega
    rw [hsp_back]
    dsimp only [sp']
    sym_stack_free
    sym_ret
  have hpre_eq :
      (ctx ∗ regsOwn rb ∗
        allocSlotFastStackSep rb0 sp' sc ∗
        allocMetaStateSepAt vg pl st' physBudget' slotsBudget' ∗
        allocSlotGroupsPostSepAt vg st' gPos) =
      (ctx ∗ regsOwn rb ∗
        ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsToUninit (sp' + 0x10#64) 16 ∗
        ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
        ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
        ptsToUninit (sp' + 0x50#64) 16 ∗
        StackBelow sp' (allocSlotStackNeed sc - 96) ∗
        (allocMetaStateSepAt vg pl st' physBudget' slotsBudget' ∗
          allocSlotGroupsPostSepAt vg st' gPos)) := by
    unfold allocSlotFastStackSep
    sep_perm
  rw [hpre_eq]
  refine Reaches.mono_post (fun retPc => ?_) hstep
  dsimp only [allocSlotRetPostAt, allocSlotSpecAt]
  refine sepConj_mono_right _ (sepExists_elim fun rb' => ?_)
  refine Entails.trans ?_ (sepExists_intro _ rb')
  have hex0 :
      (⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        ⌜rb'.x0 = BitVec.ofNat 64 (Pure.ctz32Pure (st'.groups[gPos]'hgPos).availMask)⌝ ∗
        StackBelow rb0.sp (allocSlotStackNeed sc) ∗
        (allocMetaStateSepAt vg pl st' physBudget' slotsBudget' ∗
          allocSlotGroupsPostSepAt vg st' gPos)) ⊢
      ⌜rb'.x0 = BitVec.ofNat 64 (Pure.ctz32Pure (st'.groups[gPos]'hgPos).availMask)⌝ := by
    sep_frame
  refine Entails.trans (assert_pure_left hex0) (pure_sepConj_elim_left fun hx0' => ?_)
  rcases hextra with ⟨hpool, hsl, hmm, hsla, hng, hgrps, hmode⟩
  have hpure_all :
      ∃ (hgPos0 : gPos < st'.groups.length),
        let g := st'.groups[gPos]'hgPos0
        Pure.AllocSlotPostOk sc req st' gPos ∧
        Pure.AllocSlotMetaMono st st' ∧
        st'.activeRings[sc]? = some (g.groupId :: rest) ∧
        (∀ k, k < sc → st'.activeRings[k]? = st.activeRings[k]?) ∧
        st'.allocTable = st.allocTable ∧
        g.availMask ≠ 0#32 ∧
        rb'.x0 = BitVec.ofNat 64 (Pure.ctz32Pure g.availMask) ∧
        (∀ k, Pure.PoolStructInvWithInFlight st k → Pure.PoolStructInvExceptAt st' gPos k) ∧
        Pure.slottedUserAllocCount st' = Pure.slottedUserAllocCount st ∧
        Pure.mmap63UserAllocCount st' = Pure.mmap63UserAllocCount st ∧
        (∀ gidLo, Pure.slottedUserAllocCountAfter st' gidLo = Pure.slottedUserAllocCountAfter st gidLo) ∧
        st.nextGroupId ≤ st'.nextGroupId ∧
        AllocSlotGroupsRel st st' ∧
        (if fastSmall then
          AllocSlotFastSmallPost sc req st st' gPos physBudget slotsBudget physBudget' slotsBudget'
        else
          AllocSlotStdPost sc req st st' physBudget slotsBudget physBudget' slotsBudget') ∧
        physBudget' ≤ physBudget ∧
        slotsBudget' ≤ slotsBudget ∧
        4096 * st'.metaAreas.length +
          (st'.groups.map Pure.GroupDesc.physBytes).sum +
          physBudget' ≤ maxHeapPhysInit vg :=
    ⟨hgPos, hok, hmono, hring, hring_lt, htbl, hmask_ne, hx0',
      hpool, hsl, hmm, hsla, hng, hgrps, hmode, hphys_hi, hslots_hi, hphys_cap⟩
  let body (s : Pure.MallocngState) (gp : Nat) (r : List Nat) (pb sb : Nat) : SepProp :=
    ⌜∃ (hgp : gp < s.groups.length),
      let g := s.groups[gp]'hgp
      Pure.AllocSlotPostOk sc req s gp ∧
      Pure.AllocSlotMetaMono st s ∧
      s.activeRings[sc]? = some (g.groupId :: r) ∧
      (∀ k, k < sc → s.activeRings[k]? = st.activeRings[k]?) ∧
      s.allocTable = st.allocTable ∧
      g.availMask ≠ 0#32 ∧
      rb'.x0 = BitVec.ofNat 64 (Pure.ctz32Pure g.availMask) ∧
      (∀ k, Pure.PoolStructInvWithInFlight st k → Pure.PoolStructInvExceptAt s gp k) ∧
      Pure.slottedUserAllocCount s = Pure.slottedUserAllocCount st ∧
      Pure.mmap63UserAllocCount s = Pure.mmap63UserAllocCount st ∧
      (∀ gidLo, Pure.slottedUserAllocCountAfter s gidLo = Pure.slottedUserAllocCountAfter st gidLo) ∧
      st.nextGroupId ≤ s.nextGroupId ∧
      AllocSlotGroupsRel st s ∧
      (if fastSmall then
        AllocSlotFastSmallPost sc req st s gp physBudget slotsBudget pb sb
      else
        AllocSlotStdPost sc req st s physBudget slotsBudget pb sb) ∧
      pb ≤ physBudget ∧
      sb ≤ slotsBudget ∧
      4096 * s.metaAreas.length +
        (s.groups.map Pure.GroupDesc.physBytes).sum +
        pb ≤ maxHeapPhysInit vg⌝ ∗
    allocMetaStateSepAt vg pl s pb sb ∗
    allocSlotGroupsPostSepAt vg s gp
  have hex_intro : body st' gPos rest physBudget' slotsBudget' ⊢
      ∃ₛ (s : Pure.MallocngState) (gp : Nat) (r : List Nat) (pb sb : Nat), body s gp r pb sb :=
    Entails.trans (sepExists_intro (fun sb => body st' gPos rest physBudget' sb) slotsBudget')
      (Entails.trans (sepExists_intro (fun pb => ∃ₛ sb, body st' gPos rest pb sb) physBudget')
        (Entails.trans (sepExists_intro (fun r => ∃ₛ pb sb, body st' gPos r pb sb) rest)
          (Entails.trans (sepExists_intro (fun gp => ∃ₛ r pb sb, body st' gp r pb sb) gPos)
            (sepExists_intro (fun s => ∃ₛ gp r pb sb, body s gp r pb sb) st'))))
  refine Entails.trans ?_
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hex_intro)))
  dsimp only [body]
  have _ := hpure_all
  sep_frame

end VerifiedLibraries.Mallocng
end
