/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.AllocSlotNewCntBase

/-!
# Slot-Count Selection & Auxiliary Counter Updates in `alloc_slot` (`AllocSlotNewCnt`)

Verifies `alloc_slotAtom` cut-points `0x278 .. 0x438` and `0x534 .. 0x62c`
(`__malloc_alloc_meta` call, `small_cnt_tab` / `med_cnt_tab` lookup & halving loops,
`bounces` / `unmap_seq` / `seq` updates, and single-slot / medium count adjustments),
connecting empty-ring paths (`0x278` and `0x280`) to either:
- root `mmap` group allocation at `0x43c`, or
- nested parent-slot carving at `0x664`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. Pre-`mmap` Count & Page-Aligned Length Helpers -/

/-- Pre-`mmap` count and page-aligned byte-length invariant produced at `alloc_slot+0x43c`
    (`x20 = cnt`, `x26 = pgLen`), consumed by `AllocSlotNewMmap`. -/
def RootMmapPre (sc req cnt pgLen : Nat) : Prop :=
  7 ≤ sc ∧ sc < 48 ∧ 1 ≤ cnt ∧ cnt ≤ 32 ∧
  ((cnt * Pure.sizeClassStride sc ≤ 0xfffff ∧
      pgLen = Arm64.Process.pageAlignUp (cnt * Pure.sizeClassStride sc + 16) ∧
      (cnt = 1 → 27 ≤ sc)) ∨
    (cnt = 1 ∧ 28 ≤ sc ∧ pgLen = Arm64.Process.pageAlignUp (req + 20)))

theorem pageAlignUp_bv64 {m k : Nat} (hpos : 1 ≤ m + k) (hbnd : m + k ≤ 1048576) :
    ((0#64 - BitVec.ofNat 64 k - BitVec.ofNat 64 m) &&& (0x1000#64 - 1#64)) +
      (BitVec.ofNat 64 m + BitVec.ofNat 64 k) =
      BitVec.ofNat 64 (Arm64.Process.pageAlignUp (m + k)) := by
  have hmask : (0x1000#64 : BitVec 64) - 1#64 = BitVec.ofNat 64 (2 ^ 12 - 1) := rfl
  have hsub : 0#64 - BitVec.ofNat 64 k - BitVec.ofNat 64 m = 0#64 - BitVec.ofNat 64 (m + k) := by
    rw [BitVec.sub_sub, ← BitVec.ofNat_add (n := 64), Nat.add_comm k m]
  rw [hmask, hsub, ← BitVec.ofNat_add (n := 64) m k]
  have hand_mod : ((0#64 - BitVec.ofNat 64 (m + k)) &&& BitVec.ofNat 64 (2 ^ 12 - 1)).toNat =
      (0#64 - BitVec.ofNat 64 (m + k)).toNat % 4096 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat]
    exact Nat.and_two_pow_sub_one_eq_mod _ 12
  let M := 2 ^ 64
  have hM_mod : M % 4096 = 0 := by decide
  have hM_gt : 2097152 < M := by decide
  have hneg_mod : (0#64 - BitVec.ofNat 64 (m + k)).toNat % 4096 = (4096 - (m + k) % 4096) % 4096 := by
    have hto : (0#64 - BitVec.ofNat 64 (m + k)).toNat = M - (m + k) := by
      rw [BitVec.toNat_sub]; change (M - (m + k) % M + 0) % M = M - (m + k)
      rw [Nat.mod_eq_of_lt (by omega : m + k < M), Nat.add_zero,
          Nat.mod_eq_of_lt (by omega : M - (m + k) < M)]
    rw [hto]; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, hand_mod, hneg_mod, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  change (((4096 - (m + k) % 4096) % 4096 + (m + k) % M) % M) = Arm64.Process.pageAlignUp (m + k) % M
  rw [Nat.mod_eq_of_lt (by omega : m + k < M)]
  have hpg : (4096 - (m + k) % 4096) % 4096 + (m + k) = Arm64.Process.pageAlignUp (m + k) := by
    unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
  rw [hpg]

theorem cnt_override_570_prod {sc c : Nat} (hsc : sc < 48)
    (hc : (sc % 4 = 0 ∧ (c = 3 ∨ c = 5)) ∨ (sc % 4 = 1 ∧ c = 2) ∨ (sc % 4 = 2 ∧ c = 3)) :
    c * Pure.sizeClassStride sc ≤ 0xfffff := by
  obtain ⟨h0, h1, h2⟩ := (by decide : ∀ s : Fin 48,
      (s.val % 4 = 0 → 5 * Pure.sizeClassStride s.val ≤ 0xfffff) ∧
      (s.val % 4 = 1 → 2 * Pure.sizeClassStride s.val ≤ 0xfffff) ∧
      (s.val % 4 = 2 → 3 * Pure.sizeClassStride s.val ≤ 0xfffff)) ⟨sc, hsc⟩
  dsimp only at h0 h1 h2
  rcases hc with ⟨hm0, rfl | rfl⟩ | ⟨hm1, rfl⟩ | ⟨hm2, rfl⟩
  · have := h0 hm0; omega
  · exact h0 hm0
  · exact h1 hm1
  · exact h2 hm2


/-! ## 2. Entry at `0x280` (`__malloc_alloc_meta` + Count Selection) -/

/-- Opaque bundle of all `allocMetaStateSepAt` atoms other than `usage_by_class[sc]`. -/
@[irreducible] def mallocCtxNonUsageSepAt (vg : VaGranularity) (pl : LinkPlacement) (st : Pure.MallocngState)
    (sc physBudget slotsBudget : Nat) : SepProp :=
  let ctxAddr := pl.atomAddr malloc_contextAtom.id
  mallocCtxHeadSep ctxAddr st ∗
  ptsToU32 (ctxAddr + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗
  mallocCtxMidSep ctxAddr st ∗
  mallocCtxActiveSep ctxAddr st ∗
  mallocCtxUsageRestSep ctxAddr st sc ∗
  mallocCtxUnmapSep ctxAddr st ∗
  mallocCtxBouncesSep ctxAddr st ∗
  ptsTo (ctxAddr + 0x390#64) .full [st.seq] ∗
  mallocCtxTailSepAt vg ctxAddr st physBudget slotsBudget

abbrev mallocCtxNonUsageSep (pl : LinkPlacement) (st : Pure.MallocngState)
    (sc physBudget slotsBudget : Nat) : SepProp :=
  mallocCtxNonUsageSepAt .gib64 pl st sc physBudget slotsBudget

theorem allocMetaStateSep_eq_usage_split {vg : VaGranularity} (pl : LinkPlacement) (st : Pure.MallocngState)
    {sc : Nat} (hsc : sc < 48) (physBudget slotsBudget : Nat) :
    allocMetaStateSepAt vg pl st physBudget slotsBudget =
      (ptsToU64 (pl.atomAddr malloc_contextAtom.id + BitVec.ofNat 64 (0x1d0 + 8 * sc)) .full
        (st.usageByClass.getD sc 0#64) ∗
        mallocCtxNonUsageSepAt vg pl st sc physBudget slotsBudget) := by
  rw [allocMetaStateSep_eq_slotFields pl st physBudget slotsBudget]
  rw [mallocCtxUsageSep_extract (pl.atomAddr malloc_contextAtom.id) st hsc]
  unfold mallocCtxNonUsageSepAt; dsimp only; ac_rfl

/-- Combined postcondition of `__malloc_alloc_meta` across both `fastOnly = true` and `fastOnly = false`
    dispatched on `st1.freeMetaRing ≠ [] ∨ 0 < st1.availMetaCount`. -/
def AllocMetaCallStep (fastOnly : Bool) (st1 st2 : Pure.MallocngState)
    (physB1 slotsB1 physB2 slotsB2 : Nat) : Prop :=
  (st2.metaAreas.length = st1.metaAreas.length ∧
    st2.freeMetaRing.length + st2.availMetaCount + 1 = st1.freeMetaRing.length + st1.availMetaCount ∧
    physB2 = physB1 ∧
    slotsB2 = slotsB1) ∨
  (fastOnly = false ∧
    st1.freeMetaRing = [] ∧
    st1.availMetaCount = 0 ∧
    st2.metaAreas.length = st1.metaAreas.length + 1 ∧
    st2.freeMetaRing = [] ∧
    st2.availMetaCount = 100 ∧
    4096 + physB2 = physB1 ∧
    physB1 - 4096 ≤ physB2 ∧
    physB2 ≤ physB1 ∧
    slotsB1 - 2 ≤ slotsB2 ∧
    slotsB2 ≤ slotsB1)

theorem AllocMetaCallStep.metaSupplyStep {fastOnly : Bool}
    {st1 st2 : Pure.MallocngState} {physB1 slotsB1 physB2 slotsB2 : Nat}
    (hstep : AllocMetaCallStep fastOnly st1 st2 physB1 slotsB1 physB2 slotsB2) :
    Pure.MetaSupplyStep st1 st2 := by
  rcases hstep with ⟨hma, hfm, _, _⟩ | ⟨_, hf0, hav0, hma, hf2, hav', _, _, _, _, _⟩
  · exact Or.inl ⟨hma, hfm⟩
  · exact Or.inr ⟨hf0, hav0, hma, hf2, hav'⟩

theorem AllocMetaCallStep.heapPhysUsed_eq {fastOnly : Bool}
    {st1 st2 : Pure.MallocngState} {physB1 slotsB1 physB2 slotsB2 : Nat}
    (hgrps : st2.groups = st1.groups)
    (hstep : AllocMetaCallStep fastOnly st1 st2 physB1 slotsB1 physB2 slotsB2) :
    Pure.heapPhysUsed st2 + physB2 = Pure.heapPhysUsed st1 + physB1 := by
  unfold Pure.heapPhysUsed
  rw [hgrps]
  rcases hstep with ⟨hma, _, hp_eq, _⟩ | ⟨_, _, _, hma, _, _, hp_ex, _, _, _, _⟩ <;> omega

theorem AllocMetaCallStep.heapSlotsUsed_le {fastOnly : Bool}
    {st1 st2 : Pure.MallocngState} {physB1 slotsB1 physB2 slotsB2 : Nat}
    (hgrps : st2.groups = st1.groups)
    (hstep : AllocMetaCallStep fastOnly st1 st2 physB1 slotsB1 physB2 slotsB2) :
    Pure.heapSlotsUsed st1 + slotsB1 ≤ Pure.heapSlotsUsed st2 + slotsB2 := by
  unfold Pure.heapSlotsUsed Pure.mappedGroupCount
  rw [hgrps]
  rcases hstep with ⟨hma, _, _, hs_eq⟩ | ⟨_, _, _, hma, _, _, _, _, _, hs_lo, _⟩ <;> omega

theorem AllocMetaCallStep.poolStructInvWithInFlight {fastOnly : Bool}
    {st1 st2 : Pure.MallocngState} {m : BitVec 64}
    {physB1 slotsB1 physB2 slotsB2 k : Nat}
    (hp : Pure.PoolStructInvWithInFlight st1 k)
    (ham : Pure.AllocMetaPostPure st1 st2 m)
    (hstep : AllocMetaCallStep fastOnly st1 st2 physB1 slotsB1 physB2 slotsB2) :
    Pure.PoolStructInvWithInFlight st2 (k + 1) ∧
    Pure.slottedUserAllocCount st2 = Pure.slottedUserAllocCount st1 ∧
    Pure.mmap63UserAllocCount st2 = Pure.mmap63UserAllocCount st1 ∧
    (∀ gidLo, Pure.slottedUserAllocCountAfter st2 gidLo = Pure.slottedUserAllocCountAfter st1 gidLo) := by
  refine AllocMetaPostPure_poolStructInvWithInFlight hp ham ?_
  rcases hstep with ⟨hma, hfm, _, _⟩ | ⟨_, hf0, hav0, hma, hf2, hav', _, _, _, _, _⟩
  · exact Or.inl ⟨hma, hfm⟩
  · exact Or.inr ⟨hav0, hma, by rw [hf0, hf2], hav'⟩

private theorem malloc_alloc_meta_mode_sym_ok {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat) (fastOnly : Bool)
    (hpl : MallocngPlacement pl) :
    AbiCallOk onExit (pl.symAddr "__malloc_alloc_meta")
      (MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocMetaSpecAt vg pl st physBudget slotsBudget fastOnly) := by
  cases fastOnly
  · exact malloc_alloc_meta_core_sym_ok_at deps auxvPtr pairs randPtr rand16 secureByte st physBudget slotsBudget hpl
  · exact malloc_alloc_meta_fast_core_sym_ok_at deps auxvPtr pairs randPtr rand16 secureByte st physBudget slotsBudget hpl

/-- Steps `alloc_slot+0x280 .. 0x358` + `0x3b0 .. 0x3d0` (matching `hcont_280` of `allocSlot_dequeue_44`)
    into nested parent-slot carving at `0x664` or root `mmap` / auxiliary updates at `0x35c`. -/
theorem allocSlot_new_cnt_280 {vg : VaGranularity} {fastOnly : Bool} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    {rb0 rb : MachineRegs} {sc req : Nat} {st0 st1 : Pure.MallocngState}
    {physBudget' slotsBudget' : Nat} {post : BitVec 64 → SepProp}
    (hpl : MallocngPlacement pl)
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : allocSlotStackNeed sc ≤ rb0.sp.toNat)
    (hsimd : AllocSlotSimd rb0 rb) (hsc : sc < 48)
    (hx21 : rb.x21 = BitVec.ofNat 64 sc) (hx22 : rb.x22 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id))
    (hx23 : rb.x23 = BitVec.ofNat 64 sc) (hx25 : rb.x25 = BitVec.ofNat 64 req)
    (hinv1 : Pure.MallocngStateInv st1) (hring1 : st1.activeRings[sc]? = some [])
    (hring_lt1 : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]?)
    (htbl1 : st1.allocTable = st0.allocTable) (hmono1 : Pure.AllocSlotMetaMono st0 st1)
    (ham_budget : if fastOnly then st1.freeMetaRing ≠ [] ∨ 0 < st1.availMetaCount
      else 16384 ≤ physBudget' ∧ 4 ≤ slotsBudget' ∧ metaShiftGuardAt vg st1 0)
    (hphys_cap1 : 4096 * st1.metaAreas.length + (st1.groups.map Pure.GroupDesc.physBytes).sum +
      physBudget' ≤ maxHeapPhysInit vg)
    (hcont_664 : ∀ (rb' : MachineRegs) (st2 : Pure.MallocngState) (m : BitVec 64)
      (cnt physBudget2 slotsBudget2 : Nat),
      AllocSlotSimd rb0 rb' → Pure.MallocngStateInv st2 → CarvedMetaOk st2 m →
      Pure.AllocMetaPostPure st1 st2 m →
      AllocMetaCallStep fastOnly st1 st2 physBudget' slotsBudget' physBudget2 slotsBudget2 →
      st2.groups = st1.groups → st2.activeRings[sc]? = some [] →
      (∀ k, k < sc → st2.activeRings[k]? = st0.activeRings[k]?) →
      st2.allocTable = st0.allocTable → Pure.AllocSlotMetaMono st0 st2 →
      physBudget' - 4096 ≤ physBudget2 → physBudget2 ≤ physBudget' →
      slotsBudget' - 2 ≤ slotsBudget2 → slotsBudget2 ≤ slotsBudget' →
      4096 * st2.metaAreas.length + (st2.groups.map Pure.GroupDesc.physBytes).sum +
        physBudget2 ≤ maxHeapPhysInit vg →
      ReachableSlotCnt sc (st2.usageByClass.getD sc 0#64).toNat cnt →
      2 ≤ cnt → cnt ≤ 31 → cnt * Pure.sizeClassStride sc + 16 ≤ 2048 →
      rb'.x0 = BitVec.ofNat 64 (cnt * Pure.sizeClassStride sc) → rb'.x19 = m → rb'.x20 = BitVec.ofNat 64 cnt →
      rb'.x21 = BitVec.ofNat 64 sc → rb'.x22 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id) →
      rb'.x23 = BitVec.ofNat 64 sc → rb'.x24 = BitVec.ofNat 64 (Pure.sizeClassStride sc) →
      rb'.x25 = BitVec.ofNat 64 req → rb'.x26 = Arm64.Obj.pageOf (pl.atomAddr malloc_size_classesAtom.id) →
      rb'.x27 = BitVec.ofNat 64 (Pure.sizeClassStride sc) → rb'.x28 = BitVec.ofNat 64 cnt →
      Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x664#64)
        (ctx ∗ regsOwn rb' ∗ allocSlotFullStackSep rb0 (rb0.sp - 0x60#64) sc ∗
          ptsToU64 m .full 0#64 ∗ ptsToU64 (m + 8#64) .full 0#64 ∗ ptsToUninit (m + 16#64) 24 ∗
          allocMetaStateSepAt vg pl st2 physBudget2 slotsBudget2 ∗ sepList (groupSepAt vg) st2.groups) post)
    (hcont_35c : ∀ (rb' : MachineRegs) (st2 : Pure.MallocngState) (m : BitVec 64)
      (cnt physBudget2 slotsBudget2 : Nat),
      AllocSlotSimd rb0 rb' → Pure.MallocngStateInv st2 → CarvedMetaOk st2 m →
      Pure.AllocMetaPostPure st1 st2 m →
      AllocMetaCallStep fastOnly st1 st2 physBudget' slotsBudget' physBudget2 slotsBudget2 →
      st2.groups = st1.groups → st2.activeRings[sc]? = some [] →
      (∀ k, k < sc → st2.activeRings[k]? = st0.activeRings[k]?) →
      st2.allocTable = st0.allocTable → Pure.AllocSlotMetaMono st0 st2 →
      physBudget' - 4096 ≤ physBudget2 → physBudget2 ≤ physBudget' →
      slotsBudget' - 2 ≤ slotsBudget2 → slotsBudget2 ≤ slotsBudget' →
      4096 * st2.metaAreas.length + (st2.groups.map Pure.GroupDesc.physBytes).sum +
        physBudget2 ≤ maxHeapPhysInit vg →
      ReachableSlotCnt sc (st2.usageByClass.getD sc 0#64).toNat cnt →
      2048 < cnt * Pure.sizeClassStride sc + 16 →
      7 ≤ sc → 1 ≤ cnt → cnt ≤ 32 → cnt * Pure.sizeClassStride sc ≤ 0xfffff → (cnt = 1 → 27 ≤ sc) →
      rb'.x0 = BitVec.ofNat 64 (cnt * Pure.sizeClassStride sc) → rb'.x2 = st2.usageByClass.getD sc 0#64 →
      rb'.x4 = 4096#64 → rb'.x6 = BitVec.ofNat 64 (4 * cnt) →
      rb'.x19 = m → rb'.x20 = BitVec.ofNat 64 cnt →
      rb'.x21 = BitVec.ofNat 64 sc → rb'.x22 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id) →
      rb'.x23 = BitVec.ofNat 64 sc → rb'.x24 = BitVec.ofNat 64 (Pure.sizeClassStride sc) →
      rb'.x25 = BitVec.ofNat 64 req → rb'.x26 = Arm64.Obj.pageOf (pl.atomAddr malloc_size_classesAtom.id) →
      rb'.x27 = BitVec.ofNat 64 (Pure.sizeClassStride sc) → rb'.x28 = BitVec.ofNat 64 cnt →
      Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x35c#64)
        (ctx ∗ regsOwn rb' ∗ allocSlotFullStackSep rb0 (rb0.sp - 0x60#64) sc ∗
          ptsToU64 m .full 0#64 ∗ ptsToU64 (m + 8#64) .full 0#64 ∗ ptsToUninit (m + 16#64) 24 ∗
          allocMetaStateSepAt vg pl st2 physBudget2 slotsBudget2 ∗ sepList (groupSepAt vg) st2.groups) post) :
    Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x280#64)
      (ctx ∗ regsOwn rb ∗ allocSlotFullStackSep rb0 (rb0.sp - 0x60#64) sc ∗
        allocMetaStateSepAt vg pl st1 physBudget' slotsBudget' ∗ sepList (groupSepAt vg) st1.groups) post := by
  have hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  have hro_sc : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  have hro_sm : ctx ⊢ RODataAtomLoaded small_cnt_tabAtom pl :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  have hro_med : ctx ⊢ RODataAtomLoaded med_cnt_tabAtom pl :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  have hlibc_pg : ctx ⊢ ptsToU64 (pl.symAddr "__libc" + 0x30#64) .discarded 4096#64 :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx MallocngLibcAuxvCtx LibcPostInitCtx; sep_frame)
  refine Reaches.assert_pure (Entails.trans (sepConj_elim_left _ _)
      (Entails.trans hro_sc (roDataAtomLoaded_bounds malloc_size_classesAtom pl))) fun hsc_bnd => ?_
  have hsc_id : malloc_size_classesAtom.id = malloc_size_classesAtomId := rfl
  have hmca_id : malloc_contextAtom.id = malloc_contextAtomId := rfl
  have hsc_al : (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * sc)).toNat % 2 = 0 ∧
      (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * sc)).toNat + 2 ≤ 2 ^ 64 := by
    rw [← hsc_id]; have hal : Nat.max malloc_size_classesAtom.align 1 % 2 = 0 := by decide
    have hsz : malloc_size_classesAtom.size = 96 := by decide
    have hpow : 2 ^ 48 < 2 ^ 64 := by decide
    rw [hsz] at hsc_bnd
    have hal2 : (pl.atomAddr malloc_size_classesAtom.id).toNat % 2 = 0 :=
      Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans (Nat.dvd_iff_mod_eq_zero.mpr hal) (Nat.dvd_iff_mod_eq_zero.mpr hsc_bnd.1))
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * sc < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (pl.atomAddr malloc_size_classesAtom.id).toNat + 2 * sc < 2 ^ 64)]
    exact ⟨by omega, by omega⟩
  obtain ⟨hsc_align2, hsc_bound2⟩ := hsc_al
  have hlsl1 : (BitVec.ofNat 64 sc) <<< 1 = BitVec.ofNat 64 (2 * sc) :=
    (by decide : ∀ s : Fin 48, (BitVec.ofNat 64 s.val) <<< 1 = BitVec.ofNat 64 (2 * s.val)) ⟨sc, hsc⟩
  rw [← hlsl1] at hsc_align2 hsc_bound2
  generalize hu16_eq : BitVec.ofNat 16 (Pure.sizeClassUnits sc) = u16
  have hro_u16 : ctx ⊢ ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 sc <<< 1) .discarded u16 := by
    rw [hlsl1, ← hsc_id, ← hu16_eq]; exact Entails.trans hro_sc (roData_sizeClass_u16 hsc)
  refine Reaches.dupl_pers (Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗
      ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 sc <<< 1) .discarded u16 ∗
      allocSlotFullStackSep rb0 (rb0.sp - 0x60#64) sc ∗
      allocMetaStateSepAt vg pl st1 physBudget' slotsBudget' ∗ sepList (groupSepAt vg) st1.groups)
    (Entails.trans (sepConj_mono_left _ hro_u16) (Entails.of_eq (by ac_rfl))) ?_)
  have hsp'_al : (rb0.sp - 0x60#64).toNat % 16 = 0 :=
    sp_sub96_aligned16 hsp0 (by unfold allocSlotStackNeed at hsp_bound; omega)
  have hcap144 : 144 ≤ allocSlotStackNeed sc - 96 := by unfold allocSlotStackNeed; omega
  have hven_am := hpl.ven_as_am
  generalize huf_eq : decide (st1.freeMetaRing ≠ [] ∨ 0 < st1.availMetaCount) = useFast
  have ham_ok : AbiCallOk onExit (pl.symAddr "__malloc_alloc_meta") ctx
      (allocMetaSpecAt vg pl st1 physBudget' slotsBudget' useFast) :=
    AbiCallOk.mono_ctx hctx (malloc_alloc_meta_mode_sym_ok deps auxvPtr pairs randPtr rand16 secureByte
      st1 physBudget' slotsBudget' useFast hpl)
  have hrb : rb = { etaRegs rb with sp := rb0.sp - 0x60#64, x21 := BitVec.ofNat 64 sc, x22 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId), x23 := BitVec.ofNat 64 sc, x25 := BitVec.ofNat 64 req } := by
    dsimp only [etaRegs]; conv => lhs; rw [MachineRegs.eta_eq rb, hsimd.sp_eq, hx21, hx22, hmca_id, hx23, hx25, AtomSep.SimdRegs.eta_eq rb.simd]
  dsimp only [etaRegs] at hrb; unfold allocSlotFullStackSep; rw [hrb]
  sym_steps 2; rw [add_pageOf_lo12Of]; sym_steps 1; rw [← hu16_eq]; sym_steps 2
  refine cnt_reaches_with_regs fun rb_pre hrb_pre => ?_
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb_pre ∗
      ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      ptsTo (rb0.sp - 0x60#64 + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
      ptsTo (rb0.sp - 0x60#64 + 0x20#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
      ptsTo (rb0.sp - 0x60#64 + 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
      ptsTo (rb0.sp - 0x60#64 + 0x40#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
      ptsTo (rb0.sp - 0x60#64 + 0x50#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
      StackBelow (rb0.sp - 0x60#64) (allocSlotStackNeed sc - 96) ∗
      (allocMetaSpecAt vg pl st1 physBudget' slotsBudget' useFast).pre rb_pre ∗ sepList (groupSepAt vg) st1.groups)
    (by
      unfold allocMetaSpecAt; dsimp only
      cases useFast
      · dsimp only
        have hnot : ¬ (st1.freeMetaRing ≠ [] ∨ 0 < st1.availMetaCount) := of_decide_eq_false huf_eq
        cases fastOnly with
        | true => exfalso; exact hnot (by simpa using ham_budget)
        | false =>
          obtain ⟨hp_ge, hs_ge, hmguard1⟩ :
              16384 ≤ physBudget' ∧ 4 ≤ slotsBudget' ∧ metaShiftGuardAt vg st1 0 := by
            simpa using ham_budget
          have _ : Pure.MallocngStateInv st1 ∧ 16384 ≤ physBudget' ∧ 4 ≤ slotsBudget' ∧
              4096 * st1.metaAreas.length + (st1.groups.map Pure.GroupDesc.physBytes).sum +
                physBudget' ≤ maxHeapPhysInit vg ∧
              metaShiftGuardAt vg st1 0 := ⟨hinv1, hp_ge, hs_ge, hphys_cap1, hmguard1⟩
          sep_frame
      · dsimp only
        have _ : Pure.MallocngStateInv st1 ∧ (st1.freeMetaRing ≠ [] ∨ 0 < st1.availMetaCount) ∧
            4096 * st1.metaAreas.length + (st1.groups.map Pure.GroupDesc.physBytes).sum +
              physBudget' ≤ maxHeapPhysInit vg := ⟨hinv1, of_decide_eq_true huf_eq, hphys_cap1⟩
        sep_frame) ?_
  have hsp_pre : rb_pre.sp = rb0.sp - 0x60#64 := by subst hrb_pre; rfl
  have hsp_pre_al : rb_pre.sp.toNat % 16 = 0 := by rw [hsp_pre]; exact hsp'_al
  unfold allocMetaSpecAt; dsimp only
  rw [← hsp_pre]
  sym_call ham_ok
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun st2 => Reaches.exists_left fun physBudget2 =>
    Reaches.exists_left fun slotsBudget2 => ?_
  refine Reaches.assert_pure (φ := (Pure.AllocMetaPostPure st1 st2 rb_ret.x0 ∧
      physBudget' - 4096 ≤ physBudget2 ∧ physBudget2 ≤ physBudget' ∧
      slotsBudget' - 2 ≤ slotsBudget2 ∧ slotsBudget2 ≤ slotsBudget' ∧
      4096 * st2.metaAreas.length + (st2.groups.map Pure.GroupDesc.physBytes).sum +
        physBudget2 ≤ maxHeapPhysInit vg) ∧
      AllocMetaStepOutcome useFast st1 st2 physBudget' slotsBudget' physBudget2 slotsBudget2)
      (by sep_frame) ?_
  rintro ⟨⟨hpost_am, hphys_lo2, hphys_hi2, hslots_lo2, hslots_hi2, hphys_cap2⟩, hstep_raw⟩
  have hstep_am : AllocMetaCallStep fastOnly st1 st2 physBudget' slotsBudget' physBudget2 slotsBudget2 := by
    rcases hstep_raw with ⟨_, hma, hfm, hp_eq, hs_eq⟩ | ⟨huf_false, hma, hfm, hav', hp1, hp2, hs1, hs2, hf0, hav0, hp_ex⟩
    · exact Or.inl ⟨hma, hfm, hp_eq, hs_eq⟩
    · have hnot : ¬ (st1.freeMetaRing ≠ [] ∨ 0 < st1.availMetaCount) :=
        of_decide_eq_false (huf_eq.trans huf_false)
      have hfo : fastOnly = false := by
        cases fastOnly with
        | false => rfl
        | true => exfalso; exact hnot (by simpa using ham_budget)
      exact Or.inr ⟨hfo, hf0, hav0, hma, hfm.trans hf0, hav', hp_ex, hp1, hp2, hs1, hs2⟩
  have hcarved := CarvedMetaOk.of_allocMeta hpost_am
  have hgrps2 : st2.groups = st1.groups := hpost_am.2.2.1
  have hring2 : st2.activeRings[sc]? = some [] := by rw [hpost_am.2.2.2.1]; exact hring1
  have hring_lt2 : ∀ k, k < sc → st2.activeRings[k]? = st0.activeRings[k]? := fun k hk => by
    rw [hpost_am.2.2.2.1]; exact hring_lt1 k hk
  have htbl2 : st2.allocTable = st0.allocTable := (AllocMetaPostPure_allocTable_eq hpost_am).trans htbl1
  have hx24_27 : rb_pre.x24 = BitVec.ofNat 64 (Pure.sizeClassStride sc) ∧
      rb_pre.x27 = BitVec.ofNat 64 (Pure.sizeClassStride sc) := by
    rw [hrb_pre]; dsimp only
    refine (fun (s' : Fin 48) (hs' : s'.val = sc) => ?_) ⟨sc, hsc⟩ rfl
    rw [← hs']; clear hs'; revert s'; decide
  have hsimd_ret : AllocSlotSimd rb0 rb_ret :=
    AllocSlotSimd.of_call ⟨hsp_pre, by subst hrb_pre; exact hsimd.d8_eq, by subst hrb_pre; exact hsimd.d9_eq,
      by subst hrb_pre; exact hsimd.d10_eq, by subst hrb_pre; exact hsimd.d11_eq,
      by subst hrb_pre; exact hsimd.d12_eq, by subst hrb_pre; exact hsimd.d13_eq,
      by subst hrb_pre; exact hsimd.d14_eq, by subst hrb_pre; exact hsimd.d15_eq⟩ hcs
  let F_post : SepProp := allocSlotFullStackSep rb0 (rb0.sp - 0x60#64) sc ∗
    ptsToU64 rb_ret.x0 .full 0#64 ∗ ptsToU64 (rb_ret.x0 + 8#64) .full 0#64 ∗
    ptsToUninit (rb_ret.x0 + 16#64) 24 ∗ allocMetaStateSepAt vg pl st2 physBudget2 slotsBudget2 ∗
    sepList (groupSepAt vg) st2.groups
  simp only [sepConj_assoc]
  refine cnt_reaches_with_regs fun rb_a hrb_a => ?_
  refine Reaches.dupl_pers (Reaches.mono_pre (P' := ctx ∗ regsOwn rb_a ∗
      ptsToU64 (pl.symAddr "__libc" + 0x30#64) .discarded 4096#64 ∗ F_post)
    (by
      dsimp only [F_post]; rw [hsp_pre, hgrps2]; unfold allocSlotFullStackSep
      exact Entails.trans (sepConj_mono_left _ hlibc_pg) (by sep_frame)) ?_)
  have hlibc30_al : (pl.symAddr "__libc" + 0x30#64).toNat % 8 = 0 := by
    have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
    have hb := hpl.libc_bound; have hal := hpl.libc_align
    rw [BitVec.toNat_add]; change ((pl.symAddr "__libc").toNat + 48) % 2 ^ 64 % 8 = 0
    rw [Nat.mod_eq_of_lt (by omega : (pl.symAddr "__libc").toNat + 48 < 2 ^ 64)]; omega
  have hlibc30_bnd : (pl.symAddr "__libc" + 0x30#64).toNat + 8 ≤ 2 ^ 64 := by
    have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
    have hb := hpl.libc_bound; rw [BitVec.toNat_add]
    change ((pl.symAddr "__libc").toNat + 48) % 2 ^ 64 + 8 ≤ 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega : (pl.symAddr "__libc").toNat + 48 < 2 ^ 64)]; omega
  have husage_off : (BitVec.ofNat 64 sc + 0x3a#64) <<< 3 = BitVec.ofNat 64 (0x1d0 + 8 * sc) :=
    (by decide : ∀ s : Fin 48, (BitVec.ofNat 64 s.val + 0x3a#64) <<< 3 = BitVec.ofNat 64 (0x1d0 + 8 * s.val)) ⟨sc, hsc⟩
  have hus_al : (pl.atomAddr malloc_contextAtomId + (BitVec.ofNat 64 sc + 0x3a#64) <<< 3).toNat % 8 = 0 := by
    rw [husage_off, ← hmca_id]; exact ctxAddr_off_align8 (0x1d0 + 8 * sc) hpl.ctx_align hpl.ctx_bound (by omega) (by omega)
  have hus_bnd : (pl.atomAddr malloc_contextAtomId + (BitVec.ofNat 64 sc + 0x3a#64) <<< 3).toNat + 8 ≤ 2 ^ 64 := by
    rw [husage_off, ← hmca_id]; exact ctxAddr_off_bound (0x1d0 + 8 * sc) 8 hpl.ctx_bound (by omega)
  have hx0_a : rb_a.x0 = rb_ret.x0 := by subst hrb_a; rfl
  have hx21_a : rb_a.x21 = BitVec.ofNat 64 sc := by subst hrb_a; dsimp only; subst hrb_pre; rfl
  have hx22_a : rb_a.x22 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId) := by subst hrb_a; dsimp only; subst hrb_pre; rfl
  have hx23_a : rb_a.x23 = BitVec.ofNat 64 sc := by subst hrb_a; dsimp only; subst hrb_pre; rfl
  have hx24_a : rb_a.x24 = BitVec.ofNat 64 (Pure.sizeClassStride sc) := by subst hrb_a; dsimp only; exact hx24_27.1
  have hx25_a : rb_a.x25 = BitVec.ofNat 64 req := by subst hrb_a; dsimp only; subst hrb_pre; rfl
  have hx26_a : rb_a.x26 = Arm64.Obj.pageOf (pl.atomAddr malloc_size_classesAtomId) := by subst hrb_a; dsimp only; subst hrb_pre; rfl
  have hx27_a : rb_a.x27 = BitVec.ofNat 64 (Pure.sizeClassStride sc) := by subst hrb_a; dsimp only; exact hx24_27.2
  have hsp_a : rb_a.sp = rb0.sp - 0x60#64 := by subst hrb_a; dsimp only; exact hsp_pre
  have hrb_ret : rb_a = { etaRegs rb_a with x0 := rb_ret.x0, x21 := BitVec.ofNat 64 sc, x22 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId), x23 := BitVec.ofNat 64 sc, x24 := BitVec.ofNat 64 (Pure.sizeClassStride sc), x25 := BitVec.ofNat 64 req, x26 := Arm64.Obj.pageOf (pl.atomAddr malloc_size_classesAtomId), x27 := BitVec.ofNat 64 (Pure.sizeClassStride sc) } := by
    dsimp only [etaRegs]; conv => lhs; rw [MachineRegs.eta_eq rb_a, hx0_a, hx21_a, hx22_a, hx23_a, hx24_a, hx25_a, hx26_a, hx27_a, AtomSep.SimdRegs.eta_eq rb_a.simd]
  dsimp only [etaRegs] at hrb_ret; rw [hrb_ret]; sym_steps 1; sym_branch hmz
  · exfalso; exact hcarved.nz (by simpa using hmz)
  · sym_steps 1; rw [add_pageOf_lo12Of]; sym_steps 4
    dsimp only [F_post]
    rw [allocMetaStateSep_eq_usage_split pl st2 hsc physBudget2 slotsBudget2, hmca_id, ← husage_off]
    sym_steps 1
    rw [husage_off, ← hmca_id]
    refine cnt_reaches_with_regs fun rb_b hrb_b => Reaches.mono_pre (P' := ctx ∗ regsOwn rb_b ∗ F_post)
      (by dsimp only [F_post]; rw [allocMetaStateSep_eq_usage_split pl st2 hsc physBudget2 slotsBudget2]; sep_frame) ?_
    have h_join : ∀ (cnt : Nat) (rb3 : MachineRegs), CntRegsPres rb_b rb3 →
        1 ≤ cnt → cnt ≤ 32 → cnt * Pure.sizeClassStride sc ≤ 0xfffff →
        (sc ≤ 8 → 4 ≤ cnt ∧ cnt ≤ 31) → (sc ≤ 6 → cnt * Pure.sizeClassStride sc + 16 ≤ 2048) →
        (9 ≤ sc → sc ≤ 26 → sc % 4 < 3 → 3 ≤ cnt) →
        (if sc ≤ 8 then
           cnt = (Pure.smallCntTabBytes.getD
             (3 * sc + Pure.exactSmallCntIdx sc (st2.usageByClass.getD sc 0#64).toNat) 0#8).toNat
         else cnt = medHalve2Nat (Pure.sizeClassStride sc) 5
           (medHalve1Nat (st2.usageByClass.getD sc 0#64).toNat 5
             ((Pure.medCntTabBytes.getD (sc % 4) 0#8).toNat))) →
        rb3.x20 = BitVec.ofNat 64 cnt →
        Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x334#64) (ctx ∗ regsOwn rb3 ∗ F_post) post := by
      intro cnt rb3 hp3 hc1 hc32 hprod hsm hfit6 hmed3 hreach0 hx20_3
      have mk_reach : ∀ cnt',
          cnt' = (if cnt == 1 && decide (Pure.sizeClassStride sc + 16 ≤ 2048) then 2 else cnt) →
          ReachableSlotCnt sc (st2.usageByClass.getD sc 0#64).toNat cnt' := by
        intro cnt' hcnt'_eq
        unfold ReachableSlotCnt Pure.exactAllocSlotCnt
        by_cases hle8 : sc ≤ 8
        · have hc4 := (hsm hle8).1
          have hne1 : (cnt == 1) = false := beq_eq_false_iff_ne.mpr (by omega)
          have hce : cnt' = cnt := by rw [hcnt'_eq, hne1]; simp
          simp only [hle8, ↓reduceIte, hce]
          simpa [hle8] using hreach0
        · simp only [hle8, ↓reduceIte, Pure.allocSlotCnt, Pure.allocSlotBaseCnt]
          have hcm : cnt = medHalve2Nat (Pure.sizeClassStride sc) 5
              (medHalve1Nat (st2.usageByClass.getD sc 0#64).toNat 5
                ((Pure.medCntTabBytes.getD (sc % 4) 0#8).toNat)) := by
            simpa [hle8] using hreach0
          rw [← medHalve1Nat_eq_pure, ← medHalve2Nat_eq_pure, ← hcm]
          exact hcnt'_eq
      refine step_join_334_sharp hcode hsc hc1 hc32 hprod hsm hfit6 hmed3
        (hp3.x4_eq.trans (by subst hrb_b; rfl)) hx20_3 (hp3.x24_eq.trans (by subst hrb_b; rfl))
        (fun cnt' rb' hp4 hcnt'_eq hc2' hc31' hfit' hx0' hx20' => ?_)
        (fun cnt' rb' hp4 hcnt'_eq hsc7 hc1' hc32' hprod' hc1_27 hgt' hx0' hx6' hx20' => ?_)
      · exact hcont_664 rb' st2 rb_ret.x0 cnt' physBudget2 slotsBudget2
          ⟨hp4.sp_eq.trans (hp3.sp_eq.trans (by subst hrb_b; exact hsp_a)),
            by rw [hp4.simd_eq, hp3.simd_eq]; subst hrb_b; subst hrb_a; exact hsimd_ret.d8_eq,
            by rw [hp4.simd_eq, hp3.simd_eq]; subst hrb_b; subst hrb_a; exact hsimd_ret.d9_eq,
            by rw [hp4.simd_eq, hp3.simd_eq]; subst hrb_b; subst hrb_a; exact hsimd_ret.d10_eq,
            by rw [hp4.simd_eq, hp3.simd_eq]; subst hrb_b; subst hrb_a; exact hsimd_ret.d11_eq,
            by rw [hp4.simd_eq, hp3.simd_eq]; subst hrb_b; subst hrb_a; exact hsimd_ret.d12_eq,
            by rw [hp4.simd_eq, hp3.simd_eq]; subst hrb_b; subst hrb_a; exact hsimd_ret.d13_eq,
            by rw [hp4.simd_eq, hp3.simd_eq]; subst hrb_b; subst hrb_a; exact hsimd_ret.d14_eq,
            by rw [hp4.simd_eq, hp3.simd_eq]; subst hrb_b; subst hrb_a; exact hsimd_ret.d15_eq⟩
          hpost_am.1 hcarved hpost_am hstep_am hgrps2 hring2 hring_lt2 htbl2
          (hmono1.trans hpost_am.metaMono) hphys_lo2 hphys_hi2 hslots_lo2 hslots_hi2 hphys_cap2
          (mk_reach cnt' hcnt'_eq) hc2' hc31' hfit' hx0'
          (hp4.x19_eq.trans (hp3.x19_eq.trans (by subst hrb_b; rfl))) hx20'
          (hp4.x21_eq.trans (hp3.x21_eq.trans (by subst hrb_b; rfl)))
          (hp4.x22_eq.trans (hp3.x22_eq.trans (by subst hrb_b; rw [hmca_id])))
          (hp4.x23_eq.trans (hp3.x23_eq.trans (by subst hrb_b; rfl)))
          (hp4.x24_eq.trans (hp3.x24_eq.trans (by subst hrb_b; rfl)))
          (hp4.x25_eq.trans (hp3.x25_eq.trans (by subst hrb_b; rfl)))
          (hp4.x26_eq.trans (hp3.x26_eq.trans (by subst hrb_b; rw [hsc_id])))
          (hp4.x27_eq.trans (hp3.x27_eq.trans (by subst hrb_b; rfl))) hp4.x28_eq
      · exact hcont_35c rb' st2 rb_ret.x0 cnt' physBudget2 slotsBudget2
          ⟨hp4.sp_eq.trans (hp3.sp_eq.trans (by subst hrb_b; exact hsp_a)),
            by rw [hp4.simd_eq, hp3.simd_eq]; subst hrb_b; subst hrb_a; exact hsimd_ret.d8_eq,
            by rw [hp4.simd_eq, hp3.simd_eq]; subst hrb_b; subst hrb_a; exact hsimd_ret.d9_eq,
            by rw [hp4.simd_eq, hp3.simd_eq]; subst hrb_b; subst hrb_a; exact hsimd_ret.d10_eq,
            by rw [hp4.simd_eq, hp3.simd_eq]; subst hrb_b; subst hrb_a; exact hsimd_ret.d11_eq,
            by rw [hp4.simd_eq, hp3.simd_eq]; subst hrb_b; subst hrb_a; exact hsimd_ret.d12_eq,
            by rw [hp4.simd_eq, hp3.simd_eq]; subst hrb_b; subst hrb_a; exact hsimd_ret.d13_eq,
            by rw [hp4.simd_eq, hp3.simd_eq]; subst hrb_b; subst hrb_a; exact hsimd_ret.d14_eq,
            by rw [hp4.simd_eq, hp3.simd_eq]; subst hrb_b; subst hrb_a; exact hsimd_ret.d15_eq⟩
          hpost_am.1 hcarved hpost_am hstep_am hgrps2 hring2 hring_lt2 htbl2
          (hmono1.trans hpost_am.metaMono) hphys_lo2 hphys_hi2 hslots_lo2 hslots_hi2 hphys_cap2
          (mk_reach cnt' hcnt'_eq) hgt' hsc7 hc1' hc32' hprod' hc1_27 hx0'
          (hp4.x2_eq.trans (hp3.x2_eq.trans (by subst hrb_b; rfl)))
          (hp4.x4_eq.trans (hp3.x4_eq.trans (by subst hrb_b; rfl))) hx6'
          (hp4.x19_eq.trans (hp3.x19_eq.trans (by subst hrb_b; rfl))) hx20'
          (hp4.x21_eq.trans (hp3.x21_eq.trans (by subst hrb_b; rfl)))
          (hp4.x22_eq.trans (hp3.x22_eq.trans (by subst hrb_b; rw [hmca_id])))
          (hp4.x23_eq.trans (hp3.x23_eq.trans (by subst hrb_b; rfl)))
          (hp4.x24_eq.trans (hp3.x24_eq.trans (by subst hrb_b; rfl)))
          (hp4.x25_eq.trans (hp3.x25_eq.trans (by subst hrb_b; rfl)))
          (hp4.x26_eq.trans (hp3.x26_eq.trans (by subst hrb_b; rw [hsc_id])))
          (hp4.x27_eq.trans (hp3.x27_eq.trans (by subst hrb_b; rfl))) hp4.x28_eq
    rw [hrb_b]; sym_branch hgt8
    · have hsc9 : 9 ≤ sc := by
        revert hgt8; refine (fun (s' : Fin 48) (hs' : s'.val = sc) => ?_) ⟨sc, hsc⟩ rfl
        rw [← hs']; clear hs'; revert s'; decide
      refine cnt_reaches_with_regs fun rb_m hrb_m =>
        step_med_2f4_to_334_sharp (F := F_post) hcode hro_med hsc (by subst hrb_m; rfl) (by subst hrb_m; rfl)
          fun cnt rb3 hc1 hc32 hprod hmed3 hcnt_eq hp3 hx20_3 => h_join cnt rb3
            (CntRegsPres.trans (by rw [hrb_b, hrb_m]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hp3)
            hc1 hc32 hprod (fun h => by omega) (fun h => by omega) (fun _ => hmed3)
            (by
              have hnot8 : ¬ sc ≤ 8 := by omega
              simp only [hnot8, ↓reduceIte]
              have hx2_m : rb_m.x2 = st2.usageByClass.getD sc 0#64 := by subst hrb_m; rfl
              rwa [hx2_m] at hcnt_eq)
            hx20_3
    · have hsc8 : sc ≤ 8 := by
        revert hgt8; refine (fun (s' : Fin 48) (hs' : s'.val = sc) => ?_) ⟨sc, hsc⟩ rfl
        rw [← hs']; clear hs'; revert s'; decide
      refine cnt_reaches_with_regs fun rb_s hrb_s =>
        step_small_2bc_to_334_sharp (F := F_post) hcode hro_sm hsc8 (by subst hrb_s; rfl) fun j rb3 hj hj_eq hp3 hx20_3 => ?_
      obtain ⟨hb_lo, hb_hi, hb_prod, hb_fit6⟩ := smallCntTab_entry_bounds hsc8 hj
      have hzext : (Pure.smallCntTabBytes.getD (3 * sc + j) 0#8).zeroExtend 64 =
          BitVec.ofNat 64 (Pure.smallCntTabBytes.getD (3 * sc + j) 0#8).toNat :=
        (by decide : ∀ k : Fin 27, (Pure.smallCntTabBytes.getD k.val 0#8).zeroExtend 64 =
          BitVec.ofNat 64 (Pure.smallCntTabBytes.getD k.val 0#8).toNat) ⟨3 * sc + j, by omega⟩
      exact h_join (Pure.smallCntTabBytes.getD (3 * sc + j) 0#8).toNat rb3
        (CntRegsPres.trans (by rw [hrb_b, hrb_s]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hp3)
        (by omega) (by omega) hb_prod (fun _ => ⟨hb_lo, hb_hi⟩) hb_fit6 (fun h => by omega)
        (by
          simp only [hsc8, ↓reduceIte]
          have hx2_s : rb_s.x2 = st2.usageByClass.getD sc 0#64 := by subst hrb_s; rfl
          rw [← hx2_s, ← hj_eq])
        (hx20_3.trans hzext)

/-! ## 3. Auxiliary Counter Updates & Count Overrides (`0x35c .. 0x43c`, `0x534 .. 0x62c`) -/

@[irreducible] private def mallocCtxNonAuxSepAt (vg : VaGranularity) (ctxAddr : BitVec 64) (st : Pure.MallocngState)
    (physBudget slotsBudget : Nat) : SepProp :=
  mallocCtxHeadSep ctxAddr st ∗ ptsToU32 (ctxAddr + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗
  mallocCtxMidSep ctxAddr st ∗ mallocCtxActiveSep ctxAddr st ∗
  mallocCtxUsageSep ctxAddr st ∗ mallocCtxTailSepAt vg ctxAddr st physBudget slotsBudget

private theorem allocMetaStateSep_eq_aux_split {vg : VaGranularity} (pl : LinkPlacement) (st : Pure.MallocngState) (physB slotsB : Nat) :
    let ctxAddr := pl.atomAddr malloc_contextAtomId
    allocMetaStateSepAt vg pl st physB slotsB = (mallocCtxUnmapSep ctxAddr st ∗ mallocCtxBouncesSep ctxAddr st ∗
      ptsTo (ctxAddr + 0x390#64) .full [st.seq] ∗ mallocCtxNonAuxSepAt vg ctxAddr st physB slotsB) := by
  intro ctxAddr; have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  rw [allocMetaStateSep_eq_slotFields pl st physB slotsB]; dsimp only [ctxAddr]; unfold mallocCtxNonAuxSepAt; rw [hmca]; ac_rfl

private theorem mallocCtxNonAuxSep_congr {vg : VaGranularity} (ctxAddr : BitVec 64) (st : Pure.MallocngState)
    (unmap' bounces' : List (BitVec 8)) (seq' : BitVec 8) (physBudget slotsBudget : Nat) :
    mallocCtxNonAuxSepAt vg ctxAddr { st with unmapSeq := unmap', bounces := bounces', seq := seq' } physBudget slotsBudget =
    mallocCtxNonAuxSepAt vg ctxAddr st physBudget slotsBudget := by
  let st' : Pure.MallocngState := { st with unmapSeq := unmap', bounces := bounces', seq := seq' }
  change mallocCtxNonAuxSepAt vg ctxAddr st' physBudget slotsBudget = mallocCtxNonAuxSepAt vg ctxAddr st physBudget slotsBudget
  unfold mallocCtxNonAuxSepAt
  rw [mallocCtxHeadSep_congr ctxAddr (st := st) (st' := st') rfl rfl,
    mallocCtxMidSep_congr ctxAddr (st := st) (st' := st') rfl rfl rfl rfl rfl rfl rfl rfl,
    mallocCtxActiveSep_congr ctxAddr (st := st) (st' := st') rfl rfl,
    mallocCtxUsageSep_congr ctxAddr (st := st) (st' := st') rfl,
    mallocCtxTailSep_congr ctxAddr (st := st) (st' := st') rfl rfl rfl rfl rfl rfl rfl rfl]

@[irreducible] private def unmapPrefixZeroSep (ctxAddr : BitVec 64) (i : Nat) : SepProp :=
  sepList (fun j => ptsTo (ctxAddr + BitVec.ofNat 64 (0x350 + j)) .full [0#8]) ((List.range 32).take i)

@[irreducible] private def unmapSuffixSep (ctxAddr : BitVec 64) (st : Pure.MallocngState) (i : Nat) : SepProp :=
  sepList (fun j => ptsTo (ctxAddr + BitVec.ofNat 64 (0x350 + j)) .full [st.unmapSeq.getD j 0#8]) ((List.range 32).drop i)

private theorem unmapPrefixZeroSep_32_eq (ctxAddr : BitVec 64) (st : Pure.MallocngState)
    (h : st.unmapSeq = List.replicate 32 0#8) : unmapPrefixZeroSep ctxAddr 32 = mallocCtxUnmapSep ctxAddr st := by
  have htake : (List.range 32).take 32 = List.range 32 := by decide
  have hget : ∀ j, (List.replicate 32 (0#8 : BitVec 8)).getD j 0#8 = 0#8 := fun j => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  unfold unmapPrefixZeroSep mallocCtxUnmapSep; rw [htake, h]; simp only [hget]

private theorem step_unmap_zero_53c {onExit : ProcessOutcome → Prop} {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs} {st : Pure.MallocngState} {post : BitVec 64 → SepProp}
    (hpl : MallocngPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl)
    (k : Nat) (hk1 : 1 ≤ k) (hk32 : k ≤ 32)
    (hx1 : rb.x1 = pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 (0x350 + (32 - k)))
    (hx3 : rb.x3 = pl.atomAddr malloc_contextAtomId + 0x370#64)
    (hcont : ∀ rb' : MachineRegs,
      rb'.x0 = rb.x0 → rb'.x2 = rb.x2 → rb'.x4 = rb.x4 → rb'.x5 = rb.x5 → rb'.x6 = rb.x6 → rb'.x7 = rb.x7 →
      rb'.x19 = rb.x19 → rb'.x20 = rb.x20 → rb'.x21 = rb.x21 → rb'.x22 = rb.x22 → rb'.x23 = rb.x23 → rb'.x24 = rb.x24 →
      rb'.x25 = rb.x25 → rb'.x26 = rb.x26 → rb'.x27 = rb.x27 → rb'.x28 = rb.x28 → rb'.sp = rb.sp → rb'.simd = rb.simd →
      Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x548#64)
        (ctx ∗ regsOwn rb' ∗ unmapPrefixZeroSep (pl.atomAddr malloc_contextAtomId) 32 ∗ F) post) :
    Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x53c#64)
      (ctx ∗ regsOwn rb ∗ unmapPrefixZeroSep (pl.atomAddr malloc_contextAtomId) (32 - k) ∗
        unmapSuffixSep (pl.atomAddr malloc_contextAtomId) st (32 - k) ∗ F) post := by
  induction k generalizing rb with
  | zero => omega
  | succ k' ih =>
    let i := 32 - (k' + 1)
    have hi : i < 32 := by omega
    have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
    have hdrop : (List.range 32).drop i = i :: (List.range 32).drop (i + 1) :=
      (by decide : ∀ m : Fin 32, (List.range 32).drop m.val = m.val :: (List.range 32).drop (m.val + 1)) ⟨i, hi⟩
    have htake : (List.range 32).take (i + 1) = (List.range 32).take i ++ [i] :=
      (by decide : ∀ m : Fin 32, (List.range 32).take (m.val + 1) = (List.range 32).take m.val ++ [m.val]) ⟨i, hi⟩
    have hbnd : (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 (0x350 + i)).toNat + 1 ≤ 2 ^ 64 := by
      rw [← hmca]; exact ctxAddr_off_bound (0x350 + i) 1 hpl.ctx_bound (by omega)
    have hrb : rb = { etaRegs rb with x1 := pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 (0x350 + i), x3 := pl.atomAddr malloc_contextAtomId + 0x370#64 } := by
      dsimp only [etaRegs]; conv => lhs; rw [MachineRegs.eta_eq rb, hx1, hx3, AtomSep.SimdRegs.eta_eq rb.simd]
    dsimp only [etaRegs] at hrb
    change Reaches onExit _ (ctx ∗ regsOwn rb ∗ unmapPrefixZeroSep _ i ∗ unmapSuffixSep _ st i ∗ F) post
    have hsuf : unmapSuffixSep (pl.atomAddr malloc_contextAtomId) st i =
        (ptsTo (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 (0x350 + i)) .full [st.unmapSeq.getD i 0#8] ∗
          unmapSuffixSep (pl.atomAddr malloc_contextAtomId) st (i + 1)) := by
      unfold unmapSuffixSep; rw [hdrop, sepList_cons]
    have hpre : unmapPrefixZeroSep (pl.atomAddr malloc_contextAtomId) (i + 1) =
        (unmapPrefixZeroSep (pl.atomAddr malloc_contextAtomId) i ∗
          ptsTo (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 (0x350 + i)) .full [0#8]) := by
      unfold unmapPrefixZeroSep; rw [htake, sepList_append, sepList_cons, sepList_nil]; sep_perm
    rw [hsuf, hrb]; sym_steps 2
    have hstep1 : (0x350 + i + 1 : Nat) = 0x350 + (i + 1) := by omega
    rw [hstep1, (rfl : BitVec.truncate 8 0#64 = 0#8)]
    refine cnt_reaches_with_regs fun rb1 hrb1 => ?_
    refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb1 ∗
        unmapPrefixZeroSep (pl.atomAddr malloc_contextAtomId) (i + 1) ∗
        unmapSuffixSep (pl.atomAddr malloc_contextAtomId) st (i + 1) ∗ F)
      (by rw [hpre]; sep_frame) ?_
    by_cases hk0 : k' = 0
    · subst hk0
      have hi32 : i + 1 = 32 := rfl
      have hsuf32 : unmapSuffixSep (pl.atomAddr malloc_contextAtomId) st 32 = emp := by
        unfold unmapSuffixSep; rw [(by decide : (List.range 32).drop 32 = []), sepList_nil]
      rw [hrb1]; simp only [hi32, hsuf32]
      sym_branch hne
      refine Reaches.mono_pre (P' := ctx ∗ regsOwn _ ∗ unmapPrefixZeroSep (pl.atomAddr malloc_contextAtomId) 32 ∗ F)
        (by sep_frame) ?_
      refine hcont _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl
    · have hk'1 : 1 ≤ k' := by omega
      have hi_eq : 32 - k' = i + 1 := by omega
      rw [hrb1]; sym_branch hne
      · rw [← hi_eq]; exact ih hk'1 (by omega) (by rw [hi_eq]) rfl fun rb' h0 h2 h4 h5 h6 h7 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 hsp hsm =>
          hcont rb' h0 h2 h4 h5 h6 h7 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 hsp hsm
      · exfalso
        have hdiff_ne : BitVec.ofNat 64 (0x350 + (i + 1)) ≠ 0x370#64 :=
          (by decide : ∀ m : Fin 31, BitVec.ofNat 64 (0x350 + (m.val + 1)) ≠ 0x370#64) ⟨i, by omega⟩
        simp only [bne_eq_false_iff_eq] at hne
        have hsub : ∀ a b : BitVec 64, a + b - a = b := fun a b => by rw [BitVec.add_comm, BitVec.add_sub_cancel]
        have heq := congrArg (fun x => x - pl.atomAddr malloc_contextAtomId) hne
        rw [hsub, hsub] at heq; exact hdiff_ne heq.symm

theorem CarvedMetaOk.of_aux_eq {st st' : Pure.MallocngState} {m : BitVec 64} (h : CarvedMetaOk st m)
    (hi : st'.initDone = st.initDone) (hma : st'.metaAreas = st.metaAreas)
    (hfr : st'.freeMetaRing = st.freeMetaRing) (hg : st'.groups = st.groups) : CarvedMetaOk st' m :=
  ⟨hi.trans h.1, h.2, h.3, h.4, h.5, hma ▸ h.6, hfr ▸ h.7, hg ▸ h.8⟩

/-- Steps `alloc_slot+0x35c .. 0x3f0` + `0x534 .. 0x554` (`bounces`, `unmap_seq`, `seq` updates)
    preserving `MallocngStateInv` via `Pure.updateAuxCounters_inv`. -/
theorem step_bounces_seq_35c_to_3f0 {vg : VaGranularity} {onExit : ProcessOutcome → Prop} {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs} {sc : Nat} {st2 : Pure.MallocngState}
    {physBudget2 slotsBudget2 : Nat} {post : BitVec 64 → SepProp}
    (hpl : MallocngPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl)
    (hinv2 : Pure.MallocngStateInv st2) (hsc7 : 7 ≤ sc) (hsc : sc < 48)
    (hx21 : rb.x21 = BitVec.ofNat 64 sc) (hx22 : rb.x22 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id))
    (hcont : ∀ (rb' : MachineRegs) (st3 : Pure.MallocngState),
      Pure.MallocngStateInv st3 → st3.groups = st2.groups → st3.activeRings = st2.activeRings →
      st3.allocTable = st2.allocTable → st3.metaAreas = st2.metaAreas →
      st3.freeMetaRing = st2.freeMetaRing → st3.initDone = st2.initDone → st3.usageByClass = st2.usageByClass →
      st3.availMetaCount = st2.availMetaCount → st3.nextGroupId = st2.nextGroupId →
      ((rb'.x5 = 0#64 ∧ rb'.x7 = 1#64) ∨ (rb'.x5 = 1#64 ∧ rb'.x7 = 0#64)) →
      (39 ≤ sc → rb'.x5 = 0#64 ∧ rb'.x7 = 1#64) →
      rb'.x0 = rb.x0 → rb'.x2 = rb.x2 → rb'.x4 = rb.x4 → rb'.x6 = rb.x6 →
      rb'.x19 = rb.x19 → rb'.x20 = rb.x20 → rb'.x21 = rb.x21 → rb'.x22 = rb.x22 →
      rb'.x23 = rb.x23 → rb'.x24 = rb.x24 → rb'.x25 = rb.x25 → rb'.x26 = rb.x26 →
      rb'.x27 = rb.x27 → rb'.x28 = rb.x28 → rb'.sp = rb.sp → rb'.simd = rb.simd →
      Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x3f0#64)
        (ctx ∗ regsOwn rb' ∗ allocMetaStateSepAt vg pl st3 physBudget2 slotsBudget2 ∗ F) post) :
    Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x35c#64)
      (ctx ∗ regsOwn rb ∗ allocMetaStateSepAt vg pl st2 physBudget2 slotsBudget2 ∗ F) post := by
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  have hx22_c : Arm64.Obj.pageOf ctxAddr = rb.x22 := by dsimp only [ctxAddr]; rw [← hmca]; exact hx22.symm
  have hmc : st2.mmapCounter < 2 ^ 32 ∧ st2.usageByClass.length = 48 ∧ st2.unmapSeq.length = 32 ∧ st2.bounces.length = 32 := by
    rcases hinv2 with ⟨_, hmc, _, _, husg, hunm, hbnc, _⟩; exact ⟨hmc, husg, hunm, hbnc⟩
  have h390_bnd : (ctxAddr + 0x390#64).toNat + 1 ≤ 2 ^ 64 := by
    dsimp only [ctxAddr]; rw [← hmca]; exact ctxAddr_off_bound 0x390 1 hpl.ctx_bound (by omega)
  have hjoin_3dc : ∀ (rb_d : MachineRegs) (bounces' : List (BitVec 8)),
      bounces'.length = 32 → rb_d.x1 = st2.seq.zeroExtend 64 →
      ((rb_d.x5 = 0#64 ∧ rb_d.x7 = 1#64) ∨ (rb_d.x5 = 1#64 ∧ rb_d.x7 = 0#64)) →
      (39 ≤ sc → rb_d.x5 = 0#64 ∧ rb_d.x7 = 1#64) →
      rb_d.x0 = rb.x0 → rb_d.x2 = rb.x2 → rb_d.x4 = rb.x4 → rb_d.x6 = rb.x6 →
      rb_d.x19 = rb.x19 → rb_d.x20 = rb.x20 → rb_d.x21 = rb.x21 → rb_d.x22 = Arm64.Obj.pageOf ctxAddr →
      rb_d.x23 = rb.x23 → rb_d.x24 = rb.x24 → rb_d.x25 = rb.x25 → rb_d.x26 = rb.x26 →
      rb_d.x27 = rb.x27 → rb_d.x28 = rb.x28 → rb_d.sp = rb.sp → rb_d.simd = rb.simd →
      Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x3dc#64)
        (ctx ∗ regsOwn rb_d ∗ mallocCtxUnmapSep ctxAddr st2 ∗
          mallocCtxBouncesSep ctxAddr { st2 with bounces := bounces' } ∗
          ptsTo (ctxAddr + 0x390#64) .full [st2.seq] ∗ mallocCtxNonAuxSepAt vg ctxAddr st2 physBudget2 slotsBudget2 ∗ F) post := by
    intro rb_d bounces' hb_len hx1_d h57 h39 h0 h2 h4 h6 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 hsp hsm
    have hrb_d : rb_d = { etaRegs rb_d with x1 := st2.seq.zeroExtend 64, x22 := Arm64.Obj.pageOf ctxAddr } := by
      dsimp only [etaRegs]; conv => lhs; rw [MachineRegs.eta_eq rb_d, hx1_d, h22, AtomSep.SimdRegs.eta_eq rb_d.simd]
    dsimp only [etaRegs] at hrb_d; rw [hrb_d]; sym_steps 1; rw [add_pageOf_lo12Of]; sym_steps 1; sym_branch heq
    · sym_steps 2
      have hunm_split : mallocCtxUnmapSep ctxAddr st2 = (unmapPrefixZeroSep ctxAddr 0 ∗ unmapSuffixSep ctxAddr st2 0) := by
        unfold mallocCtxUnmapSep unmapPrefixZeroSep unmapSuffixSep; dsimp only [List.take, List.drop]; rw [sepList_nil]; sep_perm
      refine cnt_reaches_with_regs fun rb_z hrb_z => ?_
      refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb_z ∗ unmapPrefixZeroSep ctxAddr 0 ∗ unmapSuffixSep ctxAddr st2 0 ∗
          (mallocCtxBouncesSep ctxAddr { st2 with bounces := bounces' } ∗
            ptsTo (ctxAddr + 0x390#64) .full [st2.seq] ∗ mallocCtxNonAuxSepAt vg ctxAddr st2 physBudget2 slotsBudget2 ∗ F))
        (by rw [hunm_split]; sep_frame) ?_
      exact step_unmap_zero_53c hpl hcode 32 (by omega) (by omega) (by subst hrb_z; rfl) (by subst hrb_z; rfl)
        fun rb_e g0 g2 g4 g5 g6 g7 g19 g20 g21 g22 g23 g24 g25 g26 g27 g28 gsp gsm => by
          have h22_e : rb_e.x22 = Arm64.Obj.pageOf ctxAddr := g22.trans (by subst hrb_z; rfl)
          have hrb_e : rb_e = { etaRegs rb_e with x22 := Arm64.Obj.pageOf ctxAddr } := by
            dsimp only [etaRegs]; conv => lhs; rw [MachineRegs.eta_eq rb_e, h22_e, AtomSep.SimdRegs.eta_eq rb_e.simd]
          dsimp only [etaRegs] at hrb_e; rw [hrb_e]; sym_steps 1; rw [add_pageOf_lo12Of]; sym_steps 3
          let st3 : Pure.MallocngState := { st2 with unmapSeq := List.replicate 32 0#8, bounces := bounces', seq := 1#8 }
          obtain ⟨hinv3, htbl3⟩ := Pure.updateAuxCounters_inv hinv2 hmc.1 hmc.2.1 (rfl : (List.replicate 32 0#8).length = 32) hb_len (seq' := 1#8)
          rw [(rfl : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8)]
          refine Reaches.mono_pre (P' := ctx ∗ regsOwn _ ∗ allocMetaStateSepAt vg pl st3 physBudget2 slotsBudget2 ∗ F)
            (by rw [allocMetaStateSep_eq_aux_split pl st3 physBudget2 slotsBudget2, ← unmapPrefixZeroSep_32_eq ctxAddr st3 rfl,
                  mallocCtxBouncesSep_congr ctxAddr (st := { st2 with bounces := bounces' }) (st' := st3) rfl,
                  mallocCtxNonAuxSep_congr ctxAddr st2 (List.replicate 32 0#8) bounces' 1#8 physBudget2 slotsBudget2]; sep_frame) ?_
          subst hrb_z
          exact hcont _ st3 hinv3 rfl rfl htbl3 rfl rfl rfl rfl rfl rfl
            (by dsimp only; rw [g5, g7]; exact h57)
            (fun hsc39 => by dsimp only; rw [g5, g7]; exact h39 hsc39)
            (g0.trans h0) (g2.trans h2) (g4.trans h4) (g6.trans h6) (g19.trans h19) (g20.trans h20)
            (g21.trans h21) hx22_c (g23.trans h23) (g24.trans h24)
            (g25.trans h25) (g26.trans h26) (g27.trans h27) (g28.trans h28) (gsp.trans hsp) (gsm.trans hsm)
    · sym_steps 2; generalize hseq_eq : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 st2.seq + BitVec.truncate 32 1#64)) = seq'
      let st3 : Pure.MallocngState := { st2 with unmapSeq := st2.unmapSeq, bounces := bounces', seq := seq' }
      obtain ⟨hinv3, htbl3⟩ := Pure.updateAuxCounters_inv hinv2 hmc.1 hmc.2.1 hmc.2.2.1 hb_len (seq' := seq')
      refine Reaches.mono_pre (P' := ctx ∗ regsOwn _ ∗ allocMetaStateSepAt vg pl st3 physBudget2 slotsBudget2 ∗ F)
        (by rw [allocMetaStateSep_eq_aux_split pl st3 physBudget2 slotsBudget2,
              mallocCtxUnmapSep_congr ctxAddr (st := st2) (st' := st3) rfl,
              mallocCtxBouncesSep_congr ctxAddr (st := { st2 with bounces := bounces' }) (st' := st3) rfl,
              mallocCtxNonAuxSep_congr ctxAddr st2 st2.unmapSeq bounces' seq' physBudget2 slotsBudget2]; sep_frame) ?_
      exact hcont _ st3 hinv3 rfl rfl htbl3 rfl rfl rfl rfl rfl rfl h57 h39 h0 h2 h4 h6 h19 h20 h21 hx22_c h23 h24 h25 h26 h27 h28 hsp hsm
  rw [allocMetaStateSep_eq_aux_split pl st2 physBudget2 slotsBudget2]
  have hrb0 : rb = { etaRegs rb with x21 := BitVec.ofNat 64 sc, x22 := Arm64.Obj.pageOf ctxAddr } := by
    dsimp only [etaRegs, ctxAddr]; conv => lhs; rw [MachineRegs.eta_eq rb, hx21, hx22, hmca, AtomSep.SimdRegs.eta_eq rb.simd]
  dsimp only [etaRegs] at hrb0; rw [hrb0]; sym_steps 1; rw [add_pageOf_lo12Of]; sym_steps 3; sym_branch hhi
  · sym_steps 2
    refine Reaches.mono_pre (P' := ctx ∗ regsOwn _ ∗ mallocCtxUnmapSep ctxAddr st2 ∗
        mallocCtxBouncesSep ctxAddr { st2 with bounces := st2.bounces } ∗
        ptsTo (ctxAddr + 0x390#64) .full [st2.seq] ∗ mallocCtxNonAuxSepAt vg ctxAddr st2 physBudget2 slotsBudget2 ∗ F)
      (by rw [mallocCtxBouncesSep_congr ctxAddr (st := st2) (st' := { st2 with bounces := st2.bounces }) rfl]; sep_frame) ?_
    refine hjoin_3dc _ st2.bounces hmc.2.2.2 ?_ (Or.inl ⟨?_, ?_⟩) (fun _ => ⟨rfl, rfl⟩) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> first | rfl | exact hx21.symm
  · have hbIdx_lt : sc - 7 < 32 := by
      revert hhi; refine (fun (s' : Fin 48) (hs' : s'.val = sc) (h7 : 7 ≤ s'.val) => ?_) ⟨sc, hsc⟩ rfl hsc7; rw [← hs']; clear hs'; revert s'; decide
    have hlt39 : ¬ 39 ≤ sc := by omega
    have hsxtw : BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 sc) - BitVec.truncate 32 7#64) = BitVec.ofNat 64 (sc - 7) :=
      (by decide : ∀ s : Fin 48, 7 ≤ s.val → s.val - 7 < 32 →
        BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 s.val) - BitVec.truncate 32 7#64) = BitVec.ofNat 64 (s.val - 7)) ⟨sc, hsc⟩ hsc7 hbIdx_lt
    generalize hbIdx_eq : sc - 7 = bIdx at hbIdx_lt hsxtw
    have ha350 : ctxAddr + BitVec.ofNat 64 (0x350 + bIdx) = (ctxAddr + BitVec.ofNat 64 bIdx) + 0x350#64 := by
      rw [(by decide : ∀ m : Fin 32, BitVec.ofNat 64 (0x350 + m.val) = BitVec.ofNat 64 m.val + 0x350#64) ⟨bIdx, hbIdx_lt⟩, BitVec.add_assoc]
    have ha370 : ctxAddr + BitVec.ofNat 64 (0x370 + bIdx) = (ctxAddr + BitVec.ofNat 64 bIdx) + 0x370#64 := by
      rw [(by decide : ∀ m : Fin 32, BitVec.ofNat 64 (0x370 + m.val) = BitVec.ofNat 64 m.val + 0x370#64) ⟨bIdx, hbIdx_lt⟩, BitVec.add_assoc]
    have hb350 : ((ctxAddr + BitVec.ofNat 64 bIdx) + 0x350#64).toNat + 1 ≤ 2 ^ 64 := by
      rw [← ha350]; dsimp only [ctxAddr]; rw [← hmca]; exact ctxAddr_off_bound (0x350 + bIdx) 1 hpl.ctx_bound (by omega)
    have hb370 : ((ctxAddr + BitVec.ofNat 64 bIdx) + 0x370#64).toNat + 1 ≤ 2 ^ 64 := by
      rw [← ha370]; dsimp only [ctxAddr]; rw [← hmca]; exact ctxAddr_off_bound (0x370 + bIdx) 1 hpl.ctx_bound (by omega)
    rw [mallocCtxUnmapSep_extract ctxAddr st2 hbIdx_lt, mallocCtxBouncesSep_extract ctxAddr st2 hbIdx_lt, ha350, ha370]
    generalize hu0_eq : st2.unmapSeq.getD bIdx 0#8 = u0; generalize hb0_eq : st2.bounces.getD bIdx 0#8 = b0
    sym_steps 1; rw [hsxtw]; generalize hptr3_eq : ctxAddr + BitVec.ofNat 64 bIdx = ptr3 at hb350 hb370 ⊢; sym_steps 5
    let cset5 (b : BitVec 8) := BitVec.zeroExtend 64 (BitVec.truncate 32 (if decide (BitVec.zeroExtend 32 b ≤ BitVec.truncate 32 99#64) = true then BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64))
    let cset7 (b : BitVec 8) := BitVec.zeroExtend 64 (BitVec.truncate 32 (if decide (BitVec.truncate 32 99#64 < BitVec.zeroExtend 32 b) = true then BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64))
    have h57_cur : (cset5 b0 = 0#64 ∧ cset7 b0 = 1#64) ∨ (cset5 b0 = 1#64 ∧ cset7 b0 = 0#64) :=
      (by decide : ∀ b : BitVec 8, (cset5 b = 0#64 ∧ cset7 b = 1#64) ∨ (cset5 b = 1#64 ∧ cset7 b = 0#64)) b0
    have hfold_nochg : ∀ rb_c : MachineRegs, rb_c.x1 = st2.seq.zeroExtend 64 →
        ((rb_c.x5 = 0#64 ∧ rb_c.x7 = 1#64) ∨ (rb_c.x5 = 1#64 ∧ rb_c.x7 = 0#64)) →
        rb_c.x0 = rb.x0 → rb_c.x2 = rb.x2 → rb_c.x4 = rb.x4 → rb_c.x6 = rb.x6 →
        rb_c.x19 = rb.x19 → rb_c.x20 = rb.x20 → rb_c.x21 = BitVec.ofNat 64 sc → rb_c.x22 = Arm64.Obj.pageOf ctxAddr →
        rb_c.x23 = rb.x23 → rb_c.x24 = rb.x24 → rb_c.x25 = rb.x25 → rb_c.x26 = rb.x26 →
        rb_c.x27 = rb.x27 → rb_c.x28 = rb.x28 → rb_c.sp = rb.sp → rb_c.simd = rb.simd →
        Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x3dc#64)
          (ctx ∗ regsOwn rb_c ∗ ptsTo (ptr3 + 0x370#64) .full [b0] ∗ ptsTo (ptr3 + 0x350#64) .full [u0] ∗
            ptsTo (ctxAddr + 0x390#64) .full [st2.seq] ∗ mallocCtxUnmapRestSep ctxAddr st2 bIdx ∗
            mallocCtxBouncesRestSep ctxAddr st2 bIdx ∗ mallocCtxNonAuxSepAt vg ctxAddr st2 physBudget2 slotsBudget2 ∗ F) post := by
      intro rb_c i1 i57 i0 i2 i4 i6 i19 i20 i21 i22 i23 i24 i25 i26 i27 i28 isp ism
      refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb_c ∗ mallocCtxUnmapSep ctxAddr st2 ∗
          mallocCtxBouncesSep ctxAddr { st2 with bounces := st2.bounces } ∗
          ptsTo (ctxAddr + 0x390#64) .full [st2.seq] ∗ mallocCtxNonAuxSepAt vg ctxAddr st2 physBudget2 slotsBudget2 ∗ F)
        (by rw [← hptr3_eq, ← ha350, ← ha370, ← hu0_eq, ← hb0_eq, mallocCtxUnmapSep_extract ctxAddr st2 hbIdx_lt,
              mallocCtxBouncesSep_congr ctxAddr (st := st2) (st' := { st2 with bounces := st2.bounces }) rfl,
              mallocCtxBouncesSep_extract ctxAddr st2 hbIdx_lt]; sep_frame) ?_
      exact hjoin_3dc rb_c st2.bounces hmc.2.2.2 i1 i57 (fun hsc39 => absurd hsc39 hlt39) i0 i2 i4 i6 i19 i20 (i21.trans hx21.symm) i22 i23 i24 i25 i26 i27 i28 isp ism
    sym_branch hcbz9
    · refine hfold_nochg _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> first | rfl | exact h57_cur
    · sym_steps 2; sym_branch hgt9
      · refine hfold_nochg _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> first | rfl | exact h57_cur
      · sym_steps 6; generalize hb1_eq : BitVec.truncate 8 _ = b1
        refine cnt_reaches_with_regs fun rb_w hrb_w => ?_
        have hb_len1 : (st2.bounces.set bIdx b1).length = 32 := by rw [List.length_set]; exact hmc.2.2.2
        have hget_self : ({ st2 with bounces := st2.bounces.set bIdx b1 } : Pure.MallocngState).bounces.getD bIdx 0#8 = b1 := by
          dsimp only; rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]; rfl
        have hrest_eq : mallocCtxBouncesRestSep ctxAddr { st2 with bounces := st2.bounces.set bIdx b1 } bIdx = mallocCtxBouncesRestSep ctxAddr st2 bIdx :=
          mallocCtxBouncesRestSep_congr ctxAddr fun j hj => by
            dsimp only; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hj)]
        refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb_w ∗ mallocCtxUnmapSep ctxAddr st2 ∗
            mallocCtxBouncesSep ctxAddr { st2 with bounces := st2.bounces.set bIdx b1 } ∗
            ptsTo (ctxAddr + 0x390#64) .full [st2.seq] ∗ mallocCtxNonAuxSepAt vg ctxAddr st2 physBudget2 slotsBudget2 ∗ F)
          (by rw [← hptr3_eq, ← ha350, ← ha370, ← hu0_eq, mallocCtxUnmapSep_extract ctxAddr st2 hbIdx_lt,
                mallocCtxBouncesSep_extract ctxAddr { st2 with bounces := st2.bounces.set bIdx b1 } hbIdx_lt, hget_self, hrest_eq]; sep_frame) ?_
        subst hrb_w
        refine hjoin_3dc _ (st2.bounces.set bIdx b1) hb_len1 ?_ ?_ (fun hsc39 => absurd hsc39 hlt39) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> first | rfl | exact h57_cur | exact hx21.symm

end VerifiedLibraries.Mallocng

end
