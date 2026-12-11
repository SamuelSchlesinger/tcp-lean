/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Inv
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocMetaPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.TablePoolInv

/-!
# Fast Paths & Secret Init of `__malloc_alloc_meta` (`VerifiedLibraries.Mallocng.Proofs.AllocMetaFast`)

Defines `allocMetaSpec` and verifies the non-syscall cut points of `malloc_alloc_metaAtom`:
1. Common epilogue (`0x278 .. 0x288`: `stp xzr, xzr, [x19]; ret`) & `allocMeta_epilogue_finish`,
2. `avail_meta` tail carve (`0x25c .. 0x288`, sharing `0x26c .. 0x288` with `link_new_area`),
3. `free_meta_head` circular-ring pop (`0x1c .. 0x58`, `0xdc .. 0xe0`),
4. `AT_RANDOM` `auxv` scan & secret initialization (`0x5c .. 0xd8`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. Internal Open-State Specification (`allocMetaSpec`) -/

/-- Postcondition relation between pre-state `st` and post-state `st'` of `__malloc_alloc_meta`,
    together with the freshly carved `40`-byte `struct meta` slot `m`. -/
abbrev AllocMetaPostPure := Pure.AllocMetaPostPure

theorem AllocMetaPostPure_allocTable_eq {st st' : Pure.MallocngState} {m : BitVec 64}
    (h : AllocMetaPostPure st st' m) :
    st'.allocTable = st.allocTable := by
  funext aid
  unfold Pure.MallocngState.allocTable
  rw [h.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1]

/-- Granularity-parameterized spatial core of `MallocngState` touched by `__malloc_alloc_meta`. -/
@[expose] def allocMetaStateSepAt (vg : VaGranularity) (pl : LinkPlacement)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat) : SepProp :=
  mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
  brkOwn st.brkStart st.brkCur ∗
  ErrnoOwn ∗
  protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
  sepList (metaAreaSep st.secret) st.metaAreas ∗
  sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
  physMem physBudget ∗
  vaSlotsAt vg slotsBudget

/-- Spatial core of `MallocngState` touched by `__malloc_alloc_meta` (excluding `ghostNatMapAuth`,
    `malloc_lock`, `malloc_replaced`, and live `groupSep`s, which frame out untouched!). -/
@[expose] def allocMetaStateSep (pl : LinkPlacement) (st : Pure.MallocngState)
    (physBudget slotsBudget : Nat) : SepProp :=
  mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
  brkOwn st.brkStart st.brkCur ∗
  ErrnoOwn ∗
  protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
  sepList (metaAreaSep st.secret) st.metaAreas ∗
  sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
  physMem physBudget ∗
  vaSlots slotsBudget

@[simp] theorem allocMetaStateSepAt_gib64 : allocMetaStateSepAt .gib64 = allocMetaStateSep := by
  funext pl st pb sb; unfold allocMetaStateSepAt allocMetaStateSep; simp [vaSlotsAt_gib64]

theorem maxHeapPhysInit_le_max (vg : VaGranularity) :
    maxHeapPhysInit vg ≤ Pure.MAX_HEAP_PHYS_INIT := by
  cases vg <;> decide

/-- Exact Fast-vs-Slow step outcome of `__malloc_alloc_meta`:
    - Fast path (`freeMetaRing ≠ [] ∨ 0 < availMetaCount`): `metaAreas.length` unchanged,
      `freeMetaRing.length + availMetaCount` decreases by `1`, and `0` `physMem`/`vaSlots` used.
    - Slow path (`fastOnly = false`, `freeMetaRing = []`, `availMetaCount = 0`): `1` new
      `4096`-byte `meta_area` appended (`metaAreas.length + 1`), `freeMetaRing = []`,
      `availMetaCount = 100`, using `4096` B of `physMem` (`4096 + physB' = physB`) and at most
      `2` `vaSlots`. -/
@[expose] def AllocMetaStepOutcome (fastOnly : Bool) (st st' : Pure.MallocngState)
    (physB slotsB physB' slotsB' : Nat) : Prop :=
  ((st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
    st'.metaAreas.length = st.metaAreas.length ∧
    st'.freeMetaRing.length + st'.availMetaCount + 1 = st.freeMetaRing.length + st.availMetaCount ∧
    physB' = physB ∧
    slotsB' = slotsB) ∨
  (fastOnly = false ∧
    st'.metaAreas.length = st.metaAreas.length + 1 ∧
    st'.freeMetaRing = st.freeMetaRing ∧
    st'.availMetaCount = 100 ∧
    physB - 4096 ≤ physB' ∧
    physB' ≤ physB ∧
    slotsB - 2 ≤ slotsB' ∧
    slotsB' ≤ slotsB ∧
    st.freeMetaRing = [] ∧
    st.availMetaCount = 0 ∧
    4096 + physB' = physB)

theorem AllocMetaPostPure_poolStructInvWithInFlight {st st' : Pure.MallocngState}
    {m : BitVec 64} {k : Nat}
    (hp : Pure.PoolStructInvWithInFlight st k)
    (ham : AllocMetaPostPure st st' m)
    (hstep :
      (st'.metaAreas.length = st.metaAreas.length ∧
        st'.freeMetaRing.length + st'.availMetaCount + 1 =
          st.freeMetaRing.length + st.availMetaCount) ∨
      (st.availMetaCount = 0 ∧
        st'.metaAreas.length = st.metaAreas.length + 1 ∧
        st'.freeMetaRing.length = st.freeMetaRing.length ∧
        st'.availMetaCount = 100)) :
    Pure.PoolStructInvWithInFlight st' (k + 1) ∧
    Pure.slottedUserAllocCount st' = Pure.slottedUserAllocCount st ∧
    Pure.mmap63UserAllocCount st' = Pure.mmap63UserAllocCount st ∧
    (∀ gidLo, Pure.slottedUserAllocCountAfter st' gidLo = Pure.slottedUserAllocCountAfter st gidLo) := by
  have hgrps : st'.groups = st.groups := ham.2.2.1
  have hrings : st'.activeRings = st.activeRings := ham.2.2.2.1
  have husg : st'.usageByClass = st.usageByClass := ham.2.2.2.2.1
  have hlen_g : st'.groups.length = st.groups.length := congrArg List.length hgrps
  have hp' : Pure.PoolStructInvWithInFlight st' (k + 1) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro sc hsc; rw [husg, hgrps]; exact hp.usage_sum sc hsc
    · intro g hg hall; rw [hgrps] at hg; rw [hrings, hgrps]; exact hp.all_free_ring g hg hall
    · intro g hg hmp0; rw [hgrps] at hg; exact hp.nested_sc_bound g hg hmp0
    · have hms := hp.meta_supply
      rcases hstep with ⟨hma, hfm⟩ | ⟨hav0, hma, hfm, hav'⟩ <;> omega
    · intro g hg pg hpg idx hpar; rw [hgrps] at hg hpg; exact hp.nested_gid_lt g hg pg hpg idx hpar
  refine ⟨hp', ?_, ?_, ?_⟩
  · unfold Pure.slottedUserAllocCount; rw [hgrps]
  · unfold Pure.mmap63UserAllocCount; rw [hgrps]
  · intro gidLo; unfold Pure.slottedUserAllocCountAfter; rw [hgrps]

/-- Granularity-parameterized open-state `AbiSpec` for `__malloc_alloc_meta(void)`. -/
@[expose] def allocMetaSpecAt (vg : VaGranularity) (pl : LinkPlacement) (st : Pure.MallocngState)
    (physBudget slotsBudget : Nat) (fastOnly : Bool := false) : AbiSpec where
  stackNeed := 144
  pre := fun _rb =>
    (match fastOnly with
     | false =>
       ⌜Pure.MallocngStateInv st ∧
         16384 ≤ physBudget ∧
         4 ≤ slotsBudget ∧
         4096 * st.metaAreas.length +
           (st.groups.map Pure.GroupDesc.physBytes).sum +
           physBudget ≤ maxHeapPhysInit vg ∧
         metaShiftGuardAt vg st 0⌝
     | true =>
       ⌜Pure.MallocngStateInv st ∧
         (st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
         4096 * st.metaAreas.length +
           (st.groups.map Pure.GroupDesc.physBytes).sum +
           physBudget ≤ maxHeapPhysInit vg⌝) ∗
    allocMetaStateSepAt vg pl st physBudget slotsBudget
  post := fun _rb rb' =>
    let m := rb'.x0
    ∃ₛ (st' : Pure.MallocngState) (physBudget' slotsBudget' : Nat),
      ⌜AllocMetaPostPure st st' m ∧
        physBudget - 4096 ≤ physBudget' ∧
        physBudget' ≤ physBudget ∧
        slotsBudget - 2 ≤ slotsBudget' ∧
        slotsBudget' ≤ slotsBudget ∧
        4096 * st'.metaAreas.length +
          (st'.groups.map Pure.GroupDesc.physBytes).sum +
          physBudget' ≤ maxHeapPhysInit vg⌝ ∗
      ⌜AllocMetaStepOutcome fastOnly st st' physBudget slotsBudget physBudget' slotsBudget'⌝ ∗
      ptsToU64 m .full 0#64 ∗
      ptsToU64 (m + 8#64) .full 0#64 ∗
      ptsToUninit (m + 16#64) 24 ∗
      allocMetaStateSepAt vg pl st' physBudget' slotsBudget'

abbrev allocMetaFastSpecAt (vg : VaGranularity) (pl : LinkPlacement) (st : Pure.MallocngState)
    (physBudget slotsBudget : Nat) : AbiSpec :=
  allocMetaSpecAt vg pl st physBudget slotsBudget true

#derive_abi_frames allocMetaSpecAt

/-- Open-state `AbiSpec` for `__malloc_alloc_meta(void)` (`stackNeed := 144`: `80`-byte local frame
    + `64`-byte `mmap` callee frame). When `fastOnly = true`, requires `freeMetaRing ≠ [] ∨
    0 < availMetaCount` and zero `physMem`/`vaSlots` reserve. -/
@[expose] def allocMetaSpec (pl : LinkPlacement) (st : Pure.MallocngState)
    (physBudget slotsBudget : Nat) (fastOnly : Bool := false) : AbiSpec where
  stackNeed := 144
  pre := fun _rb =>
    (match fastOnly with
     | false =>
       ⌜Pure.MallocngStateInv st ∧
         16384 ≤ physBudget ∧
         4 ≤ slotsBudget ∧
         4096 * st.metaAreas.length +
           (st.groups.map Pure.GroupDesc.physBytes).sum +
           physBudget ≤ Pure.MAX_HEAP_PHYS_INIT⌝
     | true =>
       ⌜Pure.MallocngStateInv st ∧
         (st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
         4096 * st.metaAreas.length +
           (st.groups.map Pure.GroupDesc.physBytes).sum +
           physBudget ≤ Pure.MAX_HEAP_PHYS_INIT⌝) ∗
    allocMetaStateSep pl st physBudget slotsBudget
  post := fun _rb rb' =>
    let m := rb'.x0
    ∃ₛ (st' : Pure.MallocngState) (physBudget' slotsBudget' : Nat),
      ⌜AllocMetaPostPure st st' m ∧
        physBudget - 4096 ≤ physBudget' ∧
        physBudget' ≤ physBudget ∧
        slotsBudget - 2 ≤ slotsBudget' ∧
        slotsBudget' ≤ slotsBudget ∧
        4096 * st'.metaAreas.length +
          (st'.groups.map Pure.GroupDesc.physBytes).sum +
          physBudget' ≤ Pure.MAX_HEAP_PHYS_INIT⌝ ∗
      ⌜AllocMetaStepOutcome fastOnly st st' physBudget slotsBudget physBudget' slotsBudget'⌝ ∗
      ptsToU64 m .full 0#64 ∗
      ptsToU64 (m + 8#64) .full 0#64 ∗
      ptsToUninit (m + 16#64) 24 ∗
      allocMetaStateSep pl st' physBudget' slotsBudget'

@[simp] theorem allocMetaSpecAt_gib64 (pl : LinkPlacement) (st : Pure.MallocngState)
    (pb sb : Nat) (fo : Bool) :
    allocMetaSpecAt .gib64 pl st pb sb fo = allocMetaSpec pl st pb sb fo := by
  unfold allocMetaSpecAt allocMetaSpec; simp [allocMetaStateSepAt_gib64]

/-- Fast-only (`0`-byte, `0`-`vaSlots` reserve) open-state `AbiSpec` for `__malloc_alloc_meta`. -/
abbrev allocMetaFastSpec (pl : LinkPlacement) (st : Pure.MallocngState)
    (physBudget slotsBudget : Nat) : AbiSpec :=
  allocMetaSpec pl st physBudget slotsBudget true

#derive_abi_frames allocMetaSpec

/-- Return postcondition of `__malloc_alloc_meta` under `AbiCallOk.of_exact_stack`. -/
@[expose] def allocMetaRetPostAt (vg : VaGranularity) (pl : LinkPlacement) (rb0 : MachineRegs)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat) (fastOnly : Bool := false) :
    BitVec 64 → SepProp :=
  fun retPc =>
    ⌜retPc = rb0.x30⌝ ∗
    ∃ₛ rb' : MachineRegs,
      ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
      regsOwn rb' ∗
      StackBelow rb0.sp 144 ∗
      (allocMetaSpecAt vg pl st physBudget slotsBudget fastOnly).post rb0 rb'

abbrev allocMetaRetPost (pl : LinkPlacement) (rb0 : MachineRegs) (st : Pure.MallocngState)
    (physBudget slotsBudget : Nat) (fastOnly : Bool := false) : BitVec 64 → SepProp :=
  allocMetaRetPostAt .gib64 pl rb0 st physBudget slotsBudget fastOnly

/-- Full eta-expanded `MachineRegs` (including `SimdRegs.mk`) matching `sym_steps` normal form. -/
@[expose] def etaRegs (rb : MachineRegs) : MachineRegs :=
  MachineRegs.mk
    rb.x0 rb.x1 rb.x2 rb.x3 rb.x4 rb.x5 rb.x6 rb.x7
    rb.x8 rb.x9 rb.x10 rb.x11 rb.x12 rb.x13 rb.x14 rb.x15
    rb.x16 rb.x17 rb.x18 rb.x19 rb.x20 rb.x21 rb.x22 rb.x23
    rb.x24 rb.x25 rb.x26 rb.x27 rb.x28 rb.x29 rb.x30
    rb.sp rb.pstate rb.fpsr
    (SimdRegs.mk
      rb.simd.v0 rb.simd.v1 rb.simd.v2 rb.simd.v3 rb.simd.v4 rb.simd.v5 rb.simd.v6 rb.simd.v7
      rb.simd.v8 rb.simd.v9 rb.simd.v10 rb.simd.v11 rb.simd.v12 rb.simd.v13 rb.simd.v14 rb.simd.v15
      rb.simd.v16 rb.simd.v17 rb.simd.v18 rb.simd.v19 rb.simd.v20 rb.simd.v21 rb.simd.v22 rb.simd.v23
      rb.simd.v24 rb.simd.v25 rb.simd.v26 rb.simd.v27 rb.simd.v28 rb.simd.v29 rb.simd.v30 rb.simd.v31)

theorem etaRegs_eq (rb : MachineRegs) : rb = etaRegs rb := by
  unfold etaRegs
  rw [← AtomSep.SimdRegs.eta_eq rb.simd, ← AtomSep.MachineRegs.eta_eq rb]

/-! ## 2. Cut-Point 1 (`0x278 .. 0x288`): Common Epilogue (`stp xzr, xzr, [x19]; ret`) -/

/-- Callee-saved registers preserved across `__malloc_alloc_meta`'s `0x50`-byte stack frame
    (`x21 .. x28` and `d8 .. d15` equal `rb0` at `0x278`, while `x19, x20, x29, x30`
    live on the stack at `sp'` and `sp' + 0x10`). -/
structure AllocMetaFrame (rb0 rb : MachineRegs) : Prop where
  sp_eq : rb.sp = rb0.sp - 0x50#64
  x21_eq : rb.x21 = rb0.x21
  x22_eq : rb.x22 = rb0.x22
  x23_eq : rb.x23 = rb0.x23
  x24_eq : rb.x24 = rb0.x24
  x25_eq : rb.x25 = rb0.x25
  x26_eq : rb.x26 = rb0.x26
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

/-- `x25 .. x28` and `d8 .. d15` preservation across internal calls (`memcpy`, `mmap`, `mprotect`)
    while `x21 .. x24` are spilled at `sp' + 0x20` and `sp' + 0x30`. -/
structure AllocMetaSimd25 (rb0 rb : MachineRegs) : Prop where
  sp_eq : rb.sp = rb0.sp - 0x50#64
  x25_eq : rb.x25 = rb0.x25
  x26_eq : rb.x26 = rb0.x26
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

theorem AllocMetaSimd25.of_frame {rb0 rb : MachineRegs} (hf : AllocMetaFrame rb0 rb) :
    AllocMetaSimd25 rb0 rb :=
  ⟨hf.sp_eq, hf.x25_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq,
    hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq, hf.d12_eq, hf.d13_eq, hf.d14_eq, hf.d15_eq⟩

theorem AllocMetaSimd25.of_call {rb0 rb rb' : MachineRegs}
    (hs : AllocMetaSimd25 rb0 rb) (hcal : CalleeSavedPreserved rb rb') :
    AllocMetaSimd25 rb0 rb' :=
  ⟨hcal.sp_eq.trans hs.sp_eq,
    hcal.x25_eq.trans hs.x25_eq, hcal.x26_eq.trans hs.x26_eq,
    hcal.x27_eq.trans hs.x27_eq, hcal.x28_eq.trans hs.x28_eq,
    hcal.d8_eq.trans hs.d8_eq, hcal.d9_eq.trans hs.d9_eq,
    hcal.d10_eq.trans hs.d10_eq, hcal.d11_eq.trans hs.d11_eq,
    hcal.d12_eq.trans hs.d12_eq, hcal.d13_eq.trans hs.d13_eq,
    hcal.d14_eq.trans hs.d14_eq, hcal.d15_eq.trans hs.d15_eq⟩

theorem sp_sub80_aligned16 {sp0 : BitVec 64}
    (h16 : sp0.toNat % 16 = 0) (hbound : 0x50 ≤ sp0.toNat) :
    (sp0 - 0x50#64).toNat % 16 = 0 := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simpa using hbound))]
  change (sp0.toNat - 80) % 16 = 0
  omega

/-- Steps `__malloc_alloc_meta+0x278 .. 0x288` (`stp xzr, xzr, [x19]; mov x0, x19; ldp x19, x20;
    ldp x29, x30, [sp], #0x50; ret`) over `ptsToUninit m 16` + `ptsToUninit (sp' + 0x20) 48`. -/
theorem allocMeta_epilogue_uninit {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs}
    {m : BitVec 64}
    (hcode : ctx ⊢ CodeAtomLoaded malloc_alloc_metaAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 144 ≤ rb0.sp.toNat)
    (hf : AllocMetaFrame rb0 rb)
    (hx19 : rb.x19 = m)
    (hm_align : m.toNat % 8 = 0)
    (hm_bound : m.toNat + 16 ≤ 2 ^ 64) :
    let sp' := rb0.sp - 0x50#64
    Reaches onExit (pl.atomAddr malloc_alloc_metaAtom.id + 0x278#64)
      (ctx ∗ regsOwn rb ∗
        ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsToUninit (sp' + 0x20#64) 48 ∗
        StackBelow sp' (144 - 80) ∗
        ptsToUninit m 16 ∗ R)
      (fun retPc =>
        ⌜retPc = rb0.x30⌝ ∗
        ∃ₛ rb' : MachineRegs,
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗
          ⌜rb'.x0 = m⌝ ∗
          StackBelow rb0.sp 144 ∗
          ptsToU64 m .full 0#64 ∗
          ptsToU64 (m + 8#64) .full 0#64 ∗ R) := by
  intro sp'
  have hsp_al : sp'.toNat % 16 = 0 := sp_sub80_aligned16 hsp0 (by omega)
  have hsp_eq : rb.sp = sp' := hf.sp_eq
  have hrb : rb = { rb with sp := sp', x19 := m } := by
    rw [AtomSep.MachineRegs.eta_eq rb, hsp_eq, hx19]
  have _ := hm_align
  have _ := hm_bound
  rcases hf with ⟨_, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28,
    hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  rw [hrb]
  sym_steps
  have hsp_back : sp' + 80#64 = rb0.sp := by
    dsimp only [sp']; bv_omega
  rw [hsp_back]
  dsimp only [sp']
  sym_stack_free
  have hcap : 144 - 80 + 80 = 144 := rfl
  rw [hcap]
  have hsplit : ptsTo m .full (leBytes64 0#64 ++ leBytes64 0#64) =
      (ptsToU64 m .full 0#64 ∗ ptsToU64 (m + 8#64) .full 0#64) := by
    rw [ptsTo_append (by decide)]; rfl
  rw [hsplit]
  sym_ret

/-- Packages `allocMeta_epilogue_uninit` into `allocMetaRetPostAt vg pl rb0 st physBudget slotsBudget`. -/
theorem allocMeta_epilogue_finish {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs}
    {st st' : Pure.MallocngState}
    {physBudget slotsBudget physBudget' slotsBudget' : Nat}
    {fastOnly : Bool}
    {m : BitVec 64}
    (hcode : ctx ⊢ CodeAtomLoaded malloc_alloc_metaAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 144 ≤ rb0.sp.toNat)
    (hf : AllocMetaFrame rb0 rb)
    (hx19 : rb.x19 = m)
    (hpost : AllocMetaPostPure st st' m)
    (hphys_lo : physBudget - 4096 ≤ physBudget')
    (hphys_hi : physBudget' ≤ physBudget)
    (hslots_lo : slotsBudget - 2 ≤ slotsBudget')
    (hslots_hi : slotsBudget' ≤ slotsBudget)
    (hphys_cap : 4096 * st'.metaAreas.length +
      (st'.groups.map Pure.GroupDesc.physBytes).sum + physBudget' ≤ maxHeapPhysInit vg)
    (hstep : AllocMetaStepOutcome fastOnly st st' physBudget slotsBudget physBudget' slotsBudget') :
    let sp' := rb0.sp - 0x50#64
    Reaches onExit (pl.atomAddr malloc_alloc_metaAtom.id + 0x278#64)
      (ctx ∗ regsOwn rb ∗
        ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsToUninit (sp' + 0x20#64) 48 ∗
        StackBelow sp' (144 - 80) ∗
        ptsToUninit m 16 ∗
        ptsToUninit (m + 16#64) 24 ∗
        allocMetaStateSepAt vg pl st' physBudget' slotsBudget')
      (allocMetaRetPostAt vg pl rb0 st physBudget slotsBudget fastOnly) := by
  intro sp'
  have hm_align : m.toNat % 8 = 0 := hpost.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hm_lim : m.toNat + 40 ≤ Pure.PURE_USER_VA_LIMIT := hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpow : Pure.PURE_USER_VA_LIMIT < 2 ^ 64 := by decide
  have hm_bound : m.toNat + 16 ≤ 2 ^ 64 := by omega
  have hep := allocMeta_epilogue_uninit (onExit := onExit)
    (R := ptsToUninit (m + 16#64) 24 ∗ allocMetaStateSepAt vg pl st' physBudget' slotsBudget')
    hcode hsp0 hsp_bound hf hx19 hm_align hm_bound
  refine Reaches.mono_post (fun retPc => ?_) hep
  dsimp only [allocMetaRetPostAt, allocMetaSpecAt]
  refine sepConj_mono_right _ (sepExists_elim fun rb' => ?_)
  refine Entails.trans ?_ (sepExists_intro _ rb')
  have hex0 :
      (⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ ⌜rb'.x0 = m⌝ ∗
        StackBelow rb0.sp 144 ∗ ptsToU64 m .full 0#64 ∗
        ptsToU64 (m + 8#64) .full 0#64 ∗
        (ptsToUninit (m + 16#64) 24 ∗ allocMetaStateSepAt vg pl st' physBudget' slotsBudget')) ⊢
      ⌜rb'.x0 = m⌝ := by sep_frame
  refine Entails.trans (assert_pure_left hex0) (pure_sepConj_elim_left fun hx0 => ?_)
  subst hx0
  have hpure_all :
      AllocMetaPostPure st st' rb'.x0 ∧
      physBudget - 4096 ≤ physBudget' ∧
      physBudget' ≤ physBudget ∧
      slotsBudget - 2 ≤ slotsBudget' ∧
      slotsBudget' ≤ slotsBudget ∧
      4096 * st'.metaAreas.length +
        (st'.groups.map Pure.GroupDesc.physBytes).sum +
        physBudget' ≤ maxHeapPhysInit vg :=
    ⟨hpost, hphys_lo, hphys_hi, hslots_lo, hslots_hi, hphys_cap⟩
  let body (s : Pure.MallocngState) (pb sb : Nat) : SepProp :=
    ⌜AllocMetaPostPure st s rb'.x0 ∧
      physBudget - 4096 ≤ pb ∧
      pb ≤ physBudget ∧
      slotsBudget - 2 ≤ sb ∧
      sb ≤ slotsBudget ∧
      4096 * s.metaAreas.length +
        (s.groups.map Pure.GroupDesc.physBytes).sum +
        pb ≤ maxHeapPhysInit vg⌝ ∗
    ⌜AllocMetaStepOutcome fastOnly st s physBudget slotsBudget pb sb⌝ ∗
    ptsToU64 rb'.x0 .full 0#64 ∗
    ptsToU64 (rb'.x0 + 8#64) .full 0#64 ∗
    ptsToUninit (rb'.x0 + 16#64) 24 ∗
    allocMetaStateSepAt vg pl s pb sb
  have hex_intro : body st' physBudget' slotsBudget' ⊢
      ∃ₛ (s : Pure.MallocngState) (pb sb : Nat), body s pb sb :=
    Entails.trans (sepExists_intro (fun sb => body st' physBudget' sb) slotsBudget')
      (Entails.trans (sepExists_intro (fun pb => ∃ₛ sb, body st' pb sb) physBudget')
        (sepExists_intro (fun s => ∃ₛ pb sb, body s pb sb) st'))
  refine Entails.trans ?_
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hex_intro)))
  dsimp only [body]
  have _ := hpure_all
  have _ := hstep
  sep_frame

/-! ## 3. Cut-Point 2 (`0x25c .. 0x288`): `avail_meta` Tail Carve -/

/-- Bundles the 162 array/byte elements of `mallocCtxSep` (`+0x50 .. +0x397`) that
    `__malloc_alloc_meta` never touches into a single opaque atom for fast `sep_perm` / `sym_steps`. -/
def mallocCtxArraysSep (ctxAddr : BitVec 64) (st : Pure.MallocngState) : SepProp :=
  sepList (fun sc => ptsToU64 (ctxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)) .full
    (activeHeadMetaAddr st sc)) (List.range 48) ∗
  sepList (fun sc => ptsToU64 (ctxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc)) .full
    (st.usageByClass.getD sc 0#64)) (List.range 48) ∗
  sepList (fun i => ptsTo (ctxAddr + BitVec.ofNat 64 (0x350 + i)) .full
    [st.unmapSeq.getD i 0#8]) (List.range 32) ∗
  sepList (fun i => ptsTo (ctxAddr + BitVec.ofNat 64 (0x370 + i)) .full
    [st.bounces.getD i 0#8]) (List.range 32) ∗
  ptsTo (ctxAddr + 0x390#64) .full [st.seq] ∗
  ptsTo (ctxAddr + 0x391#64) .full (List.replicate 7 0#8)

theorem mallocCtxSep_eq_arrays (ctxAddr : BitVec 64) (st : Pure.MallocngState) :
    mallocCtxSep ctxAddr st =
      (ptsToU64 ctxAddr .full st.secret ∗
        ptsToU32 (ctxAddr + 0x08#64) .full (BitVec.ofNat 32 st.initDone) ∗
        ptsToU32 (ctxAddr + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗
        ptsToU64 (ctxAddr + 0x10#64) .full (st.freeMetaRing.headD 0#64) ∗
        ptsTo (ctxAddr + 0x18#64) .full
          (leBytes64 st.availMeta ++ leBytes64 (BitVec.ofNat 64 st.availMetaCount)) ∗
        ptsTo (ctxAddr + 0x28#64) .full
          (leBytes64 (BitVec.ofNat 64 st.availMetaAreas) ++ leBytes64 (BitVec.ofNat 64 st.metaAllocShift)) ∗
        ptsToU64 (ctxAddr + 0x38#64) .full st.metaAreaHead ∗
        ptsToU64 (ctxAddr + 0x40#64) .full st.metaAreaTail ∗
        ptsToU64 (ctxAddr + 0x48#64) .full st.availMetaAreaBrk ∗
        mallocCtxArraysSep ctxAddr st ∗
        ptsToU64 (ctxAddr + 0x398#64) .full st.ctxBrk) := by
  unfold mallocCtxSep mallocCtxArraysSep
  simp only [sepConj_assoc]

theorem mallocCtxArraysSep_congr (ctxAddr : BitVec 64) {st st' : Pure.MallocngState}
    (hg : st'.groups = st.groups)
    (ha : st'.activeRings = st.activeRings)
    (hu : st'.usageByClass = st.usageByClass)
    (hunm : st'.unmapSeq = st.unmapSeq)
    (hb : st'.bounces = st.bounces)
    (hseq : st'.seq = st.seq) :
    mallocCtxArraysSep ctxAddr st' = mallocCtxArraysSep ctxAddr st := by
  unfold mallocCtxArraysSep
  have hact : (fun sc => ptsToU64 (ctxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)) .full
      (activeHeadMetaAddr st' sc)) =
      (fun sc => ptsToU64 (ctxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)) .full
      (activeHeadMetaAddr st sc)) := by
    funext sc
    unfold activeHeadMetaAddr
    rw [ha, hg]
  rw [hact, hu, hunm, hb, hseq]

attribute [irreducible] mallocCtxArraysSep

@[simp] theorem add_pageOf_lo12Of (x : BitVec 64) :
    Add.add (Arm64.Obj.pageOf x) (Arm64.Obj.lo12Of x) = x :=
  AtomSep.Pure.pageOf_add_lo12Of x

theorem ctxAddr_off_toNat {ctxAddr : BitVec 64} (off : Nat)
    (hbnd : ctxAddr.toNat + 928 ≤ USER_VA_LIMIT) (hoff : off ≤ 928) :
    (ctxAddr + BitVec.ofNat 64 off).toNat = ctxAddr.toNat + off := by
  have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : ctxAddr.toNat + off < 2 ^ 64)]

theorem ctxAddr_off_align8 {ctxAddr : BitVec 64} (off : Nat)
    (hal : ctxAddr.toNat % 8 = 0) (hbnd : ctxAddr.toNat + 928 ≤ USER_VA_LIMIT)
    (hoff : off ≤ 928) (hal_off : off % 8 = 0) :
    (ctxAddr + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  rw [ctxAddr_off_toNat off hbnd hoff]
  omega

theorem ctxAddr_off_bound {ctxAddr : BitVec 64} (off sz : Nat)
    (hbnd : ctxAddr.toNat + 928 ≤ USER_VA_LIMIT) (hoff : off + sz ≤ 928) :
    (ctxAddr + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
  rw [ctxAddr_off_toNat off hbnd (by omega)]
  omega

private theorem metaAreaSep_carve_one (sec : BitVec 64) (ma : Pure.MetaAreaDesc)
    (hcs : ma.carvedSlots < Pure.META_AREA_NSLOTS) :
    let m := ma.base + BitVec.ofNat 64 (24 + 40 * ma.carvedSlots)
    let ma' : Pure.MetaAreaDesc := { ma with carvedSlots := ma.carvedSlots + 1 }
    metaAreaSep sec ma =
      (ptsToUninit m 16 ∗ ptsToUninit (m + 16#64) 24 ∗ metaAreaSep sec ma') := by
  intro m ma'
  have hns : Pure.META_AREA_NSLOTS = 101 := rfl
  have hrem : 40 * (Pure.META_AREA_NSLOTS - ma.carvedSlots) =
      16 + (24 + 40 * (Pure.META_AREA_NSLOTS - (ma.carvedSlots + 1))) := by omega
  have hbnd1 : 16 + (24 + 40 * (Pure.META_AREA_NSLOTS - (ma.carvedSlots + 1))) ≤ 2 ^ 64 := by
    have hpow : 4040 ≤ 2 ^ 64 := by decide
    omega
  have hbnd2 : 24 + 40 * (Pure.META_AREA_NSLOTS - (ma.carvedSlots + 1)) ≤ 2 ^ 64 := by omega
  have hnum : 24 + 40 * ma.carvedSlots + 16 + 24 = 24 + 40 * (ma.carvedSlots + 1) := by omega
  have hadj : (m + BitVec.ofNat 64 16) + BitVec.ofNat 64 24 =
      ma.base + BitVec.ofNat 64 (24 + 40 * (ma.carvedSlots + 1)) := by
    dsimp only [m]
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
      ← Nat.add_assoc, hnum]
  unfold metaAreaSep
  dsimp only [ma']
  rw [hrem, ptsToUninit_add (addr := m) hbnd1, ptsToUninit_add (addr := m + BitVec.ofNat 64 16) hbnd2,
    hadj]
  change (ptsToU64 ma.base .full sec ∗
      (if ma.next == 0#64 then ptsToUninit (ma.base + 8#64) 8 else ptsToU64 (ma.base + 8#64) .full ma.next) ∗
      ptsToU32 (ma.base + 16#64) .full 101#32 ∗
      ptsToUninit (ma.base + 20#64) 4 ∗
      (ptsToUninit m 16 ∗ (ptsToUninit (m + 16#64) 24 ∗
        ptsToUninit (ma.base + BitVec.ofNat 64 (24 + 40 * (ma.carvedSlots + 1)))
          (40 * (Pure.META_AREA_NSLOTS - (ma.carvedSlots + 1))))) ∗
      ptsToUninit (ma.base + 4064#64) 32 ∗
      (if ma.fromMmap then vaSlotsAt (metaAreaVg ma.vgTag) 2 else emp)) = _
  apply Entails.antisymm
  · sep_perm
  · sep_perm

/-- Steps `__malloc_alloc_meta+0x26c .. 0x288` (`add x20, x20, :lo12:ctx; add x1, x19, #0x28;
    stp x1, x0, [x20, #0x18]; stp xzr, xzr, [x19]; ...; ret`), shared by `allocMeta_carve_avail`
    and `allocMeta_link_new_area`. -/
theorem allocMeta_carve_tail {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs}
    {st st' : Pure.MallocngState}
    {physBudget slotsBudget physBudget' slotsBudget' : Nat}
    {fastOnly : Bool}
    {m oldAvailMeta oldAvailCount : BitVec 64}
    (hpl : MallocngPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded malloc_alloc_metaAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 144 ≤ rb0.sp.toNat)
    (hf : AllocMetaFrame rb0 rb)
    (hx20 : rb.x20 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id))
    (hx19 : rb.x19 = m)
    (hx0 : rb.x0 = BitVec.ofNat 64 st'.availMetaCount)
    (hav_meta : st'.availMeta = m + 40#64)
    (hpost : AllocMetaPostPure st st' m)
    (hphys_lo : physBudget - 4096 ≤ physBudget')
    (hphys_hi : physBudget' ≤ physBudget)
    (hslots_lo : slotsBudget - 2 ≤ slotsBudget')
    (hslots_hi : slotsBudget' ≤ slotsBudget)
    (hphys_cap : 4096 * st'.metaAreas.length +
      (st'.groups.map Pure.GroupDesc.physBytes).sum + physBudget' ≤ maxHeapPhysInit vg)
    (hstep : AllocMetaStepOutcome fastOnly st st' physBudget slotsBudget physBudget' slotsBudget') :
    let sp' := rb0.sp - 0x50#64
    let ctxAddr := pl.atomAddr malloc_contextAtom.id
    Reaches onExit (pl.atomAddr malloc_alloc_metaAtom.id + 0x26c#64)
      (ctx ∗ regsOwn rb ∗
        ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsToUninit (sp' + 0x20#64) 48 ∗
        StackBelow sp' (144 - 80) ∗
        ptsToUninit m 16 ∗
        ptsToUninit (m + 16#64) 24 ∗
        ptsToU64 ctxAddr .full st'.secret ∗
        ptsToU32 (ctxAddr + 0x08#64) .full (BitVec.ofNat 32 st'.initDone) ∗
        ptsToU32 (ctxAddr + 0x0c#64) .full (BitVec.ofNat 32 st'.mmapCounter) ∗
        ptsToU64 (ctxAddr + 0x10#64) .full (st'.freeMetaRing.headD 0#64) ∗
        ptsTo (ctxAddr + 0x18#64) .full (leBytes64 oldAvailMeta ++ leBytes64 oldAvailCount) ∗
        ptsTo (ctxAddr + 0x28#64) .full
          (leBytes64 (BitVec.ofNat 64 st'.availMetaAreas) ++ leBytes64 (BitVec.ofNat 64 st'.metaAllocShift)) ∗
        ptsToU64 (ctxAddr + 0x38#64) .full st'.metaAreaHead ∗
        ptsToU64 (ctxAddr + 0x40#64) .full st'.metaAreaTail ∗
        ptsToU64 (ctxAddr + 0x48#64) .full st'.availMetaAreaBrk ∗
        mallocCtxArraysSep ctxAddr st' ∗
        ptsToU64 (ctxAddr + 0x398#64) .full st'.ctxBrk ∗
        brkOwn st'.brkStart st'.brkCur ∗
        ErrnoOwn ∗
        protNoneRange st'.availMetaAreaBrk (4096 * st'.availMetaAreas) ∗
        sepList (metaAreaSep st'.secret) st'.metaAreas ∗
        sepList (freeMetaNodeSep st'.freeMetaRing) st'.freeMetaRing.zipIdx ∗
        physMem physBudget' ∗
        vaSlotsAt vg slotsBudget')
      (allocMetaRetPostAt vg pl rb0 st physBudget slotsBudget fastOnly) := by
  intro sp' ctxAddr
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  have h18_al : (pl.atomAddr malloc_contextAtomId + 0x18#64).toNat % 8 = 0 := by
    rw [← hmca]; exact ctxAddr_off_align8 24 hpl.ctx_align hpl.ctx_bound (by decide) (by decide)
  have h18_bnd : (pl.atomAddr malloc_contextAtomId + 0x18#64).toNat + 16 ≤ 2 ^ 64 := by
    rw [← hmca]; exact ctxAddr_off_bound 24 16 hpl.ctx_bound (by decide)
  have hx20' : rb.x20 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId) := by
    rw [← hmca]; exact hx20
  have hrb : rb = { rb with x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId), x19 := m,
                            x0 := BitVec.ofNat 64 st'.availMetaCount } := by
    rw [AtomSep.MachineRegs.eta_eq rb, hx20', hx19, hx0]
  dsimp only [ctxAddr]
  rw [hmca, hrb]
  sym_steps 2
  rw [add_pageOf_lo12Of]
  sym_step
  have hm40 : m + 0x28#64 = st'.availMeta := hav_meta.symm
  rw [hm40]
  have hf' : AllocMetaFrame rb0
      { rb with x20 := pl.atomAddr malloc_contextAtomId, x19 := m,
                x0 := BitVec.ofNat 64 st'.availMetaCount, x1 := st'.availMeta } :=
    ⟨hf.sp_eq, hf.x21_eq, hf.x22_eq, hf.x23_eq, hf.x24_eq,
      hf.x25_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq,
      hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq, hf.d12_eq, hf.d13_eq, hf.d14_eq, hf.d15_eq⟩
  refine Reaches.mono_pre ?_
    (allocMeta_epilogue_finish (vg := vg) hcode hsp0 hsp_bound hf' rfl hpost
      hphys_lo hphys_hi hslots_lo hslots_hi hphys_cap hstep)
  unfold allocMetaStateSepAt
  rw [mallocCtxSep_eq_arrays, hmca]
  sep_perm

/-- Steps `__malloc_alloc_meta+0x264 .. 0x288` when `0 < st.availMetaCount`. -/
theorem allocMeta_carve_avail {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs}
    {st : Pure.MallocngState}
    {physBudget slotsBudget : Nat}
    {fastOnly : Bool}
    (hpl : MallocngPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded malloc_alloc_metaAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 144 ≤ rb0.sp.toNat)
    (hf : AllocMetaFrame rb0 rb)
    (hx1 : rb.x1 = pl.atomAddr malloc_contextAtom.id)
    (hx20 : rb.x20 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id))
    (hx0 : rb.x0 = BitVec.ofNat 64 st.availMetaCount)
    (hinv : Pure.MallocngStateInv st)
    (hinit : st.initDone = 1)
    (hring : st.freeMetaRing = [])
    (hav : 0 < st.availMetaCount)
    (hphys_cap : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg) :
    let sp' := rb0.sp - 0x50#64
    Reaches onExit (pl.atomAddr malloc_alloc_metaAtom.id + 0x264#64)
      (ctx ∗ regsOwn rb ∗
        ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsToUninit (sp' + 0x20#64) 48 ∗
        StackBelow sp' (144 - 80) ∗
        allocMetaStateSepAt vg pl st physBudget slotsBudget)
      (allocMetaRetPostAt vg pl rb0 st physBudget slotsBudget fastOnly) := by
  intro sp'
  rcases Pure.carveAvailMeta_exists hinv hinit hring hav with
    ⟨idx, hidx, hav_eq, hcs_lt, _, hpost⟩
  let ma := st.metaAreas[idx]'hidx
  let ma' : Pure.MetaAreaDesc := { ma with carvedSlots := ma.carvedSlots + 1 }
  let st' := Pure.carveAvailMetaState st idx ma'
  have h18_al : (pl.atomAddr malloc_contextAtom.id + 0x18#64).toNat % 8 = 0 :=
    ctxAddr_off_align8 24 hpl.ctx_align hpl.ctx_bound (by decide) (by decide)
  have h18_bnd : (pl.atomAddr malloc_contextAtom.id + 0x18#64).toNat + 16 ≤ 2 ^ 64 :=
    ctxAddr_off_bound 24 16 hpl.ctx_bound (by decide)
  have hrb : rb = { rb with x1 := pl.atomAddr malloc_contextAtom.id,
                            x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id),
                            x0 := BitVec.ofNat 64 st.availMetaCount } := by
    rw [AtomSep.MachineRegs.eta_eq rb, hx1, hx20, hx0]
  unfold allocMetaStateSepAt
  rw [mallocCtxSep_eq_arrays, sepList_extract (metaAreaSep st.secret) st.metaAreas idx hidx]
  change Reaches onExit _ (ctx ∗ regsOwn rb ∗ _ ∗ _ ∗ _ ∗ _ ∗
    (_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _) ∗
    _ ∗ _ ∗ _ ∗ (metaAreaSep st.secret ma ∗ sepList (metaAreaSep st.secret) _) ∗ _ ∗ _ ∗ _) _
  rw [metaAreaSep_carve_one st.secret ma hcs_lt, ← hav_eq]
  rw [hrb]
  sym_steps 2
  have hsub : BitVec.ofNat 64 st.availMetaCount - 1#64 =
      BitVec.ofNat 64 (st.availMetaCount - 1) := by
    have hle101 : st.availMetaCount ≤ 101 := hinv.2.2.1
    have h1 : (BitVec.ofNat 64 st.availMetaCount).toNat = st.availMetaCount := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have h2 : (BitVec.ofNat 64 (st.availMetaCount - 1)).toNat = st.availMetaCount - 1 := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have h3 : (1#64 : BitVec 64).toNat = 1 := rfl
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h3, h1]; exact hav)), h1, h2, h3]
  have harr_eq : mallocCtxArraysSep (pl.atomAddr malloc_contextAtom.id) st =
      mallocCtxArraysSep (pl.atomAddr malloc_contextAtom.id) st' :=
    (mallocCtxArraysSep_congr _ (st := st) (st' := st') rfl rfl rfl rfl rfl rfl).symm
  have hphys_cap' : 4096 * st'.metaAreas.length +
      (st'.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg := by
    dsimp only [st', Pure.carveAvailMetaState]
    rw [List.length_set]
    exact hphys_cap
  let rb2 := { rb with x1 := pl.atomAddr malloc_contextAtom.id,
                       x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id),
                       x19 := st.availMeta,
                       x0 := BitVec.ofNat 64 st.availMetaCount - 1#64 }
  have hf2 : AllocMetaFrame rb0 rb2 :=
    ⟨hf.sp_eq, hf.x21_eq, hf.x22_eq, hf.x23_eq, hf.x24_eq,
      hf.x25_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq,
      hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq, hf.d12_eq, hf.d13_eq, hf.d14_eq, hf.d15_eq⟩
  have hstep_avail : AllocMetaStepOutcome fastOnly st st' physBudget slotsBudget physBudget slotsBudget := by
    left
    refine ⟨Or.inr hav, ?_, ?_, rfl, rfl⟩
    · dsimp only [st', Pure.carveAvailMetaState]; exact List.length_set
    · dsimp only [st', Pure.carveAvailMetaState]; omega
  refine Reaches.mono_pre ?_
    (allocMeta_carve_tail (vg := vg) (st' := st') (physBudget' := physBudget) (slotsBudget' := slotsBudget)
      (oldAvailMeta := st.availMeta) (oldAvailCount := BitVec.ofNat 64 st.availMetaCount)
      hpl hcode hsp0 hsp_bound hf2 rfl rfl hsub rfl hpost
      (by omega) (Nat.le_refl _) (by omega) (Nat.le_refl _) hphys_cap' hstep_avail)
  have hset := sepList_set (metaAreaSep st.secret) st.metaAreas idx hidx ma'
  dsimp only [st', Pure.carveAvailMetaState]
  rw [harr_eq, ← hset]
  sep_perm

/-! ## 4. Cut-Point 3 (`0x28 .. 0x58` & `0xdc .. 0xe0`): `free_meta_head` Circular-Ring Pop -/

private theorem freeMeta_mem_geom {st : Pure.MallocngState} {x : BitVec 64}
    (hinv : Pure.MallocngStateInv st) (hx : x ∈ st.freeMetaRing) :
    x ≠ 0#64 ∧
    x.toNat % 8 = 0 ∧
    x.toNat + 8 ≤ 2 ^ 64 ∧
    (x + 8#64).toNat % 8 = 0 ∧
    (x + 8#64).toNat + 8 ≤ 2 ^ 64 ∧
    x.toNat + 16 ≤ 2 ^ 64 := by
  rcases hinv with ⟨_, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _,
    _, _, _, hma_wf, _, hfm_wf, _⟩
  have hring_wf := hfm_wf x hx
  rcases hring_wf.2 with ⟨ma, hma, k, hk, rfl⟩
  have hma_wf' := hma_wf ma hma
  have hgeom := Pure.carvedSlot_geometry hma_wf'.2.1 hma_wf'.2.2.1 hma_wf'.2.2.2.1
    (Nat.lt_of_lt_of_le hk hma_wf'.2.2.2.2)
  have hpow : Pure.PURE_USER_VA_LIMIT < 2 ^ 64 := by decide
  have hm_lim : (ma.base + BitVec.ofNat 64 (24 + 40 * k)).toNat + 40 ≤ Pure.PURE_USER_VA_LIMIT :=
    hgeom.2.2.2.2
  have hm_al : (ma.base + BitVec.ofNat 64 (24 + 40 * k)).toNat % 8 = 0 := hgeom.2.2.1
  have hp8_eq : ((ma.base + BitVec.ofNat 64 (24 + 40 * k)) + 8#64).toNat =
      (ma.base + BitVec.ofNat 64 (24 + 40 * k)).toNat + 8 := by
    rw [BitVec.toNat_add]
    change ((ma.base + BitVec.ofNat 64 (24 + 40 * k)).toNat + 8) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨hgeom.2.1, hm_al, by omega, by rw [hp8_eq]; omega, by rw [hp8_eq]; omega, by omega⟩

private theorem reaches_epilogue_from_u64pair {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs}
    {st st' : Pure.MallocngState}
    {physBudget slotsBudget : Nat}
    {fastOnly : Bool}
    {m v0 v1 : BitVec 64}
    (hcode : ctx ⊢ CodeAtomLoaded malloc_alloc_metaAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 144 ≤ rb0.sp.toNat)
    (hf : AllocMetaFrame rb0 rb)
    (hx19 : rb.x19 = m)
    (hpost : AllocMetaPostPure st st' m)
    (hphys_cap : 4096 * st'.metaAreas.length +
      (st'.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg)
    (hstep : AllocMetaStepOutcome fastOnly st st' physBudget slotsBudget physBudget slotsBudget) :
    let sp' := rb0.sp - 0x50#64
    Reaches onExit (pl.atomAddr malloc_alloc_metaAtom.id + 0x278#64)
      (ctx ∗ regsOwn rb ∗
        ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsToUninit (sp' + 0x20#64) 48 ∗
        StackBelow sp' (144 - 80) ∗
        ptsToU64 m .full v0 ∗
        ptsToU64 (m + 8#64) .full v1 ∗
        ptsToUninit (m + 16#64) 24 ∗
        allocMetaStateSepAt vg pl st' physBudget slotsBudget)
      (allocMetaRetPostAt vg pl rb0 st physBudget slotsBudget fastOnly) := by
  intro sp'
  have hmerge : (ptsToU64 m .full v0 ∗ ptsToU64 (m + 8#64) .full v1) =
      ptsTo m .full (leBytes64 v0 ++ leBytes64 v1) :=
    (ptsTo_append (by rw [length_leBytes64, length_leBytes64]; decide)).symm
  have hbupd : ptsTo m .full (leBytes64 v0 ++ leBytes64 v1) ⊢ |==> ptsToUninit m 16 := by
    have hlen : (leBytes64 v0 ++ leBytes64 v1).length = 16 := by
      rw [List.length_append, length_leBytes64, length_leBytes64]
    rw [← hlen]
    exact ptsTo_uninit_of_full m (leBytes64 v0 ++ leBytes64 v1)
  let frameRest : SepProp :=
    ctx ∗ regsOwn rb ∗
      ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
      ptsToUninit (sp' + 0x20#64) 48 ∗
      StackBelow sp' (144 - 80) ∗
      ptsToUninit (m + 16#64) 24 ∗
      allocMetaStateSepAt vg pl st' physBudget slotsBudget
  refine Reaches.mono_pre (P' := ptsTo m .full (leBytes64 v0 ++ leBytes64 v1) ∗ frameRest) ?_ ?_
  · dsimp only [frameRest]
    rw [← hmerge]
    sep_perm
  · refine Reaches.bupd_left (Q := ptsToUninit m 16 ∗ frameRest)
      (Entails.trans (sepConj_mono_left frameRest hbupd) (bupd_frame_r _ _)) ?_
    refine Reaches.mono_pre ?_
      (allocMeta_epilogue_finish (vg := vg) hcode hsp0 hsp_bound hf hx19 hpost
        (by omega) (Nat.le_refl _) (by omega) (Nat.le_refl _) hphys_cap hstep)
    dsimp only [frameRest]
    sep_perm

private theorem sepList_mid_reindex (m m1 : BitVec 64) (mid : List (BitVec 64)) (mLast : BitVec 64) :
    ∀ (sfx : List (BitVec 64)) (k : Nat),
      k + sfx.length = mid.length →
      (∀ (j : Nat) (hj : j < sfx.length), ∃ hjm : k + j < mid.length, sfx[j]'hj = mid[k + j]'hjm) →
      sepList (freeMetaNodeSep (m :: m1 :: (mid ++ [mLast]))) (sfx.zipIdx (k + 2)) =
        sepList (freeMetaNodeSep (m1 :: (mid ++ [mLast]))) (sfx.zipIdx (k + 1)) := by
  intro sfx
  induction sfx with
  | nil => intro k _ _; rfl
  | cons x xs ih =>
    intro k hlen hget
    rw [List.zipIdx_cons, List.zipIdx_cons, sepList_cons, sepList_cons]
    rcases hget 0 (by simp) with ⟨hk0, _⟩
    have hk : k < mid.length := by omega
    have hprev := Pure.ringPrev_three_mid m m1 mid mLast hk
    have hnext := Pure.ringNext_three_mid m m1 mid mLast hk
    have hnode : freeMetaNodeSep (m :: m1 :: (mid ++ [mLast])) (x, k + 2) =
        freeMetaNodeSep (m1 :: (mid ++ [mLast])) (x, k + 1) := by
      simp only [freeMetaNodeSep, hprev, hnext]
    have htail : sepList (freeMetaNodeSep (m :: m1 :: (mid ++ [mLast]))) (xs.zipIdx (k + 2 + 1)) =
        sepList (freeMetaNodeSep (m1 :: (mid ++ [mLast]))) (xs.zipIdx (k + 1 + 1)) := by
      have h1 : k + 2 + 1 = (k + 1) + 2 := by omega
      have h2 : k + 1 + 1 = (k + 1) + 1 := by omega
      rw [h1, h2]
      refine ih (k + 1) (by simp at hlen; omega) fun j hj => ?_
      rcases hget (j + 1) (by simp [hj]) with ⟨hjm, heq⟩
      exact ⟨by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 j] using heq⟩
    rw [hnode, htail]

private theorem sepList_freeMeta_three_pre (m m1 : BitVec 64) (mid : List (BitVec 64))
    (mLast : BitVec 64) :
    let ring := m :: m1 :: (mid ++ [mLast])
    let rest := m1 :: (mid ++ [mLast])
    sepList (freeMetaNodeSep ring) ring.zipIdx =
      (ptsToU64 m .full mLast ∗
        ptsToU64 (m + 8#64) .full m1 ∗
        ptsToUninit (m + 16#64) 24 ∗
        ptsToU64 m1 .full m ∗
        ptsToU64 (m1 + 8#64) .full (Pure.ringNext rest 0) ∗
        ptsToUninit (m1 + 16#64) 24 ∗
        sepList (freeMetaNodeSep rest) (mid.zipIdx 1) ∗
        ptsToU64 mLast .full (Pure.ringPrev rest (mid.length + 1)) ∗
        ptsToU64 (mLast + 8#64) .full m ∗
        ptsToUninit (mLast + 16#64) 24) := by
  intro ring rest
  have hz : ring.zipIdx = (m, 0) :: (m1, 1) :: (mid.zipIdx 2 ++ [(mLast, mid.length + 2)]) := by
    dsimp only [ring]
    rw [List.zipIdx_cons, List.zipIdx_cons, List.zipIdx_append]
    simp [Nat.add_comm]
  rw [hz, sepList_cons, sepList_cons, sepList_append, sepList_cons, sepList_nil, sepConj_emp]
  have hm_eq : sepList (freeMetaNodeSep ring) (mid.zipIdx 2) =
      sepList (freeMetaNodeSep rest) (mid.zipIdx 1) :=
    sepList_mid_reindex m m1 mid mLast mid 0 (by simp) fun j hj => ⟨by simpa using hj, by simp⟩
  rw [hm_eq]
  unfold freeMetaNodeSep
  dsimp only [ring, rest]
  rw [Pure.ringPrev_three_0, Pure.ringNext_three_0,
    Pure.ringPrev_three_1, Pure.ringNext_three_1,
    Pure.ringPrev_three_last, Pure.ringNext_three_last_old]
  simp only [sepConj_assoc]

private theorem sepList_freeMeta_three_post (m1 : BitVec 64) (mid : List (BitVec 64))
    (mLast : BitVec 64) :
    let rest := m1 :: (mid ++ [mLast])
    (ptsToU64 m1 .full mLast ∗
      ptsToU64 (m1 + 8#64) .full (Pure.ringNext rest 0) ∗
      ptsToUninit (m1 + 16#64) 24 ∗
      sepList (freeMetaNodeSep rest) (mid.zipIdx 1) ∗
      ptsToU64 mLast .full (Pure.ringPrev rest (mid.length + 1)) ∗
      ptsToU64 (mLast + 8#64) .full m1 ∗
      ptsToUninit (mLast + 16#64) 24) =
      sepList (freeMetaNodeSep rest) rest.zipIdx := by
  intro rest
  have hz : rest.zipIdx = (m1, 0) :: (mid.zipIdx 1 ++ [(mLast, mid.length + 1)]) := by
    dsimp only [rest]
    rw [List.zipIdx_cons, List.zipIdx_append]
    simp [Nat.add_comm]
  rw [hz, sepList_cons, sepList_append, sepList_cons, sepList_nil, sepConj_emp]
  unfold freeMetaNodeSep
  dsimp only [rest]
  rw [Pure.ringPrev_three_head_rest, Pure.ringNext_three_last_new]
  simp only [sepConj_assoc]

private theorem exists_append_singleton {α : Type} (x : α) (xs : List α) :
    ∃ (mid : List α) (last : α), x :: xs = mid ++ [last] := by
  induction xs generalizing x with
  | nil => exact ⟨[], x, rfl⟩
  | cons y ys ih =>
    rcases ih y with ⟨mid, last, h⟩
    exact ⟨x :: mid, last, by rw [h]; rfl⟩

/-- Opaque bundle of all `allocMetaStateSepAt` atoms untouched by `free_meta_head` pop. -/
private def allocMetaPopFrameSep (vg : VaGranularity) (pl : LinkPlacement) (st : Pure.MallocngState)
    (physBudget slotsBudget : Nat) : SepProp :=
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  ptsToU64 ctxAddr .full st.secret ∗
  ptsToU32 (ctxAddr + 0x08#64) .full (BitVec.ofNat 32 st.initDone) ∗
  ptsToU32 (ctxAddr + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗
  ptsTo (ctxAddr + 0x18#64) .full
    (leBytes64 st.availMeta ++ leBytes64 (BitVec.ofNat 64 st.availMetaCount)) ∗
  ptsTo (ctxAddr + 0x28#64) .full
    (leBytes64 (BitVec.ofNat 64 st.availMetaAreas) ++ leBytes64 (BitVec.ofNat 64 st.metaAllocShift)) ∗
  ptsToU64 (ctxAddr + 0x38#64) .full st.metaAreaHead ∗
  ptsToU64 (ctxAddr + 0x40#64) .full st.metaAreaTail ∗
  ptsToU64 (ctxAddr + 0x48#64) .full st.availMetaAreaBrk ∗
  mallocCtxArraysSep ctxAddr st ∗
  ptsToU64 (ctxAddr + 0x398#64) .full st.ctxBrk ∗
  brkOwn st.brkStart st.brkCur ∗
  ErrnoOwn ∗
  protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
  sepList (metaAreaSep st.secret) st.metaAreas ∗
  physMem physBudget ∗
  vaSlotsAt vg slotsBudget

private theorem allocMetaStateSep_eq_popFrame (vg : VaGranularity) (pl : LinkPlacement)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat) :
    allocMetaStateSepAt vg pl st physBudget slotsBudget =
      (ptsToU64 (pl.atomAddr malloc_contextAtomId + 0x10#64) .full (st.freeMetaRing.headD 0#64) ∗
        sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
        allocMetaPopFrameSep vg pl st physBudget slotsBudget) := by
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  unfold allocMetaStateSepAt allocMetaPopFrameSep
  rw [mallocCtxSep_eq_arrays, hmca]
  dsimp only
  sep_perm

private theorem allocMetaPopFrameSep_freeMetaRing (vg : VaGranularity) (pl : LinkPlacement)
    (st : Pure.MallocngState) (rest : List (BitVec 64)) (physBudget slotsBudget : Nat) :
    allocMetaPopFrameSep vg pl { st with freeMetaRing := rest } physBudget slotsBudget =
      allocMetaPopFrameSep vg pl st physBudget slotsBudget := by
  unfold allocMetaPopFrameSep
  dsimp only
  rw [mallocCtxArraysSep_congr _ (st := st) (st' := { st with freeMetaRing := rest })
    rfl rfl rfl rfl rfl rfl]

attribute [irreducible] allocMetaPopFrameSep

/-- Steps `__malloc_alloc_meta+0x28 .. 0x58` (and `0xdc .. 0xe0`) when `st.freeMetaRing = m :: rest`. -/
theorem allocMeta_pop_free {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs}
    {st : Pure.MallocngState}
    {physBudget slotsBudget : Nat}
    {fastOnly : Bool}
    {m : BitVec 64} {rest : List (BitVec 64)}
    (hpl : MallocngPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded malloc_alloc_metaAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 144 ≤ rb0.sp.toNat)
    (hf : AllocMetaFrame rb0 rb)
    (hx1 : rb.x1 = pl.atomAddr malloc_contextAtom.id)
    (hx19 : rb.x19 = m)
    (hinv : Pure.MallocngStateInv st)
    (hinit : st.initDone = 1)
    (hring : st.freeMetaRing = m :: rest)
    (hphys_cap : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg) :
    let sp' := rb0.sp - 0x50#64
    Reaches onExit (pl.atomAddr malloc_alloc_metaAtom.id + 0x28#64)
      (ctx ∗ regsOwn rb ∗
        ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsToUninit (sp' + 0x20#64) 48 ∗
        StackBelow sp' (144 - 80) ∗
        allocMetaStateSepAt vg pl st physBudget slotsBudget)
      (allocMetaRetPostAt vg pl rb0 st physBudget slotsBudget fastOnly) := by
  intro sp'
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  let st' : Pure.MallocngState := { st with freeMetaRing := rest }
  have hpost : AllocMetaPostPure st st' m := Pure.popFreeMeta_post hinv hinit hring
  have hstep_pop : AllocMetaStepOutcome fastOnly st st' physBudget slotsBudget physBudget slotsBudget := by
    left
    refine ⟨Or.inl (by rw [hring]; exact List.cons_ne_nil _ _), rfl, ?_, rfl, rfl⟩
    dsimp only [st']
    rw [hring, List.length_cons]
    omega
  have h10_al : (pl.atomAddr malloc_contextAtomId + 0x10#64).toNat % 8 = 0 := by
    rw [← hmca]; exact ctxAddr_off_align8 16 hpl.ctx_align hpl.ctx_bound (by decide) (by decide)
  have h10_bnd : (pl.atomAddr malloc_contextAtomId + 0x10#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [← hmca]; exact ctxAddr_off_bound 16 8 hpl.ctx_bound (by decide)
  have hx1' : rb.x1 = pl.atomAddr malloc_contextAtomId := by rw [← hmca]; exact hx1
  rcases freeMeta_mem_geom hinv (by rw [hring]; exact .head _) with ⟨_, hm_al, hm_b8, hm8_al, hm8_b8, _⟩
  let rb_eta := MachineRegs.mk
    rb.x0 rb.x1 rb.x2 rb.x3 rb.x4 rb.x5 rb.x6 rb.x7
    rb.x8 rb.x9 rb.x10 rb.x11 rb.x12 rb.x13 rb.x14 rb.x15
    rb.x16 rb.x17 rb.x18 rb.x19 rb.x20 rb.x21 rb.x22 rb.x23
    rb.x24 rb.x25 rb.x26 rb.x27 rb.x28 rb.x29 rb.x30
    rb.sp rb.pstate rb.fpsr
    (SimdRegs.mk
      rb.simd.v0 rb.simd.v1 rb.simd.v2 rb.simd.v3 rb.simd.v4 rb.simd.v5 rb.simd.v6 rb.simd.v7
      rb.simd.v8 rb.simd.v9 rb.simd.v10 rb.simd.v11 rb.simd.v12 rb.simd.v13 rb.simd.v14 rb.simd.v15
      rb.simd.v16 rb.simd.v17 rb.simd.v18 rb.simd.v19 rb.simd.v20 rb.simd.v21 rb.simd.v22 rb.simd.v23
      rb.simd.v24 rb.simd.v25 rb.simd.v26 rb.simd.v27 rb.simd.v28 rb.simd.v29 rb.simd.v30 rb.simd.v31)
  have hrb : rb = { rb_eta with x1 := pl.atomAddr malloc_contextAtomId, x19 := m } := by
    dsimp only [rb_eta]
    rw [← hx1', ← hx19, ← AtomSep.SimdRegs.eta_eq rb.simd]
  have hframe_eq : allocMetaPopFrameSep vg pl st' physBudget slotsBudget =
      allocMetaPopFrameSep vg pl st physBudget slotsBudget :=
    allocMetaPopFrameSep_freeMetaRing vg pl st rest physBudget slotsBudget
  have hnodup : (m :: rest).Nodup := by
    rcases hinv with ⟨_, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _,
      _, _, _, _, hfm_nd, _⟩
    rw [← hring]; exact hfm_nd
  rcases rest with _ | ⟨m1, tail⟩
  · rw [allocMetaStateSep_eq_popFrame, hring]
    dsimp only [List.headD, List.zipIdx, sepList, freeMetaNodeSep]
    rw [Pure.ringPrev_singleton, Pure.ringNext_singleton, hrb]
    sym_steps 5
    let rb_end := { rb_eta with x1 := pl.atomAddr malloc_contextAtomId, x19 := m, x0 := m,
                                pstate := subPState m m }
    have hf_end : AllocMetaFrame rb0 rb_end :=
      ⟨hf.sp_eq, hf.x21_eq, hf.x22_eq, hf.x23_eq, hf.x24_eq, hf.x25_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq,
        hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq, hf.d12_eq, hf.d13_eq, hf.d14_eq, hf.d15_eq⟩
    refine Reaches.mono_pre ?_
      (reaches_epilogue_from_u64pair (vg := vg) (st' := st') (v0 := m) (v1 := m)
        hcode hsp0 hsp_bound hf_end rfl hpost hphys_cap hstep_pop)
    rw [allocMetaStateSep_eq_popFrame, hframe_eq]
    dsimp only [sp', rb_end, rb_eta, st', List.headD, List.zipIdx, sepList]
    simp only [emp_sepConj]
    sep_perm
  · rcases tail with _ | ⟨m2, tail'⟩
    · have hm_ne_m1 : m ≠ m1 := fun h => by subst h; exact (List.nodup_cons.mp hnodup).1 (.head _)
      rcases freeMeta_mem_geom hinv (by rw [hring]; exact .tail _ (.head _)) with
        ⟨_, hm1_al, hm1_b8, hm1_8_al, hm1_8_b8, _⟩
      rw [allocMetaStateSep_eq_popFrame, hring]
      change Reaches onExit _ (ctx ∗ regsOwn rb ∗ _ ∗ _ ∗ _ ∗ _ ∗
        (ptsToU64 _ .full m ∗
          (freeMetaNodeSep [m, m1] (m, 0) ∗ freeMetaNodeSep [m, m1] (m1, 1) ∗ emp) ∗ _)) _
      unfold freeMetaNodeSep; dsimp only
      rw [Pure.ringPrev_pair_0, Pure.ringNext_pair_0, Pure.ringPrev_pair_1, Pure.ringNext_pair_1, hrb]
      sym_steps 2
      sym_branch heq
      · exact False.elim (hm_ne_m1 (LawfulBEq.eq_of_beq heq))
      · sym_steps 10
        let rb_end := { rb_eta with x1 := pl.atomAddr malloc_contextAtomId, x19 := m,
                                    x0 := m1, x2 := m1, pstate := subPState m m }
        have hf_end : AllocMetaFrame rb0 rb_end :=
          ⟨hf.sp_eq, hf.x21_eq, hf.x22_eq, hf.x23_eq, hf.x24_eq, hf.x25_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq,
            hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq, hf.d12_eq, hf.d13_eq, hf.d14_eq, hf.d15_eq⟩
        refine Reaches.mono_pre ?_
          (reaches_epilogue_from_u64pair (vg := vg) (st' := st') (v0 := m1) (v1 := m1)
            hcode hsp0 hsp_bound hf_end rfl hpost hphys_cap hstep_pop)
        rw [allocMetaStateSep_eq_popFrame, hframe_eq]
        dsimp only [sp', rb_end, rb_eta, st', List.headD, List.zipIdx, sepList, freeMetaNodeSep]
        rw [Pure.ringPrev_singleton, Pure.ringNext_singleton]
        simp only [sepConj_emp]
        sep_perm
    · rcases exists_append_singleton m2 tail' with ⟨mid, mLast, hsplit_tail⟩
      have hring3 : st.freeMetaRing = m :: m1 :: (mid ++ [mLast]) := by rw [hring, hsplit_tail]
      have hm_ne_m1 : m ≠ m1 := fun h => by subst h; exact (List.nodup_cons.mp hnodup).1 (.head _)
      rcases freeMeta_mem_geom hinv (by rw [hring3]; exact .tail _ (.head _)) with ⟨_, hm1_al, hm1_b8, _, _, _⟩
      rcases freeMeta_mem_geom hinv (by rw [hring3]; exact .tail _ (.tail _ (List.mem_append_right mid (.head _)))) with
        ⟨_, _, _, hmL_8_al, hmL_8_b8, _⟩
      rw [allocMetaStateSep_eq_popFrame, hring3, sepList_freeMeta_three_pre, hrb]
      dsimp only [List.headD]
      sym_steps 2
      sym_branch heq
      · exact False.elim (hm_ne_m1 (LawfulBEq.eq_of_beq heq))
      · sym_steps 10
        let rb_end := { rb_eta with x1 := pl.atomAddr malloc_contextAtomId, x19 := m,
                                    x0 := m1, x2 := mLast, pstate := subPState m m }
        have hf_end : AllocMetaFrame rb0 rb_end :=
          ⟨hf.sp_eq, hf.x21_eq, hf.x22_eq, hf.x23_eq, hf.x24_eq, hf.x25_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq,
            hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq, hf.d12_eq, hf.d13_eq, hf.d14_eq, hf.d15_eq⟩
        refine Reaches.mono_pre ?_
          (reaches_epilogue_from_u64pair (vg := vg) (st' := st') (v0 := mLast) (v1 := m1)
            hcode hsp0 hsp_bound hf_end rfl hpost hphys_cap hstep_pop)
        rw [allocMetaStateSep_eq_popFrame, hframe_eq]
        dsimp only [sp', rb_end, rb_eta, st']
        rw [hsplit_tail]
        dsimp only [List.headD]
        rw [← sepList_freeMeta_three_post m1 mid mLast]
        sep_perm

/-! ## 5. Fast-Only (`0`-Overhead) Top-Level `AbiCallOk` (`allocMetaFastSpec`) -/

private theorem stack80_split_fast (sp' : BitVec 64) :
    ptsToUninit sp' 80 =
      (ptsToUninit sp' 16 ∗
        ptsToUninit (sp' + 0x10#64) 16 ∗
        ptsToUninit (sp' + 0x20#64) 48) := by
  have h : (80 : Nat) = 16 + (16 + 48) := rfl
  rw [h, ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
  have a1 : (sp' + BitVec.ofNat 64 16) + BitVec.ofNat 64 16 = sp' + 0x20#64 := by
    rw [BitVec.add_assoc]; rfl
  change (ptsToUninit sp' 16 ∗
    ptsToUninit (sp' + 0x10#64) 16 ∗
    ptsToUninit ((sp' + BitVec.ofNat 64 16) + BitVec.ofNat 64 16) 48) = _
  rw [a1]

/-- Granularity-parameterized core (non-`mremap`, non-`realloc`) fast-only
    (`freeMetaRing ≠ [] ∨ 0 < availMetaCount`) `AbiCallOk` for `__malloc_alloc_meta`,
    requiring zero `physMem` and zero `vaSlots` reserve (`physBudget' = physBudget`,
    `slotsBudget' = slotsBudget`). -/
theorem malloc_alloc_meta_fast_core_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (hpl : MallocngPlacement pl) :
    AbiCallOk onExit (pl.atomAddr malloc_alloc_metaAtom.id)
      (MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocMetaFastSpecAt vg pl st physBudget slotsBudget) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [allocMetaFastSpecAt, allocMetaSpecAt]
  apply Reaches.dupl_pers
  have hpure :
      (MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ∗
        MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ∗
        regsOwn rb0 ∗
        StackBelow rb0.sp 144 ∗
        ⌜Pure.MallocngStateInv st ∧
          (st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
          4096 * st.metaAreas.length +
            (st.groups.map Pure.GroupDesc.physBytes).sum +
            physBudget ≤ maxHeapPhysInit vg⌝ ∗
        allocMetaStateSepAt vg pl st physBudget slotsBudget) ⊢
      ⌜Pure.MallocngStateInv st ∧
        (st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
        4096 * st.metaAreas.length +
          (st.groups.map Pure.GroupDesc.physBytes).sum +
          physBudget ≤ maxHeapPhysInit vg⌝ := by
    sep_frame
  apply Reaches.assert_pure hpure
  rintro ⟨hinv, hfast, hphys_cap⟩
  have hinit1 : st.initDone = 1 := by
    have hle1 : st.initDone ≤ 1 := hinv.1
    cases hi : st.initDone with
    | zero =>
      rcases hinv.2.2.2.2.2.2.2.2.1 hi with ⟨hr0, ha0, _⟩
      exfalso
      rcases hfast with hr | ha
      · exact hr hr0
      · omega
    | succ k => omega
  rw [stackBelow_split_bottom (Nat.le_refl 144)]
  apply Reaches.assert_pure (φ := 144 ≤ rb0.sp.toNat)
  · sep_frame
  · intro hsp144
    rw [← stackBelow_split_bottom (Nat.le_refl 144)]
    sym_stack_alloc 0x50
    let sp' := rb0.sp - 0x50#64
    have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
    have hsp_al : sp'.toNat % 16 = 0 := sp_sub80_aligned16 hsp0 (by omega)
    have hsp_lt : sp'.toNat + 80 ≤ 2 ^ 64 := by
      have hrb_lt := rb0.sp.isLt
      have hsp'_eq : sp'.toNat = rb0.sp.toNat - 80 := by
        dsimp only [sp']
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 80 ≤ rb0.sp.toNat; omega))]
        rfl
      omega
    have hsp_bnd16 : sp'.toNat + 16 ≤ 2 ^ 64 := by omega
    have hsp_lt16 : sp'.toNat + 16 < 2 ^ 64 := Nat.lt_of_lt_of_le (by omega) hsp_lt
    have h10_sp_al : (sp' + 0x10#64).toNat % 8 = 0 := by
      rw [BitVec.toNat_add]
      change (sp'.toNat + 16) % 2 ^ 64 % 8 = 0
      rw [Nat.mod_eq_of_lt hsp_lt16]
      omega
    have h10_sp_bnd : (sp' + 0x10#64).toNat + 16 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add]
      change (sp'.toNat + 16) % 2 ^ 64 + 16 ≤ 2 ^ 64
      rw [Nat.mod_eq_of_lt hsp_lt16]
      omega
    have h08_ctx_al : (pl.atomAddr malloc_contextAtomId + 0x08#64).toNat % 4 = 0 := by
      have h8 : (pl.atomAddr malloc_contextAtomId + 0x08#64).toNat % 8 = 0 := by
        rw [← hmca]; exact ctxAddr_off_align8 8 hpl.ctx_align hpl.ctx_bound (by decide) (by decide)
      omega
    have h08_ctx_bnd : (pl.atomAddr malloc_contextAtomId + 0x08#64).toNat + 4 ≤ 2 ^ 64 := by
      have hb : (pl.atomAddr malloc_contextAtomId + 0x08#64).toNat + 8 ≤ 2 ^ 64 := by
        rw [← hmca]; exact ctxAddr_off_bound 8 8 hpl.ctx_bound (by decide)
      omega
    have hcode :
        MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ⊢
          CodeAtomLoaded malloc_alloc_metaAtom pl := by
      unfold MallocngCoreCodeRodataCtx; sep_frame
    have hpre :
        (StackBelow (rb0.sp - 80#64) 64 ∗
          ptsToUninit (rb0.sp - 80#64) 80 ∗
          MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ∗
          MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ∗
          regsOwn rb0 ∗
          ⌜Pure.MallocngStateInv st ∧
            (st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
            4096 * st.metaAreas.length +
              (st.groups.map Pure.GroupDesc.physBytes).sum +
              physBudget ≤ maxHeapPhysInit vg⌝ ∗
          allocMetaStateSepAt vg pl st physBudget slotsBudget) ⊢
        (CodeAtomLoaded malloc_alloc_metaAtom pl ∗
          regsOwn rb0 ∗
          ptsToUninit (rb0.sp - 80#64) 80 ∗
          StackBelow (rb0.sp - 80#64) (144 - 80) ∗
          allocMetaStateSepAt vg pl st physBudget slotsBudget) := by
      refine Entails.trans
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hcode))) ?_
      sep_frame
    refine Reaches.mono_pre hpre ?_
    have hrb0 : rb0 = etaRegs rb0 := etaRegs_eq rb0
    rw [stack80_split_fast (rb0.sp - 80#64)]
    conv =>
      arg 3
      unfold allocMetaStateSepAt
      rw [mallocCtxSep_eq_arrays, hmca, hrb0]
      dsimp only [etaRegs]
    sym_steps 5
    rw [add_pageOf_lo12Of]
    sym_step
    sym_branch hcbz_init
    · rw [hinit1] at hcbz_init; simp at hcbz_init
    · -- At `0x1c`: dispatch to `allocMeta_pop_free` or `allocMeta_carve_avail`:
      have h10_al : (pl.atomAddr malloc_contextAtomId + 0x10#64).toNat % 8 = 0 := by
        rw [← hmca]; exact ctxAddr_off_align8 16 hpl.ctx_align hpl.ctx_bound (by decide) (by decide)
      have h10_bnd : (pl.atomAddr malloc_contextAtomId + 0x10#64).toNat + 8 ≤ 2 ^ 64 := by
        rw [← hmca]; exact ctxAddr_off_bound 16 8 hpl.ctx_bound (by decide)
      have h20_al : (pl.atomAddr malloc_contextAtomId + 0x20#64).toNat % 8 = 0 := by
        rw [← hmca]; exact ctxAddr_off_align8 32 hpl.ctx_align hpl.ctx_bound (by decide) (by decide)
      have h20_bnd : (pl.atomAddr malloc_contextAtomId + 0x20#64).toNat + 8 ≤ 2 ^ 64 := by
        rw [← hmca]; exact ctxAddr_off_bound 32 8 hpl.ctx_bound (by decide)
      have h18_split :
          ptsTo (pl.atomAddr malloc_contextAtomId + 0x18#64) .full
              (leBytes64 st.availMeta ++ leBytes64 (BitVec.ofNat 64 st.availMetaCount)) =
            (ptsToU64 (pl.atomAddr malloc_contextAtomId + 0x18#64) .full st.availMeta ∗
              ptsToU64 (pl.atomAddr malloc_contextAtomId + 0x20#64) .full
                (BitVec.ofNat 64 st.availMetaCount)) := by
        have hl : (leBytes64 st.availMeta).length = 8 := length_leBytes64 _
        have hl2 : (leBytes64 (BitVec.ofNat 64 st.availMetaCount)).length = 8 := length_leBytes64 _
        have happ := ptsTo_append (addr := pl.atomAddr malloc_contextAtomId + 0x18#64) (dq := .full)
          (bs1 := leBytes64 st.availMeta)
          (bs2 := leBytes64 (BitVec.ofNat 64 st.availMetaCount)) (by rw [hl, hl2]; decide)
        have hadd : (pl.atomAddr malloc_contextAtomId + 0x18#64) +
            BitVec.ofNat 64 (leBytes64 st.availMeta).length =
            pl.atomAddr malloc_contextAtomId + 0x20#64 := by
          rw [hl, BitVec.add_assoc]; rfl
        rw [happ, hadd]; rfl
      rw [h18_split]
      sym_step
      rw [add_pageOf_lo12Of]
      sym_step
      sym_branch hcbz19
      · have hring_nil : st.freeMetaRing = [] := by
          cases hr : st.freeMetaRing with
          | nil => rfl
          | cons m rest =>
            exfalso
            have hm_ne0 : m ≠ 0#64 :=
              (hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m (by rw [hr]; simp)).1
            rw [hr] at hcbz19
            exact hm_ne0 (by revert hcbz19; simp [List.headD])
        have havc_pos : 0 < st.availMetaCount := by
          rcases hfast with hr | ha
          · exact absurd hring_nil hr
          · exact ha
        sym_steps 1
        sym_branch hcbz_avc
        · exfalso
          have hle101 : st.availMetaCount ≤ 101 := hinv.2.2.1
          have havc0_bv : BitVec.ofNat 64 st.availMetaCount = 0#64 := by
            revert hcbz_avc; simp
          have htn : (BitVec.ofNat 64 st.availMetaCount).toNat = 0 := by
            rw [havc0_bv]; rfl
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htn
          omega
        · let rb_264 :=
            { etaRegs rb0 with sp := sp', x0 := BitVec.ofNat 64 st.availMetaCount,
                               x1 := pl.atomAddr malloc_contextAtomId,
                               x19 := 0#64, x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
                               x29 := sp' }
          have hf_264 : AllocMetaFrame rb0 rb_264 :=
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          refine Reaches.mono_pre ?_
            (allocMeta_carve_avail (vg := vg) (fastOnly := true)
              (ctx := CodeAtomLoaded malloc_alloc_metaAtom pl) (rb := rb_264)
              hpl Entails.rfl hsp0 hsp144 hf_264 (by rw [hmca]) (by rw [hmca]) rfl
              hinv hinit1 hring_nil havc_pos hphys_cap)
          unfold allocMetaStateSepAt
          rw [mallocCtxSep_eq_arrays, hmca, h18_split, hring_nil]
          dsimp only [rb_264, etaRegs, sp', List.headD]
          sep_perm
      · cases hr : st.freeMetaRing with
        | nil =>
          rw [hr] at hcbz19
          simp [List.headD] at hcbz19
        | cons m rest =>
          let rb_28 :=
            { etaRegs rb0 with sp := sp', x0 := BitVec.zeroExtend 64 (BitVec.ofNat 32 st.initDone),
                               x1 := pl.atomAddr malloc_contextAtomId,
                               x19 := m, x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
                               x29 := sp' }
          have hf_28 : AllocMetaFrame rb0 rb_28 :=
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          refine Reaches.mono_pre ?_
            (allocMeta_pop_free (vg := vg) (fastOnly := true)
              (ctx := CodeAtomLoaded malloc_alloc_metaAtom pl) (rb := rb_28)
              hpl Entails.rfl hsp0 hsp144 hf_28 (by rw [hmca]) rfl
              hinv hinit1 hr hphys_cap)
          unfold allocMetaStateSepAt
          rw [mallocCtxSep_eq_arrays, hmca, h18_split, hr]
          dsimp only [rb_28, etaRegs, sp', List.headD]
          sep_perm

/-- Granularity-parameterized fast-only (`freeMetaRing ≠ [] ∨ 0 < availMetaCount`) `AbiCallOk`
    for `__malloc_alloc_meta`, requiring zero `physMem` and zero `vaSlots` reserve
    (`physBudget' = physBudget`, `slotsBudget' = slotsBudget`). -/
theorem malloc_alloc_meta_fast_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deps : MallocngDepsIfaceAt vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (hpl : MallocngPlacement pl) :
    AbiCallOk onExit (pl.atomAddr malloc_alloc_metaAtom.id)
      (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocMetaFastSpecAt vg pl st physBudget slotsBudget) :=
  AbiCallOk.mono_ctx
    (MallocngCodeRodataCtx_to_core pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (malloc_alloc_meta_fast_core_atom_ok_at deps.toCore auxvPtr pairs randPtr rand16 secureByte
      st physBudget slotsBudget hpl)

/-- Granularity-parameterized core symbol-level fast-only `AbiCallOk` for `__malloc_alloc_meta`. -/
theorem malloc_alloc_meta_fast_core_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (hpl : MallocngPlacement pl) :
    AbiCallOk onExit (pl.symAddr "__malloc_alloc_meta")
      (MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocMetaFastSpecAt vg pl st physBudget slotsBudget) := by
  rw [hpl.sym_alloc_meta]
  exact malloc_alloc_meta_fast_core_atom_ok_at deps auxvPtr pairs randPtr rand16 secureByte
    st physBudget slotsBudget hpl

/-- Fast-only (`freeMetaRing ≠ [] ∨ 0 < availMetaCount`) `AbiCallOk` for `__malloc_alloc_meta`,
    requiring zero `physMem` and zero `vaSlots` reserve (`physBudget' = physBudget`,
    `slotsBudget' = slotsBudget`). -/
theorem malloc_alloc_meta_fast_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deps : MallocngDepsIface onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (hpl : MallocngPlacement pl) :
    AbiCallOk onExit (pl.atomAddr malloc_alloc_metaAtom.id)
      (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocMetaFastSpec pl st physBudget slotsBudget) := by
  simpa [allocMetaFastSpecAt, allocMetaFastSpec, allocMetaSpecAt_gib64] using
    malloc_alloc_meta_fast_atom_ok_at (vg := .gib64) deps.toAtGib64
      auxvPtr pairs randPtr rand16 secureByte st physBudget slotsBudget hpl

/-- Granularity-parameterized symbol-level fast-only `AbiCallOk` for `__malloc_alloc_meta`. -/
theorem malloc_alloc_meta_fast_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deps : MallocngDepsIfaceAt vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (hpl : MallocngPlacement pl) :
    AbiCallOk onExit (pl.symAddr "__malloc_alloc_meta")
      (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocMetaFastSpecAt vg pl st physBudget slotsBudget) := by
  rw [hpl.sym_alloc_meta]
  exact malloc_alloc_meta_fast_atom_ok_at deps auxvPtr pairs randPtr rand16 secureByte
    st physBudget slotsBudget hpl

/-- Symbol-level fast-only `AbiCallOk` for `__malloc_alloc_meta` (`0` `physMem`, `0` `vaSlots`). -/
theorem malloc_alloc_meta_fast_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deps : MallocngDepsIface onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (hpl : MallocngPlacement pl) :
    AbiCallOk onExit (pl.symAddr "__malloc_alloc_meta")
      (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocMetaFastSpec pl st physBudget slotsBudget) := by
  rw [hpl.sym_alloc_meta]
  exact malloc_alloc_meta_fast_atom_ok deps auxvPtr pairs randPtr rand16 secureByte
    st physBudget slotsBudget hpl

end VerifiedLibraries.Mallocng
end
