/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Generated.MallocngAtoms
public import VerifiedLibraries.Mallocng.Proofs.Pure.Constants
public import VerifiedLibraries.Mallocng.Proofs.Pure.SizeClass
public import VerifiedLibraries.Mallocng.Proofs.Pure.Enframe
public import VerifiedLibraries.Mallocng.Proofs.Pure.Model
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocMetaPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotMask
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotNewPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotTrimPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.GroupInsertPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.FreePure
public import VerifiedLibraries.Mallocng.Proofs.Pure.ReallocSlackPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.ReallocPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.OpenPoolPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.TablePool
public import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPool
public import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolBudget
public import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolStep
public import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolIds
public import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolSlab
public import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolPaid
public import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolInv
public import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolTransitions
public import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolLiveInv
public import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolLiveTransitions
public import VerifiedLibraries.Mallocng.Proofs.Deps
public import VerifiedLibraries.Mallocng.Proofs.Inv
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.Mallocng.Proofs.HeapP
public import VerifiedLibraries.Mallocng.Proofs.AllocMeta
public import VerifiedLibraries.Mallocng.Proofs.AllocSlot
public import VerifiedLibraries.Mallocng.Proofs.Malloc
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFree
public import VerifiedLibraries.Mallocng.Proofs.Free
public import VerifiedLibraries.Mallocng.Proofs.Realloc
public import VerifiedLibraries.Mallocng.Proofs.Allzerop
public import VerifiedLibraries.Mallocng.Proofs.CallocClear
public import VerifiedLibraries.Mallocng.Proofs.Calloc
public import VerifiedLibraries.Mallocng.Proofs.CallocMmap
public import VerifiedLibraries.Mallocng.Proofs.AlignedAllocBase
public import VerifiedLibraries.Mallocng.Proofs.AlignedAlloc
public import VerifiedLibraries.Mallocng.Proofs.TablePoolBase
public import VerifiedLibraries.Mallocng.Proofs.TablePoolStep
public import VerifiedLibraries.Mallocng.Proofs.TablePool
public import VerifiedLibraries.Mallocng.Proofs.SlabPoolBase
public import VerifiedLibraries.Mallocng.Proofs.SlabPoolAlloc
public import VerifiedLibraries.Mallocng.Proofs.SlabPoolRealloc
public import VerifiedLibraries.Mallocng.Proofs.SlabPoolLive
public import VerifiedLibraries.Mallocng.Proofs.SlabPoolIface

/-!
# Verified `musl` `mallocng` Allocator Umbrella (`VerifiedLibraries.Mallocng`)

- **Layer / Role**: Reusable verified `musl` `mallocng` heap allocator (`malloc`,
  `__libc_malloc_impl`, `realloc`, `__libc_realloc`, `free`, `__libc_free`) for static
  `aarch64-unknown-linux-musl` binaries.
- **Purpose**:
  1. Re-exports carved `MallocngAtoms`, pure size-class/group/budget models (`Pure.*`), spatial
     invariants (`Inv`), and existential `MallocngIface` + multi-block live-allocation accounting
     (`Iface`).
  2. Verifies `@[fn_spec]` registry completeness across all 24 `Mallocng` `CodeAtom`s via
     `#check_fn_specs`.
  3. Provides closed `P → Q → R` `realloc` contracts (`libc_realloc_grow_req_pqr_closed_sym_ok_at`,
     `realloc_grow_req_pqr_closed_sym_ok_at`, `libc_realloc_grow_slot_pqr_closed_sym_ok_at`,
     `realloc_grow_slot_pqr_closed_sym_ok_at`, `libc_realloc_grow_pqr_closed_sym_ok_at`,
     `realloc_grow_pqr_closed_sym_ok_at`) and turnkey `mkMallocngIface` (`.gib64`) and
     `mkMallocngIfaceGib2` (`.gib2`, up to `VaGranularity.gib2.slotBytes = 2 GiB`) constructors for
     binary linking proofs.
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

-- Verify `@[fn_spec]` coverage across all 31 `Mallocng` code atoms.
-- Ignored external `MuslRust` libc leaf targets (supplied via `MuslAllocDepsIface`):
--   `"___errno_location"`, `"__lock"`, `"__unlock"`, `"memcpy"`, `"memset"`,
--   `"__mmap"`, `"mprotect"`, `"__mremap"`, `"munmap"`.
#check_fn_specs [
  mallocng_free_wrap_text_s0Atom,
  freeAtom,
  mallocng_lite_malloc_text_s0Atom,
  libc_malloc_implAtom,
  libc_mallocAtom,
  mallocAtom,
  mallocng_donate_text_s0Atom,
  malloc_donateAtom,
  mallocng_free_text_s0Atom,
  nontrivial_freeAtom,
  libc_freeAtom,
  mallocng_malloc_text_s0Atom,
  malloc_atforkAtom,
  malloc_alloc_metaAtom,
  alloc_slotAtom,
  mallocng_malloc_libc_malloc_implAtom,
  malloc_allzeropAtom,
  mallocng_usable_size_text_s0Atom,
  malloc_usable_sizeAtom,
  mallocng_realloc_text_s0Atom,
  libc_reallocAtom,
  mallocng_realloc_wrap_text_s0Atom,
  reallocAtom,
  mallocng_replaced_text_s0Atom,
  mallocng_calloc_text_s0Atom,
  mallocng_calloc_malloc_allzeropAtom,
  callocAtom,
  mallocng_aligned_alloc_text_s0Atom,
  aligned_allocAtom,
  mallocng_posix_memalign_text_s0Atom,
  posix_memalignAtom
] ignoring [
  "___errno_location",
  "__lock",
  "__unlock",
  "memcpy",
  "memset",
  "__mmap",
  "mprotect",
  "__mremap",
  "munmap"
]

/-! ## Closed `P → Q → R` `realloc` Contracts (`h_malloc` & `h_free` Discharged) -/

/-- Lifts any `AbiCallOk` contract on `__libc_realloc` across `reallocAtom` (`0x0: b __libc_realloc`). -/
theorem realloc_wrap_sym_ok {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {spec : AbiSpec} (hpl : MallocngPlacement pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded reallocAtom pl)
    (hok : AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx spec) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx spec := by
  rw [hpl.sym_realloc]; apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  rw [show pl.atomAddr reallocAtom.id = pl.atomAddr reallocAtom.id + BitVec.ofNat 64 0 by simp]
  have hcs0 : CalleeSavedPreserved rb0 rb0 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine Reaches.mono_pre
    (show (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp spec.stackNeed ∗ spec.pre rb0) ⊢
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp spec.stackNeed ∗ spec.pre rb0 ∗ emp) by sep_frame) ?_
  refine step_atom_tail_jump26_conseq (atom := reallocAtom) (pl := pl) (off := 0x0)
    (rb0 := rb0) (rb := rb0) (cap := spec.stackNeed) (spec := spec) (R := emp)
    hcode_wrap rfl rfl rfl rfl (by decide) (by decide) rfl hcs0 hsp0 (Nat.le_refl _)
    (by simp [LinkPlacement.callTarget, hpl.ven_realloc, LinkPlacement.targetBase]; exact hok)
    fun rb' _hcs' => by sep_frame

private theorem maxMmapSlotReqAt_of_mmapAllocPageBytes {vg : VaGranularity} {req : Nat}
    (hmax : req ≤ Pure.MAX_MALLOC_REQ)
    (hsl : Pure.mmapAllocPageBytes req 4080 ≤ vg.maxLargeVmaBytes) :
    req ≤ maxMmapSlotReqAt vg := by
  have hge := Pure.mmapAllocPageBytes_ge req 4080
  cases vg with
  | gib64 => exact hmax
  | gib2 =>
    have hs : VaGranularity.gib2.maxLargeVmaBytes = 2 ^ 31 := rfl
    have hm : maxMmapSlotReqAt .gib2 = 2 ^ 31 - 4096 := rfl
    omega
  | gib1 =>
    have hs : VaGranularity.gib1.maxLargeVmaBytes = 2 ^ 30 + 2 ^ 17 := rfl
    have hm : maxMmapSlotReqAt .gib1 = 2 ^ 30 + 2 ^ 17 - 4096 := rfl
    omega
  | mib512 =>
    have hs : VaGranularity.mib512.maxLargeVmaBytes = 2 ^ 29 := rfl
    have hm : maxMmapSlotReqAt .mib512 = 2 ^ 29 - 4096 := rfl
    omega
  | mib256 =>
    have hs : VaGranularity.mib256.maxLargeVmaBytes = 2 ^ 28 + 2 ^ 17 := rfl
    have hm : maxMmapSlotReqAt .mib256 = 2 ^ 28 + 2 ^ 17 - 4096 := rfl
    omega
  | mib64 =>
    have hs : VaGranularity.mib64.maxLargeVmaBytes = 2 ^ 28 + 2 ^ 17 := rfl
    have hm : maxMmapSlotReqAt .mib64 = 2 ^ 28 + 2 ^ 17 - 4096 := rfl
    omega

/-- Closed fixed-`newReq` `__libc_realloc(ptr, newReq)` contract stepping `P → Q → R` at any `vg`
    (`h_malloc` and `h_free` instantiated directly from `Malloc.lean` and `Free.lean`). -/
theorem libc_realloc_grow_req_pqr_closed_sym_ok_at {vg : VaGranularity}
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {P Q R : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hR_mono : R.ShiftMono)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq newReq physAvail slotsAvail : Nat)
    (hPQ_slot : ∀ (st st'' : Pure.MallocngState) (pe se physRem slotsRem : Nat),
      1 ≤ newReq → newReq < Pure.MMAP_THRESHOLD →
      Pure.mallocPhysCost newReq ≤ physAvail → Pure.mallocSlotsCost newReq ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      SlottedOpenStepAt vg false newReq (physAvail + pe) (slotsAvail + se) st st'' physRem slotsRem →
      Q st'' (physAvail - Pure.mallocPhysCost newReq) (physRem - (physAvail - Pure.mallocPhysCost newReq))
        (slotsAvail - Pure.mallocSlotsCost newReq) (slotsRem - (slotsAvail - Pure.mallocSlotsCost newReq)))
    (hPQ_mmap : ∀ (st st' : Pure.MallocngState) (newG : Pure.GroupDesc) (pe se physRem slotsRem : Nat),
      Pure.MMAP_THRESHOLD ≤ newReq → newReq ≤ Pure.MAX_MALLOC_REQ →
      Pure.mallocPhysCost newReq ≤ physAvail → Pure.mallocSlotsCost newReq ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      Mmap63OpenStepAt vg false newReq (physAvail + pe) (slotsAvail + se) st st' newG physRem slotsRem →
      Q st' (physAvail - Pure.mallocPhysCost newReq) (physRem - (physAvail - Pure.mallocPhysCost newReq))
        (slotsAvail - Pure.mallocSlotsCost newReq) (slotsRem - (slotsAvail - Pure.mallocSlotsCost newReq)))
    (hQR_free : ∀ (st st2 : Pure.MallocngState) (pe se gPos idx allocId off unmapPages : Nat)
      (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        (physAvail - Pure.mallocPhysCost newReq) + pe ≤ maxHeapPhysInit vg →
      Q st (physAvail - Pure.mallocPhysCost newReq) pe (slotsAvail - Pure.mallocSlotsCost newReq) se →
      (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off →
      ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off) →
      FreeBlockOpenPost st gPos idx allocId oldReq off st2 unmapPages →
      R st2 (physAvail - Pure.mallocPhysCost newReq + Pure.freePhysRefund oldReq)
        (pe + (unmapPages * 4096 - Pure.freePhysRefund oldReq))
        (slotsAvail - Pure.mallocSlotsCost newReq)
        (se + (if 0 < unmapPages then vmaTokenSlotCost vg (unmapPages * 4096) else 0)))
    (hPR_inplace : ReallocInplaceReqStepAt vg P R ptr oldReq newReq physAvail slotsAvail)
    (hPR_mremap : ReallocMremapReqStepAt vg P R ptr oldReq newReq physAvail slotsAvail)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe se : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega)
    (hva_guard : ∀ (st : Pure.MallocngState) (pe se : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      largeVaReserveGuardAt vg (Pure.mmapAllocPageBytes newReq 4080) (slotsAvail + se) := by
        intros
        simp only [largeVaReserveGuardAt_gib64, largeVaReserveGuardAt_gib2,
          largeVaReserveGuardAt_gib1, largeVaReserveGuardAt_mib512,
          largeVaReserveGuardAt_mib256, largeVaReserveGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocGrowReqStepSpecAt vg (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg R γ pl)
        (MallocngBlock γ) ptr bs oldReq newReq physAvail slotsAvail 4960) := by
  have hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hdeps_ctx : ctx ⊢ deps.Ctx :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] :=
    Entails.trans (Entails.trans hctx (by unfold MallocngCodeRodataCtx MallocngLibcAuxvCtx; sep_frame))
      need_locks_zero_of_libcCtx
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  refine Reaches.assert_pure
    (φ := newReq ≤ Pure.MAX_MALLOC_REQ ∧ Pure.mmapAllocPageBytes newReq 4080 ≤ vg.maxLargeVmaBytes)
    (by dsimp only [reallocGrowReqStepSpecAt]; sep_frame) fun ⟨hmax_r, hsl_r⟩ => ?_
  exact libc_realloc_grow_req_pqr_sym_ok_at hpl deps hR_mono hcode_lr hsc_ro hdeb_ro hdeps_ctx
    ptr bs oldReq newReq physAvail slotsAvail
    (libc_malloc_impl_req_pq_sym_ok_at hpl deps hctx newReq physAvail slotsAvail hPQ_slot hPQ_mmap
      (fun _ _ _ _ _ _ _ _ _ => maxMmapSlotReqAt_of_mmapAllocPageBytes hmax_r hsl_r)
      hmeta_guard
      (fun _ _ _ _ st pe se hinv hcap hP =>
        largeVaReserveGuardAt_mono (hva_guard st pe se hinv hcap hP)
          (by unfold Pure.mmapAllocPageBytes Arm64.Process.pageAlignUp Arm64.Obj.pageSize
                Arm64.pageAlignUp PAGE_SIZE; omega)
          (Nat.le_refl _)))
    (libc_free_block_pq_sym_ok_at hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx
      ptr oldReq (physAvail - Pure.mallocPhysCost newReq) (slotsAvail - Pure.mallocSlotsCost newReq) hQR_free)
    hPR_inplace hPR_mremap hva_guard rb0 4960 hsp0 (Nat.le_refl _)

/-- Closed fixed-`newReq` `realloc(ptr, newReq)` contract stepping `P → Q → R` at any `vg`. -/
theorem realloc_grow_req_pqr_closed_sym_ok_at {vg : VaGranularity}
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {P Q R : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hR_mono : R.ShiftMono)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq newReq physAvail slotsAvail : Nat)
    (hPQ_slot : ∀ (st st'' : Pure.MallocngState) (pe se physRem slotsRem : Nat),
      1 ≤ newReq → newReq < Pure.MMAP_THRESHOLD →
      Pure.mallocPhysCost newReq ≤ physAvail → Pure.mallocSlotsCost newReq ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      SlottedOpenStepAt vg false newReq (physAvail + pe) (slotsAvail + se) st st'' physRem slotsRem →
      Q st'' (physAvail - Pure.mallocPhysCost newReq) (physRem - (physAvail - Pure.mallocPhysCost newReq))
        (slotsAvail - Pure.mallocSlotsCost newReq) (slotsRem - (slotsAvail - Pure.mallocSlotsCost newReq)))
    (hPQ_mmap : ∀ (st st' : Pure.MallocngState) (newG : Pure.GroupDesc) (pe se physRem slotsRem : Nat),
      Pure.MMAP_THRESHOLD ≤ newReq → newReq ≤ Pure.MAX_MALLOC_REQ →
      Pure.mallocPhysCost newReq ≤ physAvail → Pure.mallocSlotsCost newReq ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      Mmap63OpenStepAt vg false newReq (physAvail + pe) (slotsAvail + se) st st' newG physRem slotsRem →
      Q st' (physAvail - Pure.mallocPhysCost newReq) (physRem - (physAvail - Pure.mallocPhysCost newReq))
        (slotsAvail - Pure.mallocSlotsCost newReq) (slotsRem - (slotsAvail - Pure.mallocSlotsCost newReq)))
    (hQR_free : ∀ (st st2 : Pure.MallocngState) (pe se gPos idx allocId off unmapPages : Nat)
      (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        (physAvail - Pure.mallocPhysCost newReq) + pe ≤ maxHeapPhysInit vg →
      Q st (physAvail - Pure.mallocPhysCost newReq) pe (slotsAvail - Pure.mallocSlotsCost newReq) se →
      (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off →
      ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off) →
      FreeBlockOpenPost st gPos idx allocId oldReq off st2 unmapPages →
      R st2 (physAvail - Pure.mallocPhysCost newReq + Pure.freePhysRefund oldReq)
        (pe + (unmapPages * 4096 - Pure.freePhysRefund oldReq))
        (slotsAvail - Pure.mallocSlotsCost newReq)
        (se + (if 0 < unmapPages then vmaTokenSlotCost vg (unmapPages * 4096) else 0)))
    (hPR_inplace : ReallocInplaceReqStepAt vg P R ptr oldReq newReq physAvail slotsAvail)
    (hPR_mremap : ReallocMremapReqStepAt vg P R ptr oldReq newReq physAvail slotsAvail)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe se : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega)
    (hva_guard : ∀ (st : Pure.MallocngState) (pe se : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      largeVaReserveGuardAt vg (Pure.mmapAllocPageBytes newReq 4080) (slotsAvail + se) := by
        intros
        simp only [largeVaReserveGuardAt_gib64, largeVaReserveGuardAt_gib2,
          largeVaReserveGuardAt_gib1, largeVaReserveGuardAt_mib512,
          largeVaReserveGuardAt_mib256, largeVaReserveGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocGrowReqStepSpecAt vg (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg R γ pl)
        (MallocngBlock γ) ptr bs oldReq newReq physAvail slotsAvail 4960) :=
  realloc_wrap_sym_ok hpl (Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame))
    (libc_realloc_grow_req_pqr_closed_sym_ok_at hpl deps hR_mono hctx ptr bs oldReq newReq
      physAvail slotsAvail hPQ_slot hPQ_mmap hQR_free hPR_inplace hPR_mremap hmeta_guard hva_guard)

/-- Closed universal-`newReq` slot-gated `__libc_realloc(ptr, newReq)` stepping `P → Q → R`. -/
theorem libc_realloc_grow_slot_pqr_closed_sym_ok_at {vg : VaGranularity}
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {P Q R : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hR_mono : R.ShiftMono)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat)
    (hPQ_slot : ∀ (pa sa : Nat) (st st'' : Pure.MallocngState) (pe se req physRem slotsRem : Nat),
      1 ≤ req → req < Pure.MMAP_THRESHOLD →
      Pure.mallocPhysCost req ≤ pa → Pure.mallocSlotsCost req ≤ sa →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pa + pe ≤ maxHeapPhysInit vg →
      P st pa pe sa se →
      SlottedOpenStepAt vg false req (pa + pe) (sa + se) st st'' physRem slotsRem →
      Q st'' (pa - Pure.mallocPhysCost req) (physRem - (pa - Pure.mallocPhysCost req))
        (sa - Pure.mallocSlotsCost req) (slotsRem - (sa - Pure.mallocSlotsCost req)))
    (hPQ_mmap : ∀ (pa sa : Nat) (st st' : Pure.MallocngState) (newG : Pure.GroupDesc) (pe se req physRem slotsRem : Nat),
      Pure.MMAP_THRESHOLD ≤ req → req ≤ Pure.MAX_MALLOC_REQ →
      Pure.mallocPhysCost req ≤ pa → Pure.mallocSlotsCost req ≤ sa →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pa + pe ≤ maxHeapPhysInit vg →
      P st pa pe sa se →
      Mmap63OpenStepAt vg false req (pa + pe) (sa + se) st st' newG physRem slotsRem →
      Q st' (pa - Pure.mallocPhysCost req) (physRem - (pa - Pure.mallocPhysCost req))
        (sa - Pure.mallocSlotsCost req) (slotsRem - (sa - Pure.mallocSlotsCost req)))
    (hQR_free : ∀ (p : BitVec 64) (r pa sa : Nat) (st st2 : Pure.MallocngState)
      (pe se gPos idx allocId off unmapPages : Nat)
      (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pa + pe ≤ maxHeapPhysInit vg →
      Q st pa pe sa se →
      (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId r off →
      p = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off) →
      FreeBlockOpenPost st gPos idx allocId r off st2 unmapPages →
      R st2 (pa + Pure.freePhysRefund r) (pe + (unmapPages * 4096 - Pure.freePhysRefund r))
        sa (se + (if 0 < unmapPages then vmaTokenSlotCost vg (unmapPages * 4096) else 0)))
    (hPR_inplace : ReallocInplaceStepAt vg P R oldReq physAvail slotsAvail)
    (hPR_mremap : ReallocMremapStepAt vg P R oldReq physAvail slotsAvail)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe se : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega)
    (hva_guard : ∀ (newReq : Nat) (st : Pure.MallocngState) (pe se : Nat),
      1 ≤ newReq → newReq ≤ Pure.MAX_MALLOC_REQ →
      Pure.mmapAllocPageBytes newReq 4080 ≤ vg.maxLargeVmaBytes →
      Pure.reallocPhysCost newReq ≤ physAvail → Pure.reallocSlotsCost newReq ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      largeVaReserveGuardAt vg (Pure.mmapAllocPageBytes newReq 4080) (slotsAvail + se) := by
        intros
        simp only [largeVaReserveGuardAt_gib64, largeVaReserveGuardAt_gib2,
          largeVaReserveGuardAt_gib1, largeVaReserveGuardAt_mib512,
          largeVaReserveGuardAt_mib256, largeVaReserveGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocGrowSlotStepSpecAt vg (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg R γ pl)
        (MallocngBlock γ) ptr bs oldReq physAvail slotsAvail 4960) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [reallocGrowSlotStepSpecAt]
  apply Reaches.assert_pure
    (φ := 1 ≤ rb0.x1.toNat ∧ rb0.x1.toNat ≤ Pure.MAX_MALLOC_REQ ∧
      Pure.mmapAllocPageBytes rb0.x1.toNat 4080 ≤ vg.maxLargeVmaBytes ∧
      Pure.reallocPhysCost rb0.x1.toNat ≤ physAvail ∧ Pure.reallocSlotsCost rb0.x1.toNat ≤ slotsAvail)
    (by sep_frame)
  rintro ⟨h1_s, hmax_s, hslot_s, hp_s, hs_s⟩
  have hok := libc_realloc_grow_req_pqr_closed_sym_ok_at (vg := vg) (P := P) (Q := Q) (R := R) (γ := γ)
    hpl deps hR_mono hctx ptr bs oldReq rb0.x1.toNat physAvail slotsAvail
    (fun st st'' pe se physRem slotsRem => hPQ_slot physAvail slotsAvail st st'' pe se rb0.x1.toNat physRem slotsRem)
    (fun st st' newG pe se physRem slotsRem => hPQ_mmap physAvail slotsAvail st st' newG pe se rb0.x1.toNat physRem slotsRem)
    (hQR_free ptr oldReq (physAvail - Pure.mallocPhysCost rb0.x1.toNat)
      (slotsAvail - Pure.mallocSlotsCost rb0.x1.toNat))
    (fun st pe se aid _ gPos idx off hgPos hidx hinv hcap hP _ _ _ _ hsl hsc hle hf ht hp hs =>
      hPR_inplace st pe se aid rb0.x1.toNat gPos idx off hgPos hidx hinv hcap hP hsl hsc hle hf ht hp hs)
    (fun st pe se aid _ gPos off hgPos hidx0 nb np hinv hcap hP _ _ _ _ hsl0 hsc hmp hnp hle hthr hhi _ hp hs hmin hal hva =>
      hPR_mremap st pe se aid rb0.x1.toNat gPos off hgPos hidx0 nb np hinv hcap hP hsl0 hsc hmp hnp hle hthr hhi hp hs hmin hal hva)
    hmeta_guard
    (fun st pe se hinv hcap hP => hva_guard rb0.x1.toNat st pe se h1_s hmax_s hslot_s hp_s hs_s hinv hcap hP)
    rb0 4960 hsp0 (Nat.le_refl _)
  refine Reaches.mono_pre ?_ hok
  dsimp only [reallocGrowReqStepSpecAt]
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (pure_sepConj_elim_left fun ⟨h0, hne, hl, hg, h1, hm, hsl, hp, hs⟩ =>
      pure_sepConj_intro_left ⟨h0, rfl, hne, hl, hg, h1, hm, hsl, hp, hs⟩ Entails.rfl)))

/-- Closed universal-`newReq` slot-gated `realloc(ptr, newReq)` stepping `P → Q → R`. -/
theorem realloc_grow_slot_pqr_closed_sym_ok_at {vg : VaGranularity}
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {P Q R : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hR_mono : R.ShiftMono)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat)
    (hPQ_slot : ∀ (pa sa : Nat) (st st'' : Pure.MallocngState) (pe se req physRem slotsRem : Nat),
      1 ≤ req → req < Pure.MMAP_THRESHOLD →
      Pure.mallocPhysCost req ≤ pa → Pure.mallocSlotsCost req ≤ sa →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pa + pe ≤ maxHeapPhysInit vg →
      P st pa pe sa se →
      SlottedOpenStepAt vg false req (pa + pe) (sa + se) st st'' physRem slotsRem →
      Q st'' (pa - Pure.mallocPhysCost req) (physRem - (pa - Pure.mallocPhysCost req))
        (sa - Pure.mallocSlotsCost req) (slotsRem - (sa - Pure.mallocSlotsCost req)))
    (hPQ_mmap : ∀ (pa sa : Nat) (st st' : Pure.MallocngState) (newG : Pure.GroupDesc) (pe se req physRem slotsRem : Nat),
      Pure.MMAP_THRESHOLD ≤ req → req ≤ Pure.MAX_MALLOC_REQ →
      Pure.mallocPhysCost req ≤ pa → Pure.mallocSlotsCost req ≤ sa →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pa + pe ≤ maxHeapPhysInit vg →
      P st pa pe sa se →
      Mmap63OpenStepAt vg false req (pa + pe) (sa + se) st st' newG physRem slotsRem →
      Q st' (pa - Pure.mallocPhysCost req) (physRem - (pa - Pure.mallocPhysCost req))
        (sa - Pure.mallocSlotsCost req) (slotsRem - (sa - Pure.mallocSlotsCost req)))
    (hQR_free : ∀ (p : BitVec 64) (r pa sa : Nat) (st st2 : Pure.MallocngState)
      (pe se gPos idx allocId off unmapPages : Nat)
      (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pa + pe ≤ maxHeapPhysInit vg →
      Q st pa pe sa se →
      (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId r off →
      p = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off) →
      FreeBlockOpenPost st gPos idx allocId r off st2 unmapPages →
      R st2 (pa + Pure.freePhysRefund r) (pe + (unmapPages * 4096 - Pure.freePhysRefund r))
        sa (se + (if 0 < unmapPages then vmaTokenSlotCost vg (unmapPages * 4096) else 0)))
    (hPR_inplace : ReallocInplaceStepAt vg P R oldReq physAvail slotsAvail)
    (hPR_mremap : ReallocMremapStepAt vg P R oldReq physAvail slotsAvail)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe se : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega)
    (hva_guard : ∀ (newReq : Nat) (st : Pure.MallocngState) (pe se : Nat),
      1 ≤ newReq → newReq ≤ Pure.MAX_MALLOC_REQ →
      Pure.mmapAllocPageBytes newReq 4080 ≤ vg.maxLargeVmaBytes →
      Pure.reallocPhysCost newReq ≤ physAvail → Pure.reallocSlotsCost newReq ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      largeVaReserveGuardAt vg (Pure.mmapAllocPageBytes newReq 4080) (slotsAvail + se) := by
        intros
        simp only [largeVaReserveGuardAt_gib64, largeVaReserveGuardAt_gib2,
          largeVaReserveGuardAt_gib1, largeVaReserveGuardAt_mib512,
          largeVaReserveGuardAt_mib256, largeVaReserveGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocGrowSlotStepSpecAt vg (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg R γ pl)
        (MallocngBlock γ) ptr bs oldReq physAvail slotsAvail 4960) :=
  realloc_wrap_sym_ok hpl (Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame))
    (libc_realloc_grow_slot_pqr_closed_sym_ok_at hpl deps hR_mono hctx ptr bs oldReq
      physAvail slotsAvail hPQ_slot hPQ_mmap hQR_free hPR_inplace hPR_mremap hmeta_guard hva_guard)

/-! ## Turnkey `.gib64` `mkMallocngIface` Constructor -/

private theorem mngCtx_wrap_r (pl : LinkPlacement) (dCtx : SepProp)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) :
    MallocngCodeRodataCtx pl dCtx auxvPtr pairs randPtr rand16 secureByte ⊢
      CodeAtomLoaded reallocAtom pl := by
  unfold MallocngCodeRodataCtx; sep_frame

private theorem mngCtx_lr (pl : LinkPlacement) (dCtx : SepProp)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) :
    MallocngCodeRodataCtx pl dCtx auxvPtr pairs randPtr rand16 secureByte ⊢
      CodeAtomLoaded libc_reallocAtom pl := by
  unfold MallocngCodeRodataCtx; sep_frame

private theorem mngCtx_wrap_f (pl : LinkPlacement) (dCtx : SepProp)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) :
    MallocngCodeRodataCtx pl dCtx auxvPtr pairs randPtr rand16 secureByte ⊢
      CodeAtomLoaded freeAtom pl := by
  unfold MallocngCodeRodataCtx; sep_frame

private theorem mngCtx_lf (pl : LinkPlacement) (dCtx : SepProp)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) :
    MallocngCodeRodataCtx pl dCtx auxvPtr pairs randPtr rand16 secureByte ⊢
      CodeAtomLoaded libc_freeAtom pl := by
  unfold MallocngCodeRodataCtx; sep_frame

private theorem mngCtx_nf (pl : LinkPlacement) (dCtx : SepProp)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) :
    MallocngCodeRodataCtx pl dCtx auxvPtr pairs randPtr rand16 secureByte ⊢
      CodeAtomLoaded nontrivial_freeAtom pl := by
  unfold MallocngCodeRodataCtx; sep_frame

private theorem mngCtx_sc_ro (pl : LinkPlacement) (dCtx : SepProp)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) :
    MallocngCodeRodataCtx pl dCtx auxvPtr pairs randPtr rand16 secureByte ⊢
      RODataAtomLoaded malloc_size_classesAtom pl := by
  unfold MallocngCodeRodataCtx; sep_frame

private theorem mngCtx_deb_ro (pl : LinkPlacement) (dCtx : SepProp)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) :
    MallocngCodeRodataCtx pl dCtx auxvPtr pairs randPtr rand16 secureByte ⊢
      RODataAtomLoaded debruijn32_5048Atom pl := by
  unfold MallocngCodeRodataCtx; sep_frame

private theorem mngCtx_deps (pl : LinkPlacement) (dCtx : SepProp) [SepPersistent dCtx]
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) :
    MallocngCodeRodataCtx pl dCtx auxvPtr pairs randPtr rand16 secureByte ⊢ dCtx := by
  unfold MallocngCodeRodataCtx; sep_frame

private theorem mngCtx_nl0 (pl : LinkPlacement) (dCtx : SepProp)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) :
    MallocngCodeRodataCtx pl dCtx auxvPtr pairs randPtr rand16 secureByte ⊢
      ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] :=
  Entails.trans
    (show MallocngCodeRodataCtx pl dCtx auxvPtr pairs randPtr rand16 secureByte ⊢
        LibcPostInitCtx (pl.symAddr "__libc") auxvPtr secureByte by
      unfold MallocngCodeRodataCtx MallocngLibcAuxvCtx; sep_frame)
    need_locks_zero_of_libcCtx

/-- Construct an existential `.gib64` `MallocngIface onExit pl` backed by ghost allocation table `γ`
    and `MuslAllocVmaDepsIface` leaf contracts (`muslDeps`). -/
def mkMallocngIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (muslDeps : MuslAllocVmaDepsIface onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8) (γ : GName) : MallocngIface onExit pl :=
  { Ctx := MallocngCodeRodataCtx pl (MallocngDepsIface.ofMuslAllocDeps muslDeps).Ctx
      auxvPtr pairs randPtr rand16 secureByte
    Heap := MallocngHeap γ pl
    HeapCore := MallocngHeapCore γ pl
    Block := MallocngBlock γ
    heap_eq_errno_sep := MallocngHeap_eq_errno_sep γ pl
    Heap_mono := MallocngHeap_mono
    HeapCore_mono := MallocngHeapCore_mono
    mallocStackNeed := 4880
    reallocStackNeed := 4960
    freeStackNeed := 1680
    mallocStackNeed_le := by decide
    reallocStackNeed_le := by decide
    freeStackNeed_le := by decide
    malloc_ok := by
      exact fun pa sa =>
        malloc_sym_ok hpl (MallocngDepsIface.ofMuslAllocDeps muslDeps) Entails.rfl pa sa
    libc_malloc_impl_ok := by
      exact fun pa sa =>
        libc_malloc_impl_sym_ok hpl (MallocngDepsIface.ofMuslAllocDeps muslDeps) Entails.rfl pa sa
    realloc_null_ok := by
      let deps := MallocngDepsIface.ofMuslAllocDeps muslDeps
      exact fun pa sa =>
        realloc_null_sym_ok hpl
          (mngCtx_wrap_r pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
          (mngCtx_lr pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
          (fun p s => libc_malloc_impl_sym_ok hpl deps Entails.rfl p s) pa sa
    libc_realloc_null_ok := by
      let deps := MallocngDepsIface.ofMuslAllocDeps muslDeps
      exact fun pa sa =>
        libc_realloc_null_sym_ok hpl
          (mngCtx_lr pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
          (fun p s => libc_malloc_impl_sym_ok hpl deps Entails.rfl p s) pa sa
    realloc_ok := by
      let deps := MallocngDepsIface.ofMuslAllocDeps muslDeps
      exact fun ptr bs oldReq pa sa =>
        realloc_grow_sym_ok hpl deps
          (mngCtx_wrap_r pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
          (mngCtx_lr pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
          (mngCtx_sc_ro pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
          (mngCtx_deb_ro pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
          (mngCtx_deps pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
          (fun p s => libc_malloc_impl_sym_ok hpl deps Entails.rfl p s)
          (fun p r p2 s2 => libc_free_block_sym_ok hpl deps
            (mngCtx_lf pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
            (mngCtx_nf pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
            (mngCtx_sc_ro pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
            (mngCtx_nl0 pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
            (mngCtx_deps pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte) p r p2 s2)
          ptr bs oldReq pa sa
    libc_realloc_ok := by
      let deps := MallocngDepsIface.ofMuslAllocDeps muslDeps
      exact fun ptr bs oldReq pa sa =>
        libc_realloc_grow_sym_ok hpl deps
          (mngCtx_lr pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
          (mngCtx_sc_ro pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
          (mngCtx_deb_ro pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
          (mngCtx_deps pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
          (fun p s => libc_malloc_impl_sym_ok hpl deps Entails.rfl p s)
          (fun p r p2 s2 => libc_free_block_sym_ok hpl deps
            (mngCtx_lf pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
            (mngCtx_nf pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
            (mngCtx_sc_ro pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
            (mngCtx_nl0 pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
            (mngCtx_deps pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte) p r p2 s2)
          ptr bs oldReq pa sa
    free_ok := by
      let deps := MallocngDepsIface.ofMuslAllocDeps muslDeps
      exact fun rf pa sa =>
        free_sym_ok hpl deps
          (mngCtx_wrap_f pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
          (mngCtx_lf pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
          (mngCtx_nf pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
          (mngCtx_sc_ro pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
          (mngCtx_nl0 pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
          (mngCtx_deps pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte) rf pa sa
    libc_free_ok := by
      let deps := MallocngDepsIface.ofMuslAllocDeps muslDeps
      exact fun rf pa sa =>
        libc_free_sym_ok hpl deps
          (mngCtx_lf pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
          (mngCtx_nf pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
          (mngCtx_sc_ro pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
          (mngCtx_nl0 pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
          (mngCtx_deps pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte) rf pa sa }

@[simp] theorem mkMallocngIface_mallocStackNeed {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIface onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName) :
    (mkMallocngIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ).mallocStackNeed = 4880 := rfl

@[simp] theorem mkMallocngIface_reallocStackNeed {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIface onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName) :
    (mkMallocngIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ).reallocStackNeed = 4960 := rfl

@[simp] theorem mkMallocngIface_freeStackNeed {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIface onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName) :
    (mkMallocngIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ).freeStackNeed = 1680 := rfl

/-- Entailment assembling `(mkMallocngIface ...).Ctx` from `MallocngLoadedAtoms pl`,
    `MallocngLibcAuxvCtx`, and `muslDeps.Ctx`. -/
theorem mkMallocngIface_ctx_of_loaded {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIface onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName) :
    (MallocngLoadedAtoms pl ∗
      MallocngLibcAuxvCtx (pl.symAddr "__libc") auxvPtr pairs randPtr rand16 secureByte ∗
      muslDeps.Ctx) ⊢
      (mkMallocngIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx := by
  change (MallocngLoadedAtoms pl ∗
    MallocngLibcAuxvCtx (pl.symAddr "__libc") auxvPtr pairs randPtr rand16 secureByte ∗
    muslDeps.Ctx) ⊢
    MallocngCodeRodataCtx pl muslDeps.Ctx auxvPtr pairs randPtr rand16 secureByte
  unfold MallocngLoadedAtoms MallocngCodeRodataCtx
  sep_perm

/-- Allocate ghost map `γ` from `MallocngGlobalsInit pl`, `brkOwn brk0 brk0`, `physMem physInit`,
    and `vaSlots slotsInit`, yielding `(mkMallocngIface ... γ).HeapCore physInit slotsInit`! -/
theorem mkMallocngIface_init_heapCore {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIface onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (brk0 : BitVec 64) (physInit slotsInit : Nat)
    (hmin : MMAP_MIN_ADDR ≤ brk0.toNat)
    (hbrk : brk0.toNat + 2 ^ 40 ≤ USER_VA_LIMIT)
    (hphys : physInit ≤ Pure.MAX_HEAP_PHYS_INIT) :
    (MallocngGlobalsInit pl ∗
      brkOwn brk0 brk0 ∗
      physMem physInit ∗
      vaSlots slotsInit) ⊢
      |==> ∃ₛ γ : GName,
        (mkMallocngIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ).HeapCore
          physInit slotsInit := by
  have hctx_bss :
      BssDataAtomInit malloc_contextAtom pl =
        ptsTo (pl.atomAddr malloc_contextAtom.id) .full (List.replicate 928 0#8) := rfl
  have hlock_bss :
      BssDataAtomInit malloc_lockAtom pl =
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 := rfl
  have hrep_bss :
      BssDataAtomInit malloc_replacedAtom pl =
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 := rfl
  unfold MallocngGlobalsInit
  rw [hctx_bss, hlock_bss, hrep_bss]
  simp only [sepConj_assoc]
  exact MallocngHeapCore_init pl brk0 physInit slotsInit hmin hbrk hphys

/-- Every `mkMallocngIface` instance satisfies `HasBlockVaLimit` (`2 ^ 48 < 2 ^ 64`). -/
theorem mkMallocngIface_hasBlockVaLimit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIface onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8) (γ : GName) :
    HasBlockVaLimit (mkMallocngIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ) := by
  intro ptr req physAvail slotsAvail hptr_nz
  change (MallocngBlock γ ptr req ∗ MallocngHeap γ pl physAvail slotsAvail) ⊢
    ⌜ptr.toNat + req ≤ USER_VA_LIMIT⌝
  unfold MallocngBlock MallocngHeap
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun allocId => ?_
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun info => ?_
  rw [sepExists_sepConj_right]
  refine sepExists_elim fun st => ?_
  rw [sepExists_sepConj_right]
  refine sepExists_elim fun physExtra => ?_
  rw [sepExists_sepConj_right]
  refine sepExists_elim fun slotsExtra => ?_
  rw [sepExists_sepConj_right]
  refine sepExists_elim fun retiredIds => ?_
  have hpure_pull :
      ((⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
          info.ptr = ptr ∧ info.reqSize = req⌝ ∗
        ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info)) ∗
      (⌜Pure.MallocngStateInv st ∧
          4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
            physAvail + physExtra ≤ Pure.MAX_HEAP_PHYS_INIT⌝ ∗
        ghostNatMapAuth γ st.allocTable ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
        mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        brkOwn st.brkStart st.brkCur ∗
        ErrnoOwn ∗
        protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗
        sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
        sepList groupSep st.groups ∗
        physMem (physAvail + physExtra) ∗
        vaSlots (slotsAvail + slotsExtra))) ⊢
      (⌜ptr.toNat + req ≤ 2 ^ 64 ∧ info.ptr = ptr ∧ info.reqSize = req ∧
          Pure.MallocngStateInv st⌝ ∗
        (ghostNatMapAuth γ st.allocTable ∗
          ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info))) := by
    sep_cancel
    exact ⟨‹_ ∧ _ ∧ _ ∧ _ ∧ _›.2.2.1, ‹_ ∧ _ ∧ _ ∧ _ ∧ _›.2.2.2.1,
      ‹_ ∧ _ ∧ _ ∧ _ ∧ _›.2.2.2.2, ‹Pure.MallocngStateInv st ∧ _›.1⟩
  refine Entails.trans hpure_pull (pure_sepConj_elim_left ?_)
  rintro ⟨hptr_64, hinfo_ptr, hinfo_req, hinv⟩
  refine Entails.trans ghostNatMap_lookup
    (Entails.trans (Entails.of_eq (sepConj_emp _).symm) (pure_sepConj_elim_left fun htbl => ?_))
  have hptr_pos : 0 < ptr.toNat :=
    Nat.pos_of_ne_zero (fun h => hptr_nz (BitVec.eq_of_toNat_eq h))
  have hreq_lt : info.reqSize < 2 ^ 64 := by
    rw [hinfo_req]; omega
  obtain ⟨gPos, idx, hgPos, hidx, off, _, hsl_raw, hptr_raw, hgw⟩ :=
    Pure.lookupUserAlloc hinv hreq_lt htbl
  rw [hinfo_req] at hsl_raw
  rw [hinfo_ptr] at hptr_raw
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl_raw
  have hidx_le_last : idx + 1 ≤ (st.groups[gPos]'hgPos).lastIdx + 1 := by
    have := hsf.idx_le_act; have := hsf.act_le_last; omega
  have hmul_le :
      (idx + 1) * (st.groups[gPos]'hgPos).stride ≤
        ((st.groups[gPos]'hgPos).lastIdx + 1) * (st.groups[gPos]'hgPos).stride :=
    Nat.mul_le_mul_right (st.groups[gPos]'hgPos).stride hidx_le_last
  have hmul_split :
      (idx + 1) * (st.groups[gPos]'hgPos).stride =
        idx * (st.groups[gPos]'hgPos).stride + (st.groups[gPos]'hgPos).stride :=
    Nat.succ_mul idx (st.groups[gPos]'hgPos).stride
  have hfit := hsf.fit_stride
  have hva_end := hsf.va_end_le
  have hpure_va : Pure.PURE_USER_VA_LIMIT = 2 ^ 48 := rfl
  have hva_lim : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hslot_nat :
      ((st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off)).toNat =
        (st.groups[gPos]'hgPos).groupAddr.toNat +
          (16 + idx * (st.groups[gPos]'hgPos).stride + 16 * off) := by
    unfold Pure.GroupDesc.slotAddr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hres : ptr.toNat + req ≤ USER_VA_LIMIT := by
    rw [hptr_raw, hslot_nat]
    omega
  exact pure_intro hres

/-! ## Turnkey `.gib2` `mkMallocngIfaceGib2` Constructor (`physInit ≤ VaGranularity.gib2.slotBytes`) -/

/-- Turnkey `.gib2` single-slot total physical ceiling (`≤ 2 GiB = VaGranularity.gib2.slotBytes`),
    ensuring every `mallocNonOomSpec` / `reallocGrowSpec` call fits in one `.gib2` VMA slot while
    `MallocngHeapPAt .gib2` supports multi-GiB open pools up to `maxHeapPhysInit .gib2 = 4095 MiB`. -/
def Gib2IfacePred : HeapStatePred :=
  fun st pa pe _ _ =>
    4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pa + pe ≤
      VaGranularity.gib2.slotBytes

private theorem gib2IfacePred_shiftMono : Gib2IfacePred.ShiftMono :=
  HeapStatePred.ShiftMono.mk fun hp _ h => by dsimp only [Gib2IfacePred] at h ⊢; omega

private theorem map_set_physBytes_eq (gs : List Pure.GroupDesc) {i : Nat} (hi : i < gs.length)
    (g' : Pure.GroupDesc) (hmp : g'.mapPages = (gs[i]'hi).mapPages) :
    (gs.set i g').map Pure.GroupDesc.physBytes = gs.map Pure.GroupDesc.physBytes := by
  rw [List.map_set]
  have hpb : g'.physBytes = (gs[i]'hi).physBytes := by
    dsimp only [Pure.GroupDesc.physBytes]; rw [hmp]
  have hget : (gs.map Pure.GroupDesc.physBytes)[i]'(by simp [hi]) = (gs[i]'hi).physBytes := by simp
  rw [hpb, ← hget, List.set_getElem_self]

private theorem map_set_physBytes_sum (gs : List Pure.GroupDesc) :
    ∀ {i : Nat} (hi : i < gs.length) (g' : Pure.GroupDesc),
      ((gs.set i g').map Pure.GroupDesc.physBytes).sum + (gs[i]'hi).physBytes =
        (gs.map Pure.GroupDesc.physBytes).sum + g'.physBytes ∧
      (gs[i]'hi).physBytes ≤ (gs.map Pure.GroupDesc.physBytes).sum
  | 0, hi, g' => by
    cases gs with
    | nil => nomatch hi
    | cons hd tl => simp only [List.set, List.map_cons, List.sum_cons, List.getElem_cons_zero]; omega
  | i + 1, hi, g' => by
    cases gs with
    | nil => nomatch hi
    | cons hd tl =>
      have hi' : i < tl.length := Nat.lt_of_succ_lt_succ hi
      obtain ⟨ih1, ih2⟩ := map_set_physBytes_sum tl hi' g'
      simp only [List.set, List.map_cons, List.sum_cons, List.getElem_cons_succ]
      omega

private theorem gib2IfacePred_slotted {pa sa : Nat} {st st'' : Pure.MallocngState}
    {pe se req physRem slotsRem : Nat}
    (h1 : 1 ≤ req) (hlt : req < Pure.MMAP_THRESHOLD)
    (hpc : Pure.mallocPhysCost req ≤ pa)
    (hP : Gib2IfacePred st pa pe sa se)
    (hstep : SlottedOpenStepAt .gib2 false req (pa + pe) (sa + se) st st'' physRem slotsRem) :
    Gib2IfacePred st'' (pa - Pure.mallocPhysCost req) (physRem - (pa - Pure.mallocPhysCost req))
      (sa - Pure.mallocSlotsCost req) (slotsRem - (sa - Pure.mallocSlotsCost req)) := by
  obtain ⟨_, _, _, _, sc, gPos, st', hgPos, off, hsc48, hchoice, _, hextra, _, _, hst''⟩ := hstep
  have ⟨hpb_rem, _, _, htr⟩ := hextra.2.2.2.2.2.2
  have hneed_p := Pure.allocSlotPhysNeed_le_mallocPhysCost h1 hlt hsc48 hchoice.to_or
  have hcons := htr.1
  unfold Pure.heapPhysUsed at hcons
  have hma'' : st''.metaAreas = st'.metaAreas := by rw [hst'']; rfl
  have hpb'' : st''.groups.map Pure.GroupDesc.physBytes = st'.groups.map Pure.GroupDesc.physBytes := by
    rw [hst'']; dsimp only [Pure.commitUserAllocState]
    exact map_set_physBytes_eq st'.groups hgPos _ rfl
  dsimp only [Gib2IfacePred] at hP ⊢
  rw [hma'', hpb'']; omega

private theorem process_pageAlignUp_eq (x : Nat) :
    Arm64.Process.pageAlignUp x = Arm64.pageAlignUp x := rfl

private theorem gib2_mmap_arith_fast {m gsum pa pe pg cap : Nat}
    (hP : 4096 * m + gsum + pa + pe ≤ cap) (hpc : pg + 16384 ≤ pa) :
    4096 * m + (gsum + pg) + (pa - (pg + 16384)) + ((pa + pe - pg) - (pa - (pg + 16384))) ≤ cap := by
  omega

private theorem gib2_mmap_arith_slow {m gsum pa pe pg physRem cap : Nat}
    (hP : 4096 * m + gsum + pa + pe ≤ cap) (hpc : pg + 16384 ≤ pa)
    (hhi : physRem ≤ pa + pe - pg - 4096) :
    4096 * (m + 1) + (gsum + pg) + (pa - (pg + 16384)) + (physRem - (pa - (pg + 16384))) ≤ cap := by
  omega

set_option maxRecDepth 10000 in
private theorem gib2IfacePred_mmap {pa sa : Nat} {st st' : Pure.MallocngState}
    {newG : Pure.GroupDesc} {pe se req physRem slotsRem : Nat}
    (hge : Pure.MMAP_THRESHOLD ≤ req) (hpc : Pure.mallocPhysCost req ≤ pa)
    (hP : Gib2IfacePred st pa pe sa se)
    (hstep : Mmap63OpenStepAt .gib2 false req (pa + pe) (sa + se) st st' newG physRem slotsRem) :
    Gib2IfacePred st' (pa - Pure.mallocPhysCost req) (physRem - (pa - Pure.mallocPhysCost req))
      (sa - Pure.mallocSlotsCost req) (slotsRem - (sa - Pure.mallocSlotsCost req)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hpb_g, _, hgrps, _, _, hout⟩ := hstep
  have hlt : ¬ req < Pure.MMAP_THRESHOLD := Nat.not_lt.mpr hge
  have hcost0 : Pure.mallocPhysCost req = Arm64.Process.pageAlignUp (req + 20) + 16384 := by
    unfold Pure.mallocPhysCost
    simp only [hlt, ↓reduceIte]
  have hcost_p : Pure.mallocPhysCost req = Arm64.pageAlignUp (req + 20) + 16384 := by
    rw [hcost0, process_pageAlignUp_eq]
  have hsum' : (st'.groups.map Pure.GroupDesc.physBytes).sum =
      (st.groups.map Pure.GroupDesc.physBytes).sum + Arm64.pageAlignUp (req + 20) := by
    rw [hgrps, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hpb_g]
  dsimp only [Gib2IfacePred] at hP ⊢
  rw [hsum', hcost_p]
  rw [hcost_p] at hpc
  rcases hout with ⟨_, hma, _, rfl, _⟩ | ⟨_, _, _, hma, _, _, _, hpb_hi, _, _⟩
  · rw [hma]; exact gib2_mmap_arith_fast hP hpc
  · rw [hma]; exact gib2_mmap_arith_slow hP hpc hpb_hi

private theorem gib2IfacePred_free {r pa sa : Nat} {st st2 : Pure.MallocngState}
    {pe se gPos idx allocId off unmapPages : Nat}
    (hP : Gib2IfacePred st pa pe sa se)
    (hpost : FreeBlockOpenPost st gPos idx allocId r off st2 unmapPages) :
    Gib2IfacePred st2 (pa + Pure.freePhysRefund r)
      (pe + (unmapPages * 4096 - Pure.freePhysRefund r))
      sa (se + (if 0 < unmapPages then 2 else 0)) := by
  have := hpost.meta_next.1; have := hpost.phys_sum; have := hpost.mmap_and_refund.2
  dsimp only [Gib2IfacePred] at hP ⊢; omega

private theorem gib2IfacePred_inplace (oldReq pa sa : Nat) :
    ReallocInplaceStepAt .gib2 Gib2IfacePred Gib2IfacePred oldReq pa sa := by
  intro st pe se allocId newReq gPos idx off hgPos _ _ _ hP _ _ hle _ _ hpc _
  dsimp only [Gib2IfacePred] at hP ⊢
  have href_le : Pure.freePhysRefund oldReq ≤ Pure.reallocPhysCost newReq :=
    Pure.freePhysRefund_le_mallocPhysCost hle
  let g' : Pure.GroupDesc :=
    { (st.groups[gPos]'hgPos) with
      slots := (st.groups[gPos]'hgPos).slots.set idx (.userAlloc allocId newReq off) }
  have hst' : Pure.inPlaceResizeState st gPos idx allocId newReq off =
      { st with groups := st.groups.set gPos g' } := by
    unfold Pure.inPlaceResizeState; rw [List.getElem?_eq_getElem hgPos]
  rw [hst']
  have hpb := map_set_physBytes_eq st.groups hgPos g' rfl
  dsimp only; rw [hpb]
  omega

private theorem mremap_np_le_pa {np b16 b4080 newReq pg0 pa : Nat}
    (hnp : np = b16) (hmono : b16 ≤ b4080) (hub : b4080 ≤ newReq + 20 + 4080 + 4096 - 1)
    (hlb : newReq + 20 ≤ pg0) (hpc : pg0 + 16384 ≤ pa) :
    np ≤ pa := by
  omega

private theorem gib2_mremap_arith {m gsum gsum_new oldPages newPages pa pe cap : Nat}
    (hP : 4096 * m + gsum + pa + pe ≤ cap)
    (hset : gsum_new + oldPages * 4096 = gsum + newPages * 4096)
    (hmp : oldPages ≤ newPages)
    (hnp : newPages * 4096 ≤ pa) :
    4096 * m + gsum_new + (pa - (newPages * 4096 - oldPages * 4096)) + pe ≤ cap := by
  omega

set_option maxRecDepth 10000 in
private theorem gib2IfacePred_mremap (oldReq pa sa : Nat) :
    ReallocMremapStepAt .gib2 Gib2IfacePred Gib2IfacePred oldReq pa sa := by
  intro st pe se allocId newReq gPos off hgPos hidx0 newBase newPages hinv _ hP hsl0 _ hmp hnp _ hthr _ hpc _ _ _ _
  dsimp only [Gib2IfacePred] at hP ⊢
  have hgw := inv_groups_wf hinv (st.groups[gPos]'hgPos) (List.getElem_mem hgPos)
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx0 hsl0
  have hmono := mmapAllocPageBytes_mono_off (req := newReq) hsf.off_le255
  have hub4080 : Pure.mmapAllocPageBytes newReq 4080 ≤ newReq + 20 + 4080 + 4096 - 1 :=
    Nat.div_mul_le_self (newReq + 20 + 4080 + 4096 - 1) 4096
  have hlb0 : newReq + 20 ≤ Arm64.Process.pageAlignUp (newReq + 20) := by
    have h0 := Pure.mmapAllocPageBytes_ge newReq 0
    unfold Pure.mmapAllocPageBytes at h0
    simpa only [Nat.add_zero] using h0
  have hlt : ¬ newReq < Pure.MMAP_THRESHOLD := Nat.not_lt.mpr hthr
  have hpc' : Arm64.Process.pageAlignUp (newReq + 20) + 16384 ≤ pa := by
    unfold Pure.reallocPhysCost Pure.mallocPhysCost at hpc
    simpa only [hlt, ↓reduceIte] using hpc
  have hnp_le_pa : newPages * 4096 ≤ pa :=
    mremap_np_le_pa hnp hmono hub4080 hlb0 hpc'
  let g' : Pure.GroupDesc :=
    Pure.mremapResizeGroup (st.groups[gPos]'hgPos) newBase newPages allocId newReq off
  have hst' : Pure.mremapResizeState st gPos newBase newPages allocId newReq off =
      { st with groups := st.groups.set gPos g' } := by
    unfold Pure.mremapResizeState; rw [List.getElem?_eq_getElem hgPos]
  rw [hst']
  obtain ⟨hsum_set, _⟩ := map_set_physBytes_sum st.groups hgPos g'
  have hpb_old : (st.groups[gPos]'hgPos).physBytes = (st.groups[gPos]'hgPos).mapPages * 4096 := rfl
  have hpb_new : g'.physBytes = newPages * 4096 := rfl
  rw [hpb_old, hpb_new] at hsum_set
  dsimp only
  exact gib2_mremap_arith hP hsum_set hmp hnp_le_pa

private theorem elim_pure_4th_gib2 {A B C D Q : SepProp} {φ : Prop}
    (h : φ → (A ∗ B ∗ C ∗ D ⊢ Q)) : (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ D)) ⊢ Q := by
  have heq : (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ D)) = (⌜φ⌝ ∗ (A ∗ B ∗ C ∗ D)) := by sep_perm
  rw [heq]; exact pure_sepConj_elim_left h

private theorem gib2IfacePred_libc_malloc_impl_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl")
      (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (mallocNonOomSpec (MallocngHeapPAt .gib2 Gib2IfacePred γ pl) (MallocngBlock γ) pa sa 4880) :=
  libc_malloc_impl_pq_fullrange_sym_ok_at (vg := .gib2)
    (P := Gib2IfacePred) (Q := Gib2IfacePred) (γ := γ) hpl deps Entails.rfl pa sa
    (fun _ _ _ _ _ _ _ h1 hlt hpc _ _ _ hP hstep => gib2IfacePred_slotted h1 hlt hpc hP hstep)
    (fun _ _ _ _ _ _ _ _ hge _ hpc _ _ _ hP hstep => gib2IfacePred_mmap hge hpc hP hstep)
    (fun _ _ _ _ _ _ hP => by dsimp only [Gib2IfacePred] at hP; omega)

private theorem gib2IfacePred_libc_realloc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_realloc")
      (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (reallocGrowSpec (MallocngHeapPAt .gib2 Gib2IfacePred γ pl) (MallocngBlock γ) ptr bs oldReq pa sa 4960) := by
  refine AbiCallOk.conseq
    (spec := reallocGrowSlotStepSpecAt .gib2 (MallocngHeapPAt .gib2 Gib2IfacePred γ pl)
      (MallocngHeapPAt .gib2 Gib2IfacePred γ pl) (MallocngBlock γ) ptr bs oldReq pa sa 4960)
    (Nat.le_refl _) ?_ (fun _ _ => Entails.rfl)
    (libc_realloc_grow_slot_pqr_closed_sym_ok_at (vg := .gib2)
      (P := Gib2IfacePred) (Q := Gib2IfacePred) (R := Gib2IfacePred) (γ := γ)
      hpl deps gib2IfacePred_shiftMono Entails.rfl ptr bs oldReq pa sa
      (fun _ _ _ _ _ _ _ _ _ h1 hlt hpc _ _ _ hP hstep => gib2IfacePred_slotted h1 hlt hpc hP hstep)
      (fun _ _ _ _ _ _ _ _ _ _ hge _ hpc _ _ _ hP hstep => gib2IfacePred_mmap hge hpc hP hstep)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hP _ _ hpost => gib2IfacePred_free hP hpost)
      (gib2IfacePred_inplace oldReq pa sa)
      (gib2IfacePred_mremap oldReq pa sa))
  intro rb; dsimp only [reallocGrowSpec, reallocGrowSlotStepSpecAt]
  refine pure_sepConj_elim_left fun ⟨h0, hne, hl, hg, h1, hmax, hp, hs⟩ => ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (mallocngHeapPAt_with_slot_bound .gib2 Gib2IfacePred γ pl pa sa
      (fun _ _ _ _ _ hP => by dsimp only [Gib2IfacePred] at hP; omega))))) ?_
  refine elim_pure_4th_gib2 fun hpa_slot => ?_
  exact pure_sepConj_intro_left
    ⟨h0, hne, hl, hg, h1, hmax, mmapAllocPageBytes_le_gib2_of_reallocPhysCost hp hpa_slot, hp, hs⟩
    Entails.rfl

/-- Construct an existential `MallocngIface onExit pl` at 2 GiB VA-slot granularity (`.gib2`,
    `65,536` slots across user VA space, `physInit ≤ VaGranularity.gib2.slotBytes = 2 GiB`) backed
    by `MallocngHeapCorePAt .gib2 Gib2IfacePred γ pl` and `MallocngHeapPAt .gib2 Gib2IfacePred γ pl`. -/
def mkMallocngIfaceGib2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8) (γ : GName) : MallocngIface onExit pl :=
  { Ctx := MallocngCodeRodataCtx pl (MallocngDepsIfaceAt.ofMuslAllocDeps muslDeps).Ctx
      auxvPtr pairs randPtr rand16 secureByte
    Heap := MallocngHeapPAt .gib2 Gib2IfacePred γ pl
    HeapCore := MallocngHeapCorePAt .gib2 Gib2IfacePred γ pl
    Block := MallocngBlock γ
    heap_eq_errno_sep := MallocngHeapPAt_eq_errno_sep .gib2 Gib2IfacePred γ pl
    Heap_mono := by
      exact fun hp hs => MallocngHeapPAt_mono gib2IfacePred_shiftMono hp hs
    HeapCore_mono := by
      exact fun hp hs => MallocngHeapCorePAt_mono gib2IfacePred_shiftMono hp hs
    mallocStackNeed := 4880
    reallocStackNeed := 4960
    freeStackNeed := 1680
    mallocStackNeed_le := by decide
    reallocStackNeed_le := by decide
    freeStackNeed_le := by decide
    malloc_ok := by
      let deps := MallocngDepsIfaceAt.ofMuslAllocDeps muslDeps
      exact fun pa sa =>
        malloc_wrap_sym_ok hpl (by unfold MallocngCodeRodataCtx; sep_frame)
          (gib2IfacePred_libc_malloc_impl_ok hpl deps auxvPtr pairs randPtr rand16 secureByte γ pa sa)
    libc_malloc_impl_ok := by
      let deps := MallocngDepsIfaceAt.ofMuslAllocDeps muslDeps
      exact fun pa sa =>
        gib2IfacePred_libc_malloc_impl_ok hpl deps auxvPtr pairs randPtr rand16 secureByte γ pa sa
    realloc_null_ok := by
      let deps := MallocngDepsIfaceAt.ofMuslAllocDeps muslDeps
      exact fun pa sa =>
        realloc_wrap_sym_ok hpl
          (mngCtx_wrap_r pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
          (by rw [hpl.sym_libc_realloc]
              exact libc_realloc_null_atom_ok (MallocngHeapPAt .gib2 Gib2IfacePred γ pl)
                (MallocngBlock γ) pa sa hpl
                (mngCtx_lr pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
                (gib2IfacePred_libc_malloc_impl_ok hpl deps auxvPtr pairs randPtr rand16 secureByte γ pa sa))
    libc_realloc_null_ok := by
      let deps := MallocngDepsIfaceAt.ofMuslAllocDeps muslDeps
      exact fun pa sa => by
        rw [hpl.sym_libc_realloc]
        exact libc_realloc_null_atom_ok (MallocngHeapPAt .gib2 Gib2IfacePred γ pl)
          (MallocngBlock γ) pa sa hpl
          (mngCtx_lr pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
          (gib2IfacePred_libc_malloc_impl_ok hpl deps auxvPtr pairs randPtr rand16 secureByte γ pa sa)
    realloc_ok := by
      let deps := MallocngDepsIfaceAt.ofMuslAllocDeps muslDeps
      exact fun ptr bs oldReq pa sa =>
        realloc_wrap_sym_ok hpl
          (mngCtx_wrap_r pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
          (gib2IfacePred_libc_realloc_ok hpl deps auxvPtr pairs randPtr rand16 secureByte γ ptr bs oldReq pa sa)
    libc_realloc_ok := by
      let deps := MallocngDepsIfaceAt.ofMuslAllocDeps muslDeps
      exact fun ptr bs oldReq pa sa =>
        gib2IfacePred_libc_realloc_ok hpl deps auxvPtr pairs randPtr rand16 secureByte γ ptr bs oldReq pa sa
    free_ok := by
      let deps := MallocngDepsIfaceAt.ofMuslAllocDeps muslDeps
      exact fun rf pa sa =>
        free_p_sym_ok_at hpl deps
          (mngCtx_wrap_f pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
          (mngCtx_lf pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
          (mngCtx_nf pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
          (mngCtx_sc_ro pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
          (mngCtx_nl0 pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
          (mngCtx_deps pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
          rf pa sa (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hP _ _ hpost => gib2IfacePred_free hP hpost)
    libc_free_ok := by
      let deps := MallocngDepsIfaceAt.ofMuslAllocDeps muslDeps
      exact fun rf pa sa =>
        libc_free_p_sym_ok_at hpl deps
          (mngCtx_lf pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
          (mngCtx_nf pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
          (mngCtx_sc_ro pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
          (mngCtx_nl0 pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
          (mngCtx_deps pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
          rf pa sa (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hP _ _ hpost => gib2IfacePred_free hP hpost) }

@[simp] theorem mkMallocngIfaceGib2_mallocStackNeed {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName) :
    (mkMallocngIfaceGib2 hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ).mallocStackNeed = 4880 := rfl

@[simp] theorem mkMallocngIfaceGib2_reallocStackNeed {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName) :
    (mkMallocngIfaceGib2 hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ).reallocStackNeed = 4960 := rfl

@[simp] theorem mkMallocngIfaceGib2_freeStackNeed {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName) :
    (mkMallocngIfaceGib2 hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ).freeStackNeed = 1680 := rfl

/-- Entailment assembling `(mkMallocngIfaceGib2 ...).Ctx` from `MallocngLoadedAtoms pl`,
    `MallocngLibcAuxvCtx`, and `muslDeps.Ctx`. -/
theorem mkMallocngIfaceGib2_ctx_of_loaded {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName) :
    (MallocngLoadedAtoms pl ∗
      MallocngLibcAuxvCtx (pl.symAddr "__libc") auxvPtr pairs randPtr rand16 secureByte ∗
      muslDeps.Ctx) ⊢
      (mkMallocngIfaceGib2 hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx := by
  change (MallocngLoadedAtoms pl ∗
    MallocngLibcAuxvCtx (pl.symAddr "__libc") auxvPtr pairs randPtr rand16 secureByte ∗
    muslDeps.Ctx) ⊢
    MallocngCodeRodataCtx pl muslDeps.Ctx auxvPtr pairs randPtr rand16 secureByte
  unfold MallocngLoadedAtoms MallocngCodeRodataCtx
  sep_perm

/-- Allocate ghost map `γ` from `MallocngGlobalsInit pl`, `brkOwn brk0 brk0`, `physMem physInit`,
    and `vaSlotsAt .gib2 slotsInit`, yielding `(mkMallocngIfaceGib2 ... γ).HeapCore physInit slotsInit`
    for any `physInit ≤ VaGranularity.gib2.slotBytes` (`2 GiB`)! -/
theorem mkMallocngIfaceGib2_init_heapCore {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (brk0 : BitVec 64) (physInit slotsInit : Nat)
    (hmin : MMAP_MIN_ADDR ≤ brk0.toNat)
    (hbrk : brk0.toNat + 2 ^ 40 ≤ USER_VA_LIMIT)
    (hphys : physInit ≤ VaGranularity.gib2.slotBytes) :
    (MallocngGlobalsInit pl ∗
      brkOwn brk0 brk0 ∗
      physMem physInit ∗
      vaSlotsAt .gib2 slotsInit) ⊢
      |==> ∃ₛ γ : GName,
        (mkMallocngIfaceGib2 hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ).HeapCore
          physInit slotsInit := by
  have hctx_bss :
      BssDataAtomInit malloc_contextAtom pl =
        ptsTo (pl.atomAddr malloc_contextAtom.id) .full (List.replicate 928 0#8) := rfl
  have hlock_bss :
      BssDataAtomInit malloc_lockAtom pl =
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 := rfl
  have hrep_bss :
      BssDataAtomInit malloc_replacedAtom pl =
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 := rfl
  have hphys_max : physInit ≤ maxHeapPhysInit .gib2 :=
    Nat.le_trans hphys (by decide : VaGranularity.gib2.slotBytes ≤ maxHeapPhysInit .gib2)
  have hP0 : Gib2IfacePred (.empty brk0) physInit 0 slotsInit 0 := by
    simp only [Gib2IfacePred, Pure.MallocngState.empty, List.length_nil, List.map_nil, List.sum_nil]
    omega
  unfold MallocngGlobalsInit
  rw [hctx_bss, hlock_bss, hrep_bss]
  simp only [sepConj_assoc]
  exact MallocngHeapCorePAt_init .gib2 pl brk0 physInit slotsInit hmin hbrk hphys_max hP0

/-! ## Additive `MallocngCallocIface` (`calloc`, `aligned_alloc`, & `posix_memalign`) -/

/-- Additive existential `mallocng` interface extending `MallocngIface` with zeroed (`calloc`) and
    aligned (`aligned_alloc`, `posix_memalign`) non-OOM contracts while leaving `MallocngIface`
    unchanged for binaries that garbage-collect those optional archive objects. -/
structure MallocngCallocIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    extends MallocngIface onExit pl where
  callocStackNeed : Nat
  alignedAllocStackNeed : Nat
  posixMemalignStackNeed : Nat
  callocStackNeed_le : callocStackNeed ≤ 5120
  alignedAllocStackNeed_le : alignedAllocStackNeed ≤ 5120
  posixMemalignStackNeed_le : posixMemalignStackNeed ≤ 5120
  calloc_ok : ∀ physAvail slotsAvail : Nat,
    AbiCallOk onExit (pl.symAddr "calloc") Ctx
      (callocNonOomSpec Heap Block CALLOC_ALLZEROP_ZERO_MAX physAvail slotsAvail callocStackNeed)
  calloc_full_ok : ∀ physAvail slotsAvail : Nat,
    AbiCallOk onExit (pl.symAddr "calloc") Ctx
      (callocNonOomSpec Heap Block Pure.MAX_MALLOC_REQ physAvail slotsAvail callocStackNeed)
  aligned_alloc_ok : ∀ physAvail slotsAvail : Nat,
    AbiCallOk onExit (pl.symAddr "aligned_alloc") Ctx
      (alignedAllocNonOomSpec Heap Block physAvail slotsAvail
        (Pure.MMAP_THRESHOLD - 1) alignedAllocStackNeed)
  posix_memalign_uninit_ok : ∀ physAvail slotsAvail : Nat,
    AbiCallOk onExit (pl.symAddr "posix_memalign") Ctx
      (posixMemalignUninitNonOomSpec Heap Block physAvail slotsAvail
        (Pure.MMAP_THRESHOLD - 1) posixMemalignStackNeed)
  posix_memalign_ok : ∀ (oldVal : BitVec 64) (physAvail slotsAvail : Nat),
    AbiCallOk onExit (pl.symAddr "posix_memalign") Ctx
      (posixMemalignNonOomSpec Heap Block oldVal physAvail slotsAvail
        (Pure.MMAP_THRESHOLD - 1) posixMemalignStackNeed)

/-- Extend the persistent context of any `MallocngIface` with an extra persistent resource `extCtx`
    while keeping `Heap`, `HeapCore`, and `Block` definitionally unchanged. -/
def MallocngIface.withExtCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (extCtx : SepProp) [SepPersistent extCtx] :
    MallocngIface onExit pl :=
  let ctx' : SepProp := m.Ctx ∗ extCtx
  have hbase : ctx' ⊢ m.Ctx := by dsimp only [ctx']; sep_frame
  { Ctx := ctx'
    isPers := inferInstance
    Heap := m.Heap
    HeapCore := m.HeapCore
    Block := m.Block
    heap_eq_errno_sep := m.heap_eq_errno_sep
    Heap_mono := m.Heap_mono
    HeapCore_mono := m.HeapCore_mono
    mallocStackNeed := m.mallocStackNeed
    reallocStackNeed := m.reallocStackNeed
    freeStackNeed := m.freeStackNeed
    mallocStackNeed_le := m.mallocStackNeed_le
    reallocStackNeed_le := m.reallocStackNeed_le
    freeStackNeed_le := m.freeStackNeed_le
    malloc_ok := fun pa sa => AbiCallOk.mono_ctx hbase (m.malloc_ok pa sa)
    libc_malloc_impl_ok := fun pa sa => AbiCallOk.mono_ctx hbase (m.libc_malloc_impl_ok pa sa)
    realloc_null_ok := fun pa sa => AbiCallOk.mono_ctx hbase (m.realloc_null_ok pa sa)
    libc_realloc_null_ok := fun pa sa => AbiCallOk.mono_ctx hbase (m.libc_realloc_null_ok pa sa)
    realloc_ok := fun p bs o pa sa => AbiCallOk.mono_ctx hbase (m.realloc_ok p bs o pa sa)
    libc_realloc_ok := fun p bs o pa sa => AbiCallOk.mono_ctx hbase (m.libc_realloc_ok p bs o pa sa)
    free_ok := fun rf pa sa => AbiCallOk.mono_ctx hbase (m.free_ok rf pa sa)
    libc_free_ok := fun rf pa sa => AbiCallOk.mono_ctx hbase (m.libc_free_ok rf pa sa) }

/-- Construct a `.gib64` `MallocngCallocIface onExit pl` extending `mkMallocngIface`. -/
def mkMallocngCallocIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (muslDeps : MuslAllocVmaDepsIface onExit pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") muslDeps.Ctx memsetUninitSpec)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8) (γ : GName) : MallocngCallocIface onExit pl :=
  let base := mkMallocngIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ
  let deps : MallocngDepsIface onExit pl := MallocngDepsIface.ofMuslAllocDeps muslDeps
  let ctx : SepProp := base.Ctx ∗ MallocngExtCodeCtx pl
  have hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte := by
    change (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ∗
      MallocngExtCodeCtx pl) ⊢ _
    sep_frame
  have hmemset_ctx : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec :=
    AbiCallOk.mono_ctx (Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)) hmemset
  have hcode_az : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl := by
    dsimp only [ctx]; unfold MallocngExtCodeCtx; sep_frame
  have hcode_c : ctx ⊢ CodeAtomLoaded callocAtom pl := by
    dsimp only [ctx]; unfold MallocngExtCodeCtx; sep_frame
  have hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl := by
    dsimp only [ctx]; unfold MallocngExtCodeCtx; sep_frame
  have hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl := by
    dsimp only [ctx]; unfold MallocngExtCodeCtx; sep_frame
  { toMallocngIface := base.withExtCtx (MallocngExtCodeCtx pl)
    callocStackNeed := 4928
    alignedAllocStackNeed := 4912
    posixMemalignStackNeed := 4944
    callocStackNeed_le := by decide
    alignedAllocStackNeed_le := by decide
    posixMemalignStackNeed_le := by decide
    calloc_ok := fun pa sa =>
      calloc_sym_ok (γ := γ) hpl hplExt deps hctx hcode_c hcode_az hmemset_ctx pa sa
    calloc_full_ok := fun pa sa =>
      calloc_full_sym_ok (γ := γ) hpl hplExt deps hctx hcode_c hcode_az hmemset_ctx pa sa
    aligned_alloc_ok := fun pa sa =>
      aligned_alloc_sym_ok (γ := γ) hpl deps hctx hplExt.sym_aligned_alloc hcode_aa hplExt.ven_aa_malloc pa sa
    posix_memalign_uninit_ok := fun pa sa =>
      posix_memalign_uninit_sym_ok (γ := γ) hpl deps hctx hplExt.sym_aligned_alloc hcode_aa
        hplExt.ven_aa_malloc hplExt.sym_posix_memalign hcode_pm hplExt.ven_pm_aa pa sa
    posix_memalign_ok := fun oldVal pa sa =>
      posix_memalign_sym_ok (γ := γ) hpl deps hctx hplExt.sym_aligned_alloc hcode_aa
        hplExt.ven_aa_malloc hplExt.sym_posix_memalign hcode_pm hplExt.ven_pm_aa oldVal pa sa }

/-- Construct a `.gib2` `MallocngCallocIface onExit pl` extending `mkMallocngIfaceGib2`
    (`physInit ≤ VaGranularity.gib2.slotBytes = 2 GiB`). -/
def mkMallocngCallocIfaceGib2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") muslDeps.Ctx memsetUninitSpec)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8) (γ : GName) : MallocngCallocIface onExit pl :=
  let base := mkMallocngIfaceGib2 hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ
  let deps : MallocngDepsIfaceAt .gib2 onExit pl := MallocngDepsIfaceAt.ofMuslAllocDeps muslDeps
  let ctx : SepProp := base.Ctx ∗ MallocngExtCodeCtx pl
  have hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte := by
    change (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ∗
      MallocngExtCodeCtx pl) ⊢ _
    sep_frame
  have hmemset_ctx : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec :=
    AbiCallOk.mono_ctx (Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)) hmemset
  have hcode_az : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl := by
    dsimp only [ctx]; unfold MallocngExtCodeCtx; sep_frame
  have hcode_c : ctx ⊢ CodeAtomLoaded callocAtom pl := by
    dsimp only [ctx]; unfold MallocngExtCodeCtx; sep_frame
  have hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl := by
    dsimp only [ctx]; unfold MallocngExtCodeCtx; sep_frame
  have hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl := by
    dsimp only [ctx]; unfold MallocngExtCodeCtx; sep_frame
  have haa_ok : ∀ pa sa, AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocNonOomSpec (MallocngHeapPAt .gib2 Gib2IfacePred γ pl) (MallocngBlock γ)
        pa sa (Pure.MMAP_THRESHOLD - 1) 4912) := fun pa sa => by
    rw [hplExt.sym_aligned_alloc]
    have h0 := aligned_alloc_pq_atom_ok_at (vg := .gib2)
      (P := Gib2IfacePred) (Q := Gib2IfacePred) (γ := γ)
      hpl deps hctx hcode_aa hplExt.ven_aa_malloc pa sa
      (fun _ _ _ _ _ _ _ h1 hlt hpc _ _ _ hP hstep => gib2IfacePred_slotted h1 hlt hpc hP hstep)
    rw [alignedAllocStepSpec_self] at h0; exact h0
  { toMallocngIface := base.withExtCtx (MallocngExtCodeCtx pl)
    callocStackNeed := 4928
    alignedAllocStackNeed := 4912
    posixMemalignStackNeed := 4944
    callocStackNeed_le := by decide
    alignedAllocStackNeed_le := by decide
    posixMemalignStackNeed_le := by decide
    calloc_ok := fun pa sa => by
      have hlt_thr : ∀ req, req ≤ CALLOC_ALLZEROP_ZERO_MAX → req < Pure.MMAP_THRESHOLD := by
        unfold CALLOC_ALLZEROP_ZERO_MAX Pure.MMAP_THRESHOLD; omega
      have h0 := calloc_pq_sym_ok_at (vg := .gib2)
        (P := Gib2IfacePred) (Q := Gib2IfacePred) (γ := γ)
        hpl hplExt deps hctx hcode_c hcode_az hmemset_ctx pa sa
        (fun _ _ _ _ _ _ _ h1 hle hpc _ _ _ hP hstep =>
          gib2IfacePred_slotted h1 (hlt_thr _ hle) hpc hP hstep)
      rw [callocStepSpec_self] at h0; exact h0
    calloc_full_ok := fun pa sa => by
      have h0 := calloc_pq_fullrange_sym_ok_at (vg := .gib2)
        (P := Gib2IfacePred) (Q := Gib2IfacePred) (γ := γ)
        hpl hplExt deps hctx hcode_c hcode_az hmemset_ctx pa sa
        (fun _ _ _ _ _ _ _ h1 hlt hpc _ _ _ hP hstep => gib2IfacePred_slotted h1 hlt hpc hP hstep)
        (fun _ _ _ _ _ _ _ _ hge _ hpc _ _ _ hP hstep => gib2IfacePred_mmap hge hpc hP hstep)
        (fun _ _ _ _ _ _ hP => by dsimp only [Gib2IfacePred] at hP; omega)
      rw [callocStepSpec_self] at h0; exact h0
    aligned_alloc_ok := haa_ok
    posix_memalign_uninit_ok := fun pa sa =>
      posix_memalign_uninit_of_aligned_alloc_sym_ok hplExt.sym_posix_memalign hcode_pm
        hplExt.ven_pm_aa (haa_ok pa sa)
    posix_memalign_ok := fun oldVal pa sa =>
      posix_memalign_of_aligned_alloc_sym_ok oldVal hplExt.sym_posix_memalign hcode_pm
        hplExt.ven_pm_aa (haa_ok pa sa) }

end VerifiedLibraries.Mallocng

end
