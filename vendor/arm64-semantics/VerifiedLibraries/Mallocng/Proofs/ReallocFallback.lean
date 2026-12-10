/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.ReallocBase
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeSlotSep

/-!
# `__libc_realloc` Out-of-Place Fallback (`+0x260 .. +0x2a4`) (`ReallocFallback`)

Verifies the allocate-copy-free fallback block of `libc_reallocAtom` (`+0x260 .. +0x2a4`):
1. `reassemble_heap_and_block_p_at`: folds an exposed active `.userAlloc` slot, group, and heap
   ownership back into `MallocngBlock γ ptr oldReq ∗ MallocngHeapPAt vg P γ pl physAvail slotsAvail`.
2. `mallocStepSpec`, `mallocStepSpecAt`, `mallocReqStepSpec`, and `freeBlockStepSpec`: shared
   predicate-stepping `AbiSpec` bundles for `malloc` and `free`.
3. `step_realloc_fallback_core_260_pqr_at` & `step_realloc_fallback_260_pqr_at`: steps
   `__libc_malloc_impl(newReq)` (`+0x264`), `memcpy(newPtr, ptr, oldReq)` (`+0x280`),
   `__libc_free(ptr)` (`+0x288`), and epilogue `+0x28c .. +0x2a4` (`step_realloc_epilogue_28c_gen`).
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.MuslRust

private theorem pullR_fb {A B P R1 R2 : SepProp}
    (h1 : P ⊢ A ∗ R1) (h2 : R1 ⊢ B ∗ R2) : P ⊢ (A ∗ B) ∗ R2 := by
  rw [sepConj_assoc]; exact Entails.trans h1 (sepConj_mono_right A h2)

private theorem transR_fb {P Q R : SepProp} (h2 : Q ⊢ R) (h1 : P ⊢ Q) : P ⊢ R :=
  Entails.trans h1 h2

private theorem bupd_left_fb {P Q R : SepProp} (h : P ⊢ |==> Q) : (P ∗ R) ⊢ |==> (Q ∗ R) :=
  Entails.trans (sepConj_mono h Entails.rfl) (bupd_frame_r Q R)

/-- Reassembles an exposed `.userAlloc` slot, group, and heap state into
    `MallocngBlock γ ptr oldReq ∗ MallocngHeapPAt vg P γ pl physAvail slotsAvail`. -/
theorem reassemble_heap_and_block_p_at {vg : VaGranularity} {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    {st : Pure.MallocngState} {physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat} {gPos idx allocId oldReq off : Nat}
    {ptr : BitVec 64} {info : Pure.BlockInfo}
    (hinv : Pure.MallocngStateInv st)
    (hcap : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ maxHeapPhysInit vg)
    (hP : P st physAvail physExtra slotsAvail slotsExtra)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 16 = 0)
    (hptr_64 : ptr.toNat + oldReq ≤ 2 ^ 64)
    (hinfo_ptr : info.ptr = ptr) (hinfo_req : info.reqSize = oldReq) :
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let offset16 := idx * (g.stride / 16) + off
    (ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
      ghostNatMapAuth γ st.allocTable ∗
      sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
      mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
      protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
      sepList (metaAreaSep st.secret) st.metaAreas ∗
      sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
      ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
      activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
      activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
      groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
      sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
      sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗
      physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)) ⊢
    (MallocngBlock γ ptr oldReq ∗ MallocngHeapPAt vg P γ pl physAvail slotsAvail) := by
  intro g remSlack offset16
  have hpEnd : g.slotAddr idx + BitVec.ofNat 64 (16 * off + oldReq) = ptr + BitVec.ofNat 64 oldReq := by
    rw [hptr, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hslot_eq : slotSep g (g.slots[idx]'hidx, idx) =
      (ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
       activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
       activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack) := by
    dsimp only [g] at hsl ⊢
    rw [hsl]; unfold slotSep
    dsimp only [remSlack, offset16]
    have hexp := activeSlotPrefixSep_expose_ibHdr (g.slotAddr idx) idx
      ((g.stride - 4) - (16 * off + oldReq)) (idx * (g.stride / 16)) off
    dsimp only at hexp
    rw [← hptr] at hexp
    rw [hexp, hpEnd, sepConj_assoc]
  have hgrp_eq : groupSepAt vg g =
      (ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
       activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
       activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
       groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
       sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g) := by
    rw [groupSepAt_extract_slot (vg := vg) g idx hidx, hslot_eq]
    ac_rfl
  have hgrps_eq : sepList (groupSepAt vg) st.groups =
      (groupSepAt vg g ∗ sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)) :=
    sepList_extract (groupSepAt vg) st.groups gPos hgPos
  have hblk : ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ⊢
      MallocngBlock γ ptr oldReq := by
    unfold MallocngBlock
    refine Entails.trans ?_ (sepExists_intro _ allocId)
    refine Entails.trans ?_ (sepExists_intro _ info)
    exact pure_sepConj_intro_left ⟨hptr_nz, hptr_al, hptr_64, hinfo_ptr, hinfo_req⟩ Entails.rfl
  have hheap :
      (ghostNatMapAuth γ st.allocTable ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
        mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
        protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗
        sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
        sepList (groupSepAt vg) st.groups ∗
        physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)) ⊢
      MallocngHeapPAt vg P γ pl physAvail slotsAvail := by
    unfold MallocngHeapPAt
    refine Entails.trans ?_ (sepExists_intro _ st)
    refine Entails.trans ?_ (sepExists_intro _ physExtra)
    refine Entails.trans ?_ (sepExists_intro _ slotsExtra)
    refine Entails.trans ?_ (sepExists_intro _ retiredIds)
    exact pure_sepConj_intro_left ⟨hinv, hcap, hP⟩ (by sep_frame)
  have hboth := sepConj_mono hblk hheap
  rw [hgrps_eq, hgrp_eq] at hboth
  exact transR_fb hboth (by sep_frame)

theorem reassemble_heap_and_block_at {vg : VaGranularity} {γ : GName} {pl : LinkPlacement}
    {st : Pure.MallocngState} {physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat} {gPos idx allocId oldReq off : Nat}
    {ptr : BitVec 64} {info : Pure.BlockInfo}
    (hinv : Pure.MallocngStateInv st)
    (hcap : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ maxHeapPhysInit vg)
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 16 = 0) (hptr_64 : ptr.toNat + oldReq ≤ 2 ^ 64)
    (hinfo_ptr : info.ptr = ptr) (hinfo_req : info.reqSize = oldReq) :
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let offset16 := idx * (g.stride / 16) + off
    (ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗ ghostNatMapAuth γ st.allocTable ∗
      sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
      mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
      protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
      sepList (metaAreaSep st.secret) st.metaAreas ∗
      sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
      ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
      activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
      activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
      groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
      sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
      sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗
      physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)) ⊢
    (MallocngBlock γ ptr oldReq ∗ MallocngHeapAt vg γ pl physAvail slotsAvail) := by
  intro g remSlack offset16; rw [← MallocngHeapPAt_true_eq]
  exact reassemble_heap_and_block_p_at hinv hcap trivial hgPos hidx hsl hptr hptr_nz hptr_al
    hptr_64 hinfo_ptr hinfo_req

theorem reassemble_heap_and_block_p {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    {st : Pure.MallocngState} {physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat} {gPos idx allocId oldReq off : Nat}
    {ptr : BitVec 64} {info : Pure.BlockInfo}
    (hinv : Pure.MallocngStateInv st)
    (hcap : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ Pure.MAX_HEAP_PHYS_INIT)
    (hP : P st physAvail physExtra slotsAvail slotsExtra)
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 16 = 0) (hptr_64 : ptr.toNat + oldReq ≤ 2 ^ 64)
    (hinfo_ptr : info.ptr = ptr) (hinfo_req : info.reqSize = oldReq) :
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let offset16 := idx * (g.stride / 16) + off
    (ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗ ghostNatMapAuth γ st.allocTable ∗
      sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
      mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
      protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
      sepList (metaAreaSep st.secret) st.metaAreas ∗
      sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
      ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
      activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
      activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
      groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
      sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSep g ∗
      sepList groupSep (Pure.eraseAt st.groups gPos) ∗
      physMem (physAvail + physExtra) ∗ vaSlots (slotsAvail + slotsExtra)) ⊢
    (MallocngBlock γ ptr oldReq ∗ MallocngHeapP P γ pl physAvail slotsAvail) := by
  intro g remSlack offset16
  simpa only [groupSepAt_gib64, vaSlotsAt_gib64, MallocngHeapPAt_gib64] using
    reassemble_heap_and_block_p_at (vg := .gib64) hinv hcap hP hgPos hidx hsl hptr hptr_nz hptr_al
      hptr_64 hinfo_ptr hinfo_req

theorem reassemble_heap_and_block {γ : GName} {pl : LinkPlacement}
    {st : Pure.MallocngState} {physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat} {gPos idx allocId oldReq off : Nat}
    {ptr : BitVec 64} {info : Pure.BlockInfo}
    (hinv : Pure.MallocngStateInv st)
    (hcap : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ Pure.MAX_HEAP_PHYS_INIT)
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 16 = 0) (hptr_64 : ptr.toNat + oldReq ≤ 2 ^ 64)
    (hinfo_ptr : info.ptr = ptr) (hinfo_req : info.reqSize = oldReq) :
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let offset16 := idx * (g.stride / 16) + off
    (ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗ ghostNatMapAuth γ st.allocTable ∗
      sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
      mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
      protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
      sepList (metaAreaSep st.secret) st.metaAreas ∗
      sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
      ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
      activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
      activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
      groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
      sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSep g ∗
      sepList groupSep (Pure.eraseAt st.groups gPos) ∗
      physMem (physAvail + physExtra) ∗ vaSlots (slotsAvail + slotsExtra)) ⊢
    (MallocngBlock γ ptr oldReq ∗ MallocngHeap γ pl physAvail slotsAvail) := by
  intro g remSlack offset16
  simpa only [groupSepAt_gib64, vaSlotsAt_gib64, MallocngHeapAt_gib64] using
    reassemble_heap_and_block_at (vg := .gib64) hinv hcap hgPos hidx hsl hptr hptr_nz hptr_al
      hptr_64 hinfo_ptr hinfo_req

/-- Non-OOM `malloc(req)` contract stepping heap predicate `heapIn → heapOut`
    (definitionally equal to `mallocNonOomSpec heap` when `heapIn = heapOut = heap`). -/
def mallocStepSpec (heapIn heapOut : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := (mallocNonOomSpec heapIn block physAvail slotsAvail stackNeed).pre
  post := (mallocNonOomSpec heapOut block physAvail slotsAvail stackNeed).post

#derive_abi_frames mallocStepSpec

/-- Granularity-parameterized `malloc(req)` contract stepping `heapIn → heapOut`. -/
def mallocStepSpecAt (vg : VaGranularity) (heapIn heapOut : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := (mallocNonOomSpecAt vg heapIn block physAvail slotsAvail stackNeed).pre
  post := (mallocNonOomSpecAt vg heapOut block physAvail slotsAvail stackNeed).post

@[simp] theorem mallocStepSpecAt_gib64 (heapIn heapOut : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (physAvail slotsAvail stackNeed : Nat) :
    mallocStepSpecAt .gib64 heapIn heapOut block physAvail slotsAvail stackNeed =
      mallocStepSpec heapIn heapOut block physAvail slotsAvail stackNeed := rfl

#derive_abi_frames mallocStepSpecAt

/-- Fixed-`req` `malloc(req)` contract stepping `heapIn → heapOut`. -/
def mallocReqStepSpec (heapIn heapOut : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (req physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0.toNat = req ∧ 1 ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ ∧
      Pure.mallocPhysCost req ≤ physAvail ∧ Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
    heapIn physAvail slotsAvail
  post := (mallocNonOomSpec heapOut block physAvail slotsAvail stackNeed).post

#derive_abi_frames mallocReqStepSpec

/-- `free(ptr)` contract for a non-null block `(ptr, req)` stepping `heapIn → heapOut`
    (definitionally equal to `freeBlockBudgetSpec heap` when `heapIn = heapOut = heap`). -/
def freeBlockStepSpec (heapIn heapOut : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := (freeBlockBudgetSpec heapIn block ptr req physAvail slotsAvail stackNeed).pre
  post := (freeBlockBudgetSpec heapOut block ptr req physAvail slotsAvail stackNeed).post

#derive_abi_frames freeBlockStepSpec

/-- 3-predicate fallback core (`+0x260 .. +0x2a4`) stepping `MallocngHeapPAt vg P → Q → R`. -/
theorem step_realloc_fallback_core_260_pqr_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q R : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {rb0 rb : MachineRegs} {physAvail slotsAvail oldReq newReq : Nat}
    {ptr : BitVec 64} {bs : List (BitVec 8)}
    (hR_mono : R.ShiftMono) (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (h_malloc : AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocReqStepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
        (MallocngBlock γ) newReq physAvail slotsAvail 4880))
    (h_free : AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockStepSpec (MallocngHeapPAt vg Q γ pl) (MallocngHeapPAt vg R γ pl) (MallocngBlock γ)
        ptr oldReq (physAvail - Pure.mallocPhysCost newReq) (slotsAvail - Pure.mallocSlotsCost newReq) 1680))
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4960 ≤ rb0.sp.toNat)
    (hptr_nz : ptr ≠ 0#64) (hptr_64 : ptr.toNat + oldReq ≤ 2 ^ 64)
    (hnew_pos : 1 ≤ newReq) (hnew_max : newReq ≤ Pure.MAX_MALLOC_REQ)
    (hlen_bs : bs.length ≤ oldReq) (hle_grow : oldReq ≤ newReq) (hnewReq_rb0 : rb0.x1.toNat = newReq)
    (hphys_avail : Pure.reallocPhysCost newReq ≤ physAvail)
    (hslots_avail : Pure.reallocSlotsCost newReq ≤ slotsAvail)
    (hf : ReallocFrame rb0 rb) (hx19 : rb.x19 = ptr)
    (hx21 : rb.x21 = BitVec.ofNat 64 newReq) (hx23 : rb.x23 = ptr + BitVec.ofNat 64 oldReq) :
    let sp' := rb0.sp - 0x50#64
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x260#64)
      (ctx ∗ regsOwn rb ∗ reallocStackFullSep rb0 sp' ∗ ptsTo ptr .full bs ∗
        ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
        MallocngBlock γ ptr oldReq ∗ MallocngHeapPAt vg P γ pl physAvail slotsAvail)
      (reallocGrowGenRetPost (MallocngHeapPAt vg R γ pl) γ rb0 ptr bs oldReq physAvail slotsAvail) := by
  intro sp'
  have hmax_lt64 : Pure.MAX_MALLOC_REQ < 2 ^ 64 := by decide
  have ⟨hm_phys, hm_slots, hfb_phys, hfb_slots⟩ :=
    Pure.realloc_fallback_budget_bounds (oldReq := oldReq) hphys_avail hslots_avail
  have hregs0 : regsOwn rb =
      regsOwn { rb with x19 := ptr, x21 := BitVec.ofNat 64 newReq, x23 := ptr + BitVec.ofNat 64 oldReq } := by
    congr 1; rw [AtomSep.MachineRegs.eta_eq rb, hx19, hx21, hx23]
  rw [hregs0]; sym_step
  refine reaches_bind_regs_realloc fun rb_m0 hrb_m0 => ?_
  have hf_m0 : ReallocFrame rb0 rb_m0 :=
    ReallocFrame.of_simd_eq hf (by rw [hrb_m0]; exact hf.sp_eq)
      (by rw [hrb_m0]; exact hf.x27_eq) (by rw [hrb_m0]; exact hf.x28_eq) (by rw [hrb_m0])
  have hsp_m0 : rb_m0.sp.toNat % 16 = 0 := by rw [hf_m0.sp_eq]; exact sp_sub80_aligned16 hsp0 (by omega)
  have hsp_eq_m0 : rb_m0.sp = sp' := hf_m0.sp_eq
  have hx0_m0 : rb_m0.x0.toNat = newReq := by
    rw [hrb_m0]; dsimp only; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : newReq < 2 ^ 64)]
  have hok_m : AbiCallOk onExit (pl.callTarget libc_reallocAtom.id 0x264 (.sym "__libc_malloc_impl" false)) ctx
      (mallocReqStepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
        (MallocngBlock γ) newReq physAvail slotsAvail 4880) := by
    simp [LinkPlacement.callTarget, hpl.ven_lr_mi2, LinkPlacement.targetBase]; exact h_malloc
  unfold reallocStackFullSep; rw [← hsp_eq_m0]
  apply Reaches.mono_pre (P' :=
    ctx ∗ regsOwn rb_m0 ∗ StackBelow rb_m0.sp 4880 ∗
      (mallocReqStepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
        (MallocngBlock γ) newReq physAvail slotsAvail 4880).pre rb_m0 ∗
      (ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
        ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
        ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
        MallocngBlock γ ptr oldReq))
  · dsimp only [mallocReqStepSpec]; rw [hx0_m0, hsp_eq_m0]
    have hp_m : newReq = newReq ∧ 1 ≤ newReq ∧ newReq ≤ Pure.MAX_MALLOC_REQ ∧
        Pure.mallocPhysCost newReq ≤ physAvail ∧ Pure.mallocSlotsCost newReq ≤ slotsAvail :=
      ⟨rfl, hnew_pos, hnew_max, hm_phys, hm_slots⟩
    sep_frame
  refine step_atom_call26_frameX30
    (mallocReqStepSpec_frameX30 (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
      (MallocngBlock γ) newReq physAvail slotsAvail 4880)
    hcode (r := ⟨0x264, .call26, .sym "__libc_malloc_impl" false, 0⟩)
    (by decide +kernel) (by decide) (by decide) rfl (by decide +kernel) (by decide)
    hsp_m0 (by dsimp [mallocReqStepSpec]; decide) hok_m fun rb_m1 hcs_m1 => ?_
  rw [BitVec.add_assoc, show BitVec.ofNat 64 0x264 + 4#64 = 0x268#64 from rfl]
  have hf_m1 : ReallocFrame rb0 rb_m1 := ReallocFrame.of_call hf_m0 hcs_m1
  dsimp only [mallocReqStepSpec, mallocNonOomSpec]; rw [hx0_m0, hsp_eq_m0]
  apply Reaches.assert_pure
    (φ := rb_m1.x0 ≠ 0#64 ∧ rb_m1.x0.toNat % 16 = 0 ∧
      rb_m1.x0.toNat + newReq ≤ USER_VA_LIMIT ∧ rb_m1.x0.toNat + newReq ≤ 2 ^ 64)
    (by sep_frame)
  rintro ⟨hnp_nz, hnp_al, hnp_va, hnp_64⟩
  let newPtr := rb_m1.x0
  have hx19_m1 : rb_m1.x19 = ptr := by rw [hcs_m1.x19_eq, hrb_m0]
  have hx21_m1 : rb_m1.x21 = BitVec.ofNat 64 newReq := by rw [hcs_m1.x21_eq, hrb_m0]
  have hx23_m1 : rb_m1.x23 = ptr + BitVec.ofNat 64 oldReq := by rw [hcs_m1.x23_eq, hrb_m0]
  sym_steps 2; sym_branch hcbz
  · exfalso; exact hnp_nz (by simpa using hcbz)
  have hsub_old : (ptr + BitVec.ofNat 64 oldReq) - ptr = BitVec.ofNat 64 oldReq := by bv_omega
  have hcsel_ls :
      (if decide (BitVec.ofNat 64 oldReq ≤ BitVec.ofNat 64 newReq) = true
       then BitVec.ofNat 64 oldReq else BitVec.ofNat 64 newReq) = BitVec.ofNat 64 oldReq := by
    have hle_bv : BitVec.ofNat 64 oldReq ≤ BitVec.ofNat 64 newReq := by
      rw [BitVec.le_def]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : oldReq < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : newReq < 2 ^ 64), hle_grow]
    rw [decide_eq_true hle_bv]; rfl
  sym_steps 4; rw [hx19_m1, hx21_m1, hx23_m1, hsub_old, hcsel_ls]
  refine reaches_bind_regs_realloc fun rb_cp0 hrb_cp0 => ?_
  have hf_cp0 : ReallocFrame rb0 rb_cp0 :=
    ReallocFrame.of_simd_eq hf_m1 (by rw [hrb_cp0]; exact hf_m1.sp_eq)
      (by rw [hrb_cp0]; exact hf_m1.x27_eq) (by rw [hrb_cp0]; exact hf_m1.x28_eq) (by rw [hrb_cp0])
  have hsp_cp0 : rb_cp0.sp.toNat % 16 = 0 := by rw [hf_cp0.sp_eq]; exact sp_sub80_aligned16 hsp0 (by omega)
  have hsp_eq_cp0 : rb_cp0.sp = sp' := hf_cp0.sp_eq
  have hx0_cp0 : rb_cp0.x0 = newPtr := by rw [hrb_cp0]
  have hx1_cp0 : rb_cp0.x1 = ptr := by rw [hrb_cp0]
  have hx2_cp0 : rb_cp0.x2.toNat = oldReq := by
    rw [hrb_cp0]; dsimp only; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : oldReq < 2 ^ 64)]
  have hsplit_np : ptsToUninit newPtr newReq =
      (ptsToUninit newPtr oldReq ∗ ptsToUninit (newPtr + BitVec.ofNat 64 oldReq) (newReq - oldReq)) := by
    conv => lhs; rw [show newReq = oldReq + (newReq - oldReq) by omega]
    exact ptsToUninit_add (by omega : oldReq + (newReq - oldReq) ≤ 2 ^ 64)
  have hok_cp : AbiCallOk onExit (pl.callTarget libc_reallocAtom.id 0x280 (.sym "memcpy" false)) ctx
      (memcpyVecPrefixSpec bs oldReq) := by
    simp [LinkPlacement.callTarget, hpl.ven_lr_memcpy, LinkPlacement.targetBase]
    exact AbiCallOk.mono_ctx hdeps_ctx (memcpyVecPrefix_ok_at deps bs oldReq)
  dsimp only [newPtr] at hsplit_np hx0_cp0 ⊢; rw [hsplit_np, ← hsp_eq_cp0]
  apply Reaches.mono_pre (P' :=
    ctx ∗ regsOwn rb_cp0 ∗ StackBelow rb_cp0.sp 4880 ∗ (memcpyVecPrefixSpec bs oldReq).pre rb_cp0 ∗
      (ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
        ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
        ptsToUninit (rb_m1.x0 + BitVec.ofNat 64 oldReq) (newReq - oldReq) ∗
        MallocngBlock γ rb_m1.x0 newReq ∗ MallocngBlock γ ptr oldReq ∗
        MallocngHeapPAt vg Q γ pl (physAvail - Pure.mallocPhysCost newReq)
          (slotsAvail - Pure.mallocSlotsCost newReq)))
  · dsimp only [memcpyVecPrefixSpec]; rw [hx0_cp0, hx1_cp0, hx2_cp0, hsp_eq_cp0]
    have hp_cp : bs.length ≤ oldReq ∧ oldReq = oldReq ∧
        rb_m1.x0.toNat + oldReq ≤ 2 ^ 64 ∧ ptr.toNat + oldReq ≤ 2 ^ 64 :=
      ⟨hlen_bs, rfl, by omega, hptr_64⟩
    sep_frame
  refine step_atom_call26_frameX30 (memcpyVecPrefixSpec_frameX30 bs oldReq)
    hcode (r := ⟨0x280, .call26, .sym "memcpy" false, 0⟩)
    (by decide +kernel) (by decide) (by decide) rfl (by decide +kernel) (by decide)
    hsp_cp0 (by dsimp [memcpyVecPrefixSpec]; decide) hok_cp fun rb_cp1 hcs_cp1 => ?_
  rw [BitVec.add_assoc, show BitVec.ofNat 64 0x280 + 4#64 = 0x284#64 from rfl]
  have hf_cp1 : ReallocFrame rb0 rb_cp1 := ReallocFrame.of_call hf_cp0 hcs_cp1
  dsimp only [memcpyVecPrefixSpec]; rw [hx0_cp0, hx1_cp0, hsp_eq_cp0]
  have hmerge_np :
      (ptsToUninit (rb_m1.x0 + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
        ptsToUninit (rb_m1.x0 + BitVec.ofNat 64 oldReq) (newReq - oldReq)) =
      ptsToUninit (rb_m1.x0 + BitVec.ofNat 64 bs.length) (newReq - bs.length) := by
    have ha : (rb_m1.x0 + BitVec.ofNat 64 bs.length) + BitVec.ofNat 64 (oldReq - bs.length) =
        rb_m1.x0 + BitVec.ofNat 64 oldReq := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show bs.length + (oldReq - bs.length) = oldReq by omega]
    rw [← ha, ← ptsToUninit_add (by omega : (oldReq - bs.length) + (newReq - oldReq) ≤ 2 ^ 64),
      show (oldReq - bs.length) + (newReq - oldReq) = newReq - bs.length by omega]
  have hdemote_old :
      (ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length)) ⊢
      |==> ptsToUninit ptr oldReq := by
    refine Entails.trans (bupd_left_fb (ptsTo_uninit_of_full ptr bs)) (bupd_mono ?_)
    rw [← ptsToUninit_add (by omega : bs.length + (oldReq - bs.length) ≤ 2 ^ 64),
      show bs.length + (oldReq - bs.length) = oldReq by omega]
    exact Entails.rfl
  refine Reaches.bupd_left
    (Q := ctx ∗ regsOwn rb_cp1 ∗ StackBelow sp' 4880 ∗
      ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
      ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
      ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
      ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
      ptsTo rb_m1.x0 .full bs ∗ ptsToUninit (rb_m1.x0 + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      MallocngBlock γ rb_m1.x0 newReq ∗ ptsToUninit ptr oldReq ∗ MallocngBlock γ ptr oldReq ∗
      MallocngHeapPAt vg Q γ pl (physAvail - Pure.mallocPhysCost newReq)
        (slotsAvail - Pure.mallocSlotsCost newReq)) ?_ ?_
  · rw [← hmerge_np]
    exact transR_fb
      (Entails.trans (bupd_left_fb hdemote_old) (bupd_mono (by sep_frame; exact Entails.rfl)))
      (pullR_fb (by sep_frame; exact Entails.rfl) (by sep_frame))
  have hx19_cp1 : rb_cp1.x19 = ptr := by rw [hcs_cp1.x19_eq, hrb_cp0]
  have hx20_cp1 : rb_cp1.x20 = rb_m1.x0 := by rw [hcs_cp1.x20_eq, hrb_cp0]
  sym_step; rw [hx19_cp1]
  refine reaches_bind_regs_realloc fun rb_fr0 hrb_fr0 => ?_
  have hf_fr0 : ReallocFrame rb0 rb_fr0 :=
    ReallocFrame.of_simd_eq hf_cp1 (by rw [hrb_fr0]; exact hf_cp1.sp_eq)
      (by rw [hrb_fr0]; exact hf_cp1.x27_eq) (by rw [hrb_fr0]; exact hf_cp1.x28_eq) (by rw [hrb_fr0])
  have hsp_fr0 : rb_fr0.sp.toNat % 16 = 0 := by rw [hf_fr0.sp_eq]; exact sp_sub80_aligned16 hsp0 (by omega)
  have hsp_eq_fr0 : rb_fr0.sp = sp' := hf_fr0.sp_eq
  have hx0_fr0 : rb_fr0.x0 = ptr := by rw [hrb_fr0]
  have hok_fr : AbiCallOk onExit (pl.callTarget libc_reallocAtom.id 0x288 (.sym "__libc_free" false)) ctx
      (freeBlockStepSpec (MallocngHeapPAt vg Q γ pl) (MallocngHeapPAt vg R γ pl) (MallocngBlock γ) ptr oldReq
        (physAvail - Pure.mallocPhysCost newReq) (slotsAvail - Pure.mallocSlotsCost newReq) 1680) := by
    simp [LinkPlacement.callTarget, hpl.ven_lr_lf, LinkPlacement.targetBase]; exact h_free
  rw [← hsp_eq_fr0]
  apply Reaches.mono_pre (P' :=
    ctx ∗ regsOwn rb_fr0 ∗ StackBelow rb_fr0.sp 4880 ∗
      (freeBlockStepSpec (MallocngHeapPAt vg Q γ pl) (MallocngHeapPAt vg R γ pl) (MallocngBlock γ) ptr oldReq
        (physAvail - Pure.mallocPhysCost newReq) (slotsAvail - Pure.mallocSlotsCost newReq) 1680).pre rb_fr0 ∗
      (ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
        ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
        ptsTo rb_m1.x0 .full bs ∗ ptsToUninit (rb_m1.x0 + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
        MallocngBlock γ rb_m1.x0 newReq))
  · dsimp only [freeBlockStepSpec, freeBlockBudgetSpec]; rw [hx0_fr0, hsp_eq_fr0]
    have hp_fr : ptr = ptr ∧ ptr ≠ 0#64 := ⟨rfl, hptr_nz⟩; sep_frame
  refine step_atom_call26_frameX30
    (freeBlockStepSpec_frameX30 (MallocngHeapPAt vg Q γ pl) (MallocngHeapPAt vg R γ pl) (MallocngBlock γ) ptr oldReq
      (physAvail - Pure.mallocPhysCost newReq) (slotsAvail - Pure.mallocSlotsCost newReq) 1680)
    hcode (r := ⟨0x288, .call26, .sym "__libc_free" false, 0⟩)
    (by decide +kernel) (by decide) (by decide) rfl (by decide +kernel) (by decide)
    hsp_fr0 (by dsimp [freeBlockStepSpec]; decide) hok_fr fun rb_fr1 hcs_fr1 => ?_
  rw [BitVec.add_assoc, show BitVec.ofNat 64 0x288 + 4#64 = 0x28c#64 from rfl]
  have hf_fr1 : ReallocFrame rb0 rb_fr1 := ReallocFrame.of_call hf_fr0 hcs_fr1
  have hx20_fr1 : rb_fr1.x20 = rb_m1.x0 := by rw [hcs_fr1.x20_eq, hrb_fr0, hx20_cp1]
  have hmono_heap :
      MallocngHeapPAt vg R γ pl (physAvail - Pure.mallocPhysCost newReq + Pure.freePhysRefund oldReq)
        (slotsAvail - Pure.mallocSlotsCost newReq) ⊢
      MallocngHeapPAt vg R γ pl (physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq)
        (slotsAvail - Pure.reallocSlotsCost newReq) :=
    MallocngHeapPAt_mono hR_mono (Nat.le_of_eq hfb_phys) hfb_slots
  apply Reaches.mono_pre ?_
    (step_realloc_epilogue_28c_gen hcode hsp0 hsp_bound hf_fr1 hx20_fr1
      hnewReq_rb0 hnp_nz hnp_al hnp_va hnp_64)
  dsimp only [freeBlockStepSpec, freeBlockBudgetSpec, sp']; rw [hsp_eq_fr0]
  unfold reallocStackFullSep
  exact transR_fb
    (Entails.trans (sepConj_mono_left _ hmono_heap) (by sep_frame; exact Entails.rfl))
    (by sep_frame)

/-- Full `+0x260 .. +0x2a4` fallback stepping `MallocngHeapPAt vg P → Q → R` from open slot state. -/
theorem step_realloc_fallback_260_pqr_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q R : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {rb0 rb : MachineRegs} {st : Pure.MallocngState}
    {physAvail slotsAvail physExtra slotsExtra : Nat} {retiredIds : List Nat}
    {gPos idx allocId oldReq newReq off : Nat} {ptr : BitVec 64} {bs : List (BitVec 8)} {info : Pure.BlockInfo}
    (hR_mono : R.ShiftMono) (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl) (hdeps_ctx : ctx ⊢ deps.Ctx)
    (h_malloc : AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocReqStepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
        (MallocngBlock γ) newReq physAvail slotsAvail 4880))
    (h_free : AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockStepSpec (MallocngHeapPAt vg Q γ pl) (MallocngHeapPAt vg R γ pl) (MallocngBlock γ)
        ptr oldReq (physAvail - Pure.mallocPhysCost newReq) (slotsAvail - Pure.mallocSlotsCost newReq) 1680))
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4960 ≤ rb0.sp.toNat)
    (hinv : Pure.MallocngStateInv st)
    (hcap : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ maxHeapPhysInit vg)
    (hP : P st physAvail physExtra slotsAvail slotsExtra)
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 16 = 0) (hptr_64 : ptr.toNat + oldReq ≤ 2 ^ 64)
    (hinfo_ptr : info.ptr = ptr) (hinfo_req : info.reqSize = oldReq)
    (hnew_pos : 1 ≤ newReq) (hnew_max : newReq ≤ Pure.MAX_MALLOC_REQ)
    (hlen_bs : bs.length ≤ oldReq) (hle_grow : oldReq ≤ newReq) (hnewReq_rb0 : rb0.x1.toNat = newReq)
    (hphys_avail : Pure.reallocPhysCost newReq ≤ physAvail)
    (hslots_avail : Pure.reallocSlotsCost newReq ≤ slotsAvail)
    (hf : ReallocFrame rb0 rb) (hx19 : rb.x19 = ptr)
    (hx21 : rb.x21 = BitVec.ofNat 64 newReq) (hx23 : rb.x23 = ptr + BitVec.ofNat 64 oldReq) :
    let sp' := rb0.sp - 0x50#64; let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq); let offset16 := idx * (g.stride / 16) + off
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x260#64)
      (ctx ∗ regsOwn rb ∗ reallocStackFullSep rb0 sp' ∗ ptsTo ptr .full bs ∗
        ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
        ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗ ghostNatMapAuth γ st.allocTable ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
        mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
        protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗
        sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
        ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
        activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
        activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
        groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
        sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
        sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗
        physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra))
      (reallocGrowGenRetPost (MallocngHeapPAt vg R γ pl) γ rb0 ptr bs oldReq physAvail slotsAvail) := by
  intro sp' g remSlack offset16
  have hfold := reassemble_heap_and_block_p_at (vg := vg) (P := P) (γ := γ) (pl := pl)
    (physAvail := physAvail) (slotsAvail := slotsAvail)
    (physExtra := physExtra) (slotsExtra := slotsExtra) (retiredIds := retiredIds)
    hinv hcap hP hgPos hidx hsl hptr hptr_nz hptr_al hptr_64 hinfo_ptr hinfo_req
  dsimp only [g, remSlack, offset16] at hfold ⊢
  apply Reaches.mono_pre ?_
    (step_realloc_fallback_core_260_pqr_at hpl deps hR_mono hcode hdeps_ctx h_malloc h_free
      hsp0 hsp_bound hptr_nz hptr_64 hnew_pos hnew_max hlen_bs hle_grow hnewReq_rb0
      hphys_avail hslots_avail hf hx19 hx21 hx23)
  dsimp only [sp']
  exact transR_fb
    (Entails.trans (sepConj_mono_left _ hfold) (by sep_frame; exact Entails.rfl))
    (pullR_fb (by sep_frame; exact Entails.rfl) (pullR_fb (by sep_frame; exact Entails.rfl)
      (pullR_fb (by sep_frame; exact Entails.rfl) (pullR_fb (by sep_frame; exact Entails.rfl)
        (pullR_fb (by sep_frame; exact Entails.rfl) (pullR_fb (by sep_frame; exact Entails.rfl)
          (pullR_fb (by sep_frame; exact Entails.rfl) (pullR_fb (by sep_frame; exact Entails.rfl)
            (pullR_fb (by sep_frame; exact Entails.rfl) (pullR_fb (by sep_frame; exact Entails.rfl)
              (pullR_fb (by sep_frame; exact Entails.rfl) (pullR_fb (by sep_frame; exact Entails.rfl)
                (pullR_fb (by sep_frame; exact Entails.rfl) (pullR_fb (by sep_frame; exact Entails.rfl)
                  (pullR_fb (by sep_frame; exact Entails.rfl) (pullR_fb (by sep_frame; exact Entails.rfl)
                    (pullR_fb (by sep_frame; exact Entails.rfl) (pullR_fb (by sep_frame; exact Entails.rfl)
                      (pullR_fb (by sep_frame; exact Entails.rfl)
                        (by sep_frame))))))))))))))))))))

end VerifiedLibraries.Mallocng

end
