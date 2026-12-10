/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng.Generated.MallocngAtoms
public import VerifiedLibraries.Mallocng.Proofs.Pure.ReallocSlackPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.ReallocPure
public import VerifiedLibraries.Mallocng.Proofs.Deps
public import VerifiedLibraries.Mallocng.Proofs.Inv
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.Mallocng.Proofs.HeapP
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotFast
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeSlotSep

/-!
# `__libc_realloc` Base Contracts, `p = NULL` Tail-Jump, & Bitfield Helpers (`ReallocBase`)

First spatial proof module for `VerifiedLibraries/Mallocng` `realloc` / `__libc_realloc`:
1. `ReallocStateInvExtra` consolidation invariants (`hsc0_act`, `hlast0_sc`, `hsc48_stride`),
   `MaterializeUninit`, and `memcpyVecPrefixSpec` / `memcpyVecPrefix_ok`.
2. Stack-frame splitting/collapsing helpers (`ReallocFrame`, `reallocStackFullSep`), epilogues
   (`+0x28c`, `+0x294`), and `p == NULL` (`+0x00 .. +0x10 -> +0x5c .. +0x68`) tail-jump.
3. `packMetaFlags`, 4 KiB page-mask, and 32-bit `sxtw` bitfield helpers shared across `realloc`.
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.MuslRust

/-! ## 1. Consolidation Extra Invariants & `memcpyVecPrefixSpec` -/

/-- Extra pure group invariants preserved across `malloc`, `free`, and `realloc` (derived from
    `MallocngStateInv` via `reallocStateInvExtra_of_inv`):
    1. `sc = 0` groups have `activeIdx = lastIdx`,
    2. `sc < 48` single-slot `mmap` groups (`lastIdx = 0`, `0 < mapPages`) satisfy
       `28 ≤ sc ∨ (sc = 27 ∧ mapPages = 1)`,
    3. `sc < 48` groups have `stride < 2 ^ 31` (exact 32-bit `sxtw` on IB slack / negative offset). -/
def ReallocStateInvExtra (st : Pure.MallocngState) : Prop :=
  (∀ g ∈ st.groups, g.sc = 0 → g.activeIdx = g.lastIdx) ∧
  (∀ g ∈ st.groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages →
    (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1))) ∧
  (∀ g ∈ st.groups, g.sc < 48 → g.stride < 2 ^ 31)

theorem reallocStateInvExtra_of_inv {st : Pure.MallocngState} (hinv : Pure.MallocngStateInv st) :
    ReallocStateInvExtra st :=
  ⟨hinv.sc0_active_eq_last, hinv.single_mmap_sc_ge28, hinv.stride_lt_2pow31⟩

theorem ReallocStateInvExtra_init (brk0 : BitVec 64) :
    ReallocStateInvExtra (Pure.MallocngState.empty brk0) :=
  ⟨by intro g hg; simp [Pure.MallocngState.empty] at hg,
   by intro g hg; simp [Pure.MallocngState.empty] at hg,
   by intro g hg; simp [Pure.MallocngState.empty] at hg⟩

theorem ReallocStateInvExtra_inPlaceResize {st : Pure.MallocngState}
    {gPos idx allocId newReq off : Nat}
    (hex : ReallocStateInvExtra st) :
    ReallocStateInvExtra (Pure.inPlaceResizeState st gPos idx allocId newReq off) :=
  ⟨Pure.inPlaceResizeState_sc0_act hex.1,
   Pure.inPlaceResizeState_last0_sc hex.2.1,
   Pure.inPlaceResizeState_sc48_stride hex.2.2⟩

theorem ReallocStateInvExtra_mremapResize {st : Pure.MallocngState}
    {gPos : Nat} {newGroupAddr : BitVec 64} {newPages allocId newReq off : Nat}
    (hgPos : gPos < st.groups.length)
    (hsc63 : (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC)
    (hex : ReallocStateInvExtra st) :
    ReallocStateInvExtra (Pure.mremapResizeState st gPos newGroupAddr newPages allocId newReq off) := by
  have hsc_opt : ∀ g, st.groups[gPos]? = some g → g.sc = Pure.MMAP_SC := by
    intro g hg; rw [List.getElem?_eq_getElem hgPos] at hg; injection hg with hg; subst hg; exact hsc63
  exact ⟨Pure.mremapResizeState_sc0_act hsc_opt hex.1,
         Pure.mremapResizeState_last0_sc hsc_opt hex.2.1,
         Pure.mremapResizeState_sc48_stride hsc_opt hex.2.2⟩

/-- `memcpy(dst, src, copyLen)` contract over a `Vec`-shaped source buffer (`bs` initialized prefix
    followed by `copyLen - bs.length` uninitialized tail bytes) into `ptsToUninit dst copyLen`. -/
def memcpyVecPrefixSpec (bs : List (BitVec 8)) (copyLen : Nat) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜bs.length ≤ copyLen ∧
      rb.x2.toNat = copyLen ∧
      rb.x0.toNat + copyLen ≤ 2 ^ 64 ∧
      rb.x1.toNat + copyLen ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb.x0 copyLen ∗
    ptsTo rb.x1 .full bs ∗
    ptsToUninit (rb.x1 + BitVec.ofNat 64 bs.length) (copyLen - bs.length)
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0⌝ ∗
    ptsTo rb.x0 .full bs ∗
    ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (copyLen - bs.length) ∗
    ptsTo rb.x1 .full bs ∗
    ptsToUninit (rb.x1 + BitVec.ofNat 64 bs.length) (copyLen - bs.length)

#derive_abi_frames memcpyVecPrefixSpec

private theorem bupd_left_sep_r {P Q R : SepProp} (h : P ⊢ |==> Q) : (P ∗ R) ⊢ |==> (Q ∗ R) :=
  Entails.trans (sepConj_mono h Entails.rfl) (bupd_frame_r Q R)

private theorem bupd_both_sep_r {P1 Q1 P2 Q2 : SepProp} (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
  Entails.trans (sepConj_mono h1 h2) (bupd_sepConj Q1 Q2)

theorem maxMallocReqAt_le (vg : VaGranularity) : maxMallocReqAt vg ≤ Pure.MAX_MALLOC_REQ := by
  cases vg <;> decide

/-- Discharges `memcpyVecPrefixSpec` from `deps.memcpy_uninit_ok` + `Reaches.materialize_uninit`
    at arbitrary `VaGranularity` `vg`. -/
theorem memcpyVecPrefix_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (deps : MallocngDepsIfaceAt vg onExit pl)
    (bs : List (BitVec 8)) (copyLen : Nat) :
    AbiCallOk onExit (pl.symAddr "memcpy") deps.Ctx (memcpyVecPrefixSpec bs copyLen) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [memcpyVecPrefixSpec]
  apply Reaches.assert_pure
    (φ := bs.length ≤ copyLen ∧ rb0.x2.toNat = copyLen ∧
      rb0.x0.toNat + copyLen ≤ 2 ^ 64 ∧ rb0.x1.toNat + copyLen ≤ 2 ^ 64)
    (by sep_frame)
  rintro ⟨hlen, hx2, hd_bnd, hs_bnd⟩
  have hpre_mat :
      (deps.Ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 0 ∗
        (⌜bs.length ≤ copyLen ∧ rb0.x2.toNat = copyLen ∧
            rb0.x0.toNat + copyLen ≤ 2 ^ 64 ∧ rb0.x1.toNat + copyLen ≤ 2 ^ 64⌝ ∗
          ptsToUninit rb0.x0 copyLen ∗ ptsTo rb0.x1 .full bs ∗
          ptsToUninit (rb0.x1 + BitVec.ofNat 64 bs.length) (copyLen - bs.length))) ⊢
      (ptsToUninit (rb0.x1 + BitVec.ofNat 64 bs.length) (copyLen - bs.length) ∗
        (deps.Ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 0 ∗
          ptsToUninit rb0.x0 copyLen ∗ ptsTo rb0.x1 .full bs)) := by sep_frame
  refine Reaches.mono_pre hpre_mat ?_
  refine AtomSep.Reaches.materialize_uninit
    (rb0.x1 + BitVec.ofNat 64 bs.length) (copyLen - bs.length) fun tailBs htail => ?_
  have hap_len : bs.length + tailBs.length ≤ 2 ^ 64 := by omega
  have hcall := deps.memcpy_uninit_ok .full (bs ++ tailBs) rb0 0 hsp0 (Nat.le_refl 0)
  have hpre_call :
      (ptsTo (rb0.x1 + BitVec.ofNat 64 bs.length) .full tailBs ∗
        (deps.Ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 0 ∗
          ptsToUninit rb0.x0 copyLen ∗ ptsTo rb0.x1 .full bs)) ⊢
      (deps.Ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 0 ∗
        (memcpyUninitSpec .full (bs ++ tailBs)).pre rb0) := by
    dsimp only [memcpyUninitSpec]; rw [ptsTo_append hap_len, hx2]
    have hp : (bs ++ tailBs).length = copyLen ∧
        rb0.x0.toNat + copyLen ≤ 2 ^ 64 ∧ rb0.x1.toNat + copyLen ≤ 2 ^ 64 :=
      ⟨by simp [List.length_append, htail, hlen], hd_bnd, hs_bnd⟩
    sep_frame
  refine Reaches.bupd_post (Reaches.mono_post (fun pc' => ?_) (Reaches.mono_pre hpre_call hcall))
  dsimp only [memcpyUninitSpec]
  refine Entails.trans (sepConj_mono_right _ (Entails.trans (sepExists_mono fun rb' => ?_) (bupd_sepExists _)))
    (bupd_frame_l _ _)
  rw [ptsTo_append hap_len, ptsTo_append hap_len]
  have hd_u : ptsTo (rb0.x0 + BitVec.ofNat 64 bs.length) .full tailBs ⊢
      |==> ptsToUninit (rb0.x0 + BitVec.ofNat 64 bs.length) (copyLen - bs.length) := by
    rw [← htail]; exact ptsTo_uninit_of_full _ _
  have hs_u : ptsTo (rb0.x1 + BitVec.ofNat 64 bs.length) .full tailBs ⊢
      |==> ptsToUninit (rb0.x1 + BitVec.ofNat 64 bs.length) (copyLen - bs.length) := by
    rw [← htail]; exact ptsTo_uninit_of_full _ _
  have hreord1 :
      (⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp 0 ∗
        ((ptsTo rb0.x0 .full bs ∗ ptsTo (rb0.x0 + BitVec.ofNat 64 bs.length) .full tailBs) ∗
          (ptsTo rb0.x1 .full bs ∗ ptsTo (rb0.x1 + BitVec.ofNat 64 bs.length) .full tailBs) ∗
          ⌜rb'.x0 = rb0.x0⌝)) ⊢
      ((ptsTo (rb0.x0 + BitVec.ofNat 64 bs.length) .full tailBs ∗
          ptsTo (rb0.x1 + BitVec.ofNat 64 bs.length) .full tailBs) ∗
        (⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp 0 ∗
          ⌜rb'.x0 = rb0.x0⌝ ∗ ptsTo rb0.x0 .full bs ∗ ptsTo rb0.x1 .full bs)) := by sep_frame
  refine Entails.trans hreord1 (Entails.trans (bupd_left_sep_r (bupd_both_sep_r hd_u hs_u)) (bupd_mono ?_))
  sep_frame

/-- Discharges `memcpyVecPrefixSpec` from a `.gib64` `MallocngDepsIface`. -/
theorem memcpyVecPrefix_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (deps : MallocngDepsIface onExit pl)
    (bs : List (BitVec 8)) (copyLen : Nat) :
    AbiCallOk onExit (pl.symAddr "memcpy") deps.Ctx (memcpyVecPrefixSpec bs copyLen) :=
  memcpyVecPrefix_ok_at (vg := .gib64) deps.toAtGib64 bs copyLen

/-! ## 2. 80-Byte Stack Frame, Epilogue (`+0x294`), & `p == NULL` Tail-Jump (`+0x00..+0x68`) -/

/-- Register preservation invariant inside `libc_reallocAtom`'s 80-byte (`0x50`) frame
    (`x19..x26` and `x29, x30` are spilled to `[sp', sp' + 0x50)`). -/
structure ReallocFrame (rb0 rb : MachineRegs) : Prop where
  sp_eq : rb.sp = rb0.sp - 0x50#64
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

theorem ReallocFrame.of_call {rb0 rb rb' : MachineRegs}
    (hf : ReallocFrame rb0 rb) (hcs : CalleeSavedPreserved rb rb') :
    ReallocFrame rb0 rb' :=
  ⟨hcs.sp_eq.trans hf.sp_eq, hcs.x27_eq.trans hf.x27_eq, hcs.x28_eq.trans hf.x28_eq,
   hcs.d8_eq.trans hf.d8_eq, hcs.d9_eq.trans hf.d9_eq, hcs.d10_eq.trans hf.d10_eq,
   hcs.d11_eq.trans hf.d11_eq, hcs.d12_eq.trans hf.d12_eq, hcs.d13_eq.trans hf.d13_eq,
   hcs.d14_eq.trans hf.d14_eq, hcs.d15_eq.trans hf.d15_eq⟩

theorem ReallocFrame.of_simd_eq {rb0 rb rb' : MachineRegs}
    (hf : ReallocFrame rb0 rb) (hsp : rb'.sp = rb0.sp - 0x50#64)
    (hx27 : rb'.x27 = rb0.x27) (hx28 : rb'.x28 = rb0.x28) (hsimd : rb'.simd = rb.simd) :
    ReallocFrame rb0 rb' :=
  ⟨hsp, hx27, hx28,
   (congrArg (fun s => s.v8.truncate 64) hsimd).trans hf.d8_eq,
   (congrArg (fun s => s.v9.truncate 64) hsimd).trans hf.d9_eq,
   (congrArg (fun s => s.v10.truncate 64) hsimd).trans hf.d10_eq,
   (congrArg (fun s => s.v11.truncate 64) hsimd).trans hf.d11_eq,
   (congrArg (fun s => s.v12.truncate 64) hsimd).trans hf.d12_eq,
   (congrArg (fun s => s.v13.truncate 64) hsimd).trans hf.d13_eq,
   (congrArg (fun s => s.v14.truncate 64) hsimd).trans hf.d14_eq,
   (congrArg (fun s => s.v15.truncate 64) hsimd).trans hf.d15_eq⟩

/-- Full 80-byte (`0x50`) stack frame of `__libc_realloc` after saving `x29, x30` (`+0x00`),
    `x19, x20` (`+0x10`), `x21, x22` (`+0x20`), `x23, x24` (`+0x30`), and `x25, x26` (`+0x40`),
    together with the remaining `4880`-byte stack budget below `sp' = rb0.sp - 0x50#64`. -/
def reallocStackFullSep (rb0 : MachineRegs) (sp' : BitVec 64) : SepProp :=
  ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
  ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
  ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
  ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
  StackBelow sp' 4880

/-- Generic return postcondition of `reallocGrowSpec` (`stackNeed := 4960`) over `heap`. -/
def reallocGrowGenRetPost (heap : Nat → Nat → SepProp) (γ : GName) (rb0 : MachineRegs)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat)
    (retPc : BitVec 64) : SepProp :=
  ⌜retPc = rb0.x30⌝ ∗
  ∃ₛ rb' : MachineRegs,
    ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
    regsOwn rb' ∗
    StackBelow rb0.sp 4960 ∗
    (reallocGrowSpec heap (MallocngBlock γ) ptr bs oldReq physAvail slotsAvail 4960).post
      rb0 rb'

/-- Granularity-parameterized non-OOM AAPCS64 `malloc(req)` / `__libc_malloc_impl(req)` contract
    (`req ≤ maxMallocReqAt vg`; reduces definitionally to `mallocNonOomSpec` at `.gib64`). -/
def mallocNonOomSpecAt (vg : VaGranularity) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let req := rb.x0.toNat
    ⌜1 ≤ req ∧
      req ≤ maxMallocReqAt vg ∧
      Pure.mallocPhysCost req ≤ physAvail ∧
      Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  post := (mallocNonOomSpec heap block physAvail slotsAvail stackNeed).post

@[simp] theorem mallocNonOomSpecAt_gib64 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (physAvail slotsAvail stackNeed : Nat) :
    mallocNonOomSpecAt .gib64 heap block physAvail slotsAvail stackNeed =
      mallocNonOomSpec heap block physAvail slotsAvail stackNeed := rfl

#derive_abi_frames mallocNonOomSpecAt

/-- Granularity-parameterized non-OOM AAPCS64 `realloc(NULL, req)` contract
    (`req ≤ maxMallocReqAt vg`; reduces definitionally to `reallocNullNonOomSpec` at `.gib64`). -/
def reallocNullNonOomSpecAt (vg : VaGranularity) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let req := rb.x1.toNat
    ⌜rb.x0 = 0#64 ∧
      1 ≤ req ∧
      req ≤ maxMallocReqAt vg ∧
      Pure.mallocPhysCost req ≤ physAvail ∧
      Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  post := (reallocNullNonOomSpec heap block physAvail slotsAvail stackNeed).post

@[simp] theorem reallocNullNonOomSpecAt_gib64 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (physAvail slotsAvail stackNeed : Nat) :
    reallocNullNonOomSpecAt .gib64 heap block physAvail slotsAvail stackNeed =
      reallocNullNonOomSpec heap block physAvail slotsAvail stackNeed := rfl

#derive_abi_frames reallocNullNonOomSpecAt

/-- Granularity-parameterized non-OOM AAPCS64 `realloc(ptr, newReq)` growth contract
    (`newReq ≤ maxMallocReqAt vg`; reduces definitionally to `reallocGrowSpec` at `.gib64`). -/
def reallocGrowSpecAt (vg : VaGranularity) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq : Nat)
    (physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let newReq := rb.x1.toNat
    ⌜rb.x0 = ptr ∧
      ptr ≠ 0#64 ∧
      bs.length ≤ oldReq ∧
      oldReq ≤ newReq ∧
      1 ≤ newReq ∧
      newReq ≤ maxMallocReqAt vg ∧
      Pure.reallocPhysCost newReq ≤ physAvail ∧
      Pure.reallocSlotsCost newReq ≤ slotsAvail⌝ ∗
    ptsTo ptr .full bs ∗
    ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block ptr oldReq ∗
    heap physAvail slotsAvail
  post := (reallocGrowSpec heap block ptr bs oldReq physAvail slotsAvail stackNeed).post

@[simp] theorem reallocGrowSpecAt_gib64 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (bs : List (BitVec 8))
    (oldReq physAvail slotsAvail stackNeed : Nat) :
    reallocGrowSpecAt .gib64 heap block ptr bs oldReq physAvail slotsAvail stackNeed =
      reallocGrowSpec heap block ptr bs oldReq physAvail slotsAvail stackNeed := rfl

#derive_abi_frames reallocGrowSpecAt

/-- Return postcondition of `reallocGrowSpec` / `reallocGrowSpecAt vg` (`stackNeed := 4960`)
    over `MallocngHeapAt vg γ pl`. -/
def reallocGrowRetPostAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement) (rb0 : MachineRegs)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat)
    (retPc : BitVec 64) : SepProp :=
  reallocGrowGenRetPost (MallocngHeapAt vg γ pl) γ rb0 ptr bs oldReq physAvail slotsAvail retPc

/-- Return postcondition of `reallocGrowSpec` (`stackNeed := 4960`) under `AbiCallOk.of_exact_stack`. -/
def reallocGrowRetPost (γ : GName) (pl : LinkPlacement) (rb0 : MachineRegs)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat)
    (retPc : BitVec 64) : SepProp :=
  reallocGrowGenRetPost (MallocngHeap γ pl) γ rb0 ptr bs oldReq physAvail slotsAvail retPc

@[simp] theorem reallocGrowRetPostAt_gib64 :
    reallocGrowRetPostAt .gib64 = reallocGrowRetPost := by
  funext γ pl rb0 ptr bs oldReq pa sa retPc
  unfold reallocGrowRetPostAt reallocGrowRetPost
  rw [MallocngHeapAt_gib64]

theorem reaches_bind_regs_realloc {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (h : ∀ rb' : MachineRegs, rb' = rb → Reaches onExit pc (ctx ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post :=
  h rb rfl

private theorem reaches_swap_stack_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {S ctx R : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ regsOwn rb ∗ (S ∗ R)) post) :
    Reaches onExit pc (S ∗ ctx ∗ regsOwn rb ∗ R) post :=
  Reaches.mono_pre (Entails.of_eq (by ac_rfl)) h

theorem stack80_split_realloc (sp' : BitVec 64) :
    ptsToUninit sp' 80 =
      (ptsToUninit sp' 16 ∗ ptsToUninit (sp' + 0x10#64) 16 ∗ ptsToUninit (sp' + 0x20#64) 16 ∗
        ptsToUninit (sp' + 0x30#64) 16 ∗ ptsToUninit (sp' + 0x40#64) 16) := by
  have h0 : (80 : Nat) = 16 + (16 + (16 + (16 + 16))) := rfl
  rw [h0, ptsToUninit_add (by decide), ptsToUninit_add (by decide),
      ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
  have a1 : (sp' + BitVec.ofNat 64 16) + BitVec.ofNat 64 16 = sp' + 0x20#64 := by rw [BitVec.add_assoc]; rfl
  have a2 : (sp' + 0x20#64) + BitVec.ofNat 64 16 = sp' + 0x30#64 := by rw [BitVec.add_assoc]; rfl
  have a3 : (sp' + 0x30#64) + BitVec.ofNat 64 16 = sp' + 0x40#64 := by rw [BitVec.add_assoc]; rfl
  change (ptsToUninit sp' 16 ∗ (ptsToUninit (sp' + 0x10#64) 16 ∗
    (ptsToUninit ((sp' + BitVec.ofNat 64 16) + BitVec.ofNat 64 16) 16 ∗
      (ptsToUninit (((sp' + BitVec.ofNat 64 16) + BitVec.ofNat 64 16) + BitVec.ofNat 64 16) 16 ∗
        ptsToUninit ((((sp' + BitVec.ofNat 64 16) + BitVec.ofNat 64 16) + BitVec.ofNat 64 16) +
          BitVec.ofNat 64 16) 16)))) = _
  rw [a1, a2, a3]

/-- Shared epilogue `+0x294 .. +0x2a4` (`mov x0, x20; ldp x19..x22; ldp x29, x30, [sp], #0x50; ret`)
    once `x23..x26` have already been restored into `rb`, parameterized over `heap`. -/
theorem step_realloc_epilogue_294_gen {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {heap : Nat → Nat → SepProp}
    {γ : GName} {pl : LinkPlacement} {rb0 rb : MachineRegs}
    {ptr newPtr : BitVec 64} {bs : List (BitVec 8)} {oldReq newReq physAvail slotsAvail : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4960 ≤ rb0.sp.toNat)
    (hf : ReallocFrame rb0 rb) (hx20 : rb.x20 = newPtr)
    (hx23 : rb.x23 = rb0.x23) (hx24 : rb.x24 = rb0.x24)
    (hx25 : rb.x25 = rb0.x25) (hx26 : rb.x26 = rb0.x26)
    (hnewReq : rb0.x1.toNat = newReq) (hptr_nz : newPtr ≠ 0#64) (hptr_al : newPtr.toNat % 16 = 0)
    (hptr_va : newPtr.toNat + newReq ≤ USER_VA_LIMIT) (hptr_64 : newPtr.toNat + newReq ≤ 2 ^ 64) :
    let sp' := rb0.sp - 0x50#64
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x294#64)
      (ctx ∗ regsOwn rb ∗ reallocStackFullSep rb0 sp' ∗
        ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
        MallocngBlock γ newPtr newReq ∗
        heap (physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq)
          (slotsAvail - Pure.reallocSlotsCost newReq))
      (reallocGrowGenRetPost heap γ rb0 ptr bs oldReq physAvail slotsAvail) := by
  intro sp'
  have hsp80 : 80 ≤ rb0.sp.toNat := by omega
  have hsp'_al : sp'.toNat % 16 = 0 := sp_sub80_aligned16 hsp0 hsp80
  have hsp_back : sp' + 80#64 = rb0.sp := by dsimp only [sp']; bv_omega
  have hrb : rb = { rb with sp := sp', x20 := newPtr } := by
    rw [AtomSep.MachineRegs.eta_eq rb, hf.sp_eq, hx20]
  rcases hf with ⟨_, hx27, hx28, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  let tailRes : SepProp :=
    ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
    MallocngBlock γ newPtr newReq ∗
    heap (physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq)
      (slotsAvail - Pure.reallocSlotsCost newReq)
  have hstep :
      Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x294#64)
        (ctx ∗ regsOwn rb ∗ ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
          ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
          ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
          StackBelow sp' 4880 ∗ tailRes)
        (fun retPc => ⌜retPc = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ ⌜rb'.x0 = newPtr⌝ ∗
          StackBelow rb0.sp 4960 ∗ tailRes) := by
    rw [hrb]; sym_steps 4; rw [hsp_back]; dsimp only [sp']; sym_stack_free; sym_ret
  have hpre_eq :
      (ctx ∗ regsOwn rb ∗ reallocStackFullSep rb0 sp' ∗
        ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
        MallocngBlock γ newPtr newReq ∗
        heap (physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq)
          (slotsAvail - Pure.reallocSlotsCost newReq)) =
      (ctx ∗ regsOwn rb ∗ ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
        ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
        StackBelow sp' 4880 ∗ tailRes) := by
    unfold reallocStackFullSep; dsimp only [tailRes]; sep_perm
  rw [hpre_eq]; refine Reaches.mono_post (fun retPc => ?_) hstep
  dsimp only [reallocGrowGenRetPost, reallocGrowSpec, tailRes]; rw [hnewReq]
  refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
  have hex0 :
      (⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ ⌜rb'.x0 = newPtr⌝ ∗ StackBelow rb0.sp 4960 ∗
        (ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
          MallocngBlock γ newPtr newReq ∗
          heap (physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq)
            (slotsAvail - Pure.reallocSlotsCost newReq))) ⊢ ⌜rb'.x0 = newPtr⌝ := by sep_frame
  refine Entails.trans (assert_pure_left hex0) (pure_sepConj_elim_left fun hx0' => ?_)
  rw [hx0']
  have hpure : newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧
      newPtr.toNat + newReq ≤ 2 ^ 64 := ⟨hptr_nz, hptr_al, hptr_va, hptr_64⟩
  sep_frame

theorem step_realloc_epilogue_294_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement} {rb0 rb : MachineRegs}
    {ptr newPtr : BitVec 64} {bs : List (BitVec 8)} {oldReq newReq physAvail slotsAvail : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4960 ≤ rb0.sp.toNat)
    (hf : ReallocFrame rb0 rb) (hx20 : rb.x20 = newPtr)
    (hx23 : rb.x23 = rb0.x23) (hx24 : rb.x24 = rb0.x24)
    (hx25 : rb.x25 = rb0.x25) (hx26 : rb.x26 = rb0.x26)
    (hnewReq : rb0.x1.toNat = newReq) (hptr_nz : newPtr ≠ 0#64) (hptr_al : newPtr.toNat % 16 = 0)
    (hptr_va : newPtr.toNat + newReq ≤ USER_VA_LIMIT) (hptr_64 : newPtr.toNat + newReq ≤ 2 ^ 64) :
    let sp' := rb0.sp - 0x50#64
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x294#64)
      (ctx ∗ regsOwn rb ∗ reallocStackFullSep rb0 sp' ∗
        ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
        MallocngBlock γ newPtr newReq ∗
        MallocngHeapAt vg γ pl (physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq)
          (slotsAvail - Pure.reallocSlotsCost newReq))
      (reallocGrowRetPostAt vg γ pl rb0 ptr bs oldReq physAvail slotsAvail) :=
  step_realloc_epilogue_294_gen hcode hsp0 hsp_bound hf hx20 hx23 hx24 hx25 hx26
    hnewReq hptr_nz hptr_al hptr_va hptr_64

theorem step_realloc_epilogue_294 {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement} {rb0 rb : MachineRegs}
    {ptr newPtr : BitVec 64} {bs : List (BitVec 8)} {oldReq newReq physAvail slotsAvail : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4960 ≤ rb0.sp.toNat)
    (hf : ReallocFrame rb0 rb) (hx20 : rb.x20 = newPtr)
    (hx23 : rb.x23 = rb0.x23) (hx24 : rb.x24 = rb0.x24)
    (hx25 : rb.x25 = rb0.x25) (hx26 : rb.x26 = rb0.x26)
    (hnewReq : rb0.x1.toNat = newReq) (hptr_nz : newPtr ≠ 0#64) (hptr_al : newPtr.toNat % 16 = 0)
    (hptr_va : newPtr.toNat + newReq ≤ USER_VA_LIMIT) (hptr_64 : newPtr.toNat + newReq ≤ 2 ^ 64) :
    let sp' := rb0.sp - 0x50#64
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x294#64)
      (ctx ∗ regsOwn rb ∗ reallocStackFullSep rb0 sp' ∗
        ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
        MallocngBlock γ newPtr newReq ∗
        MallocngHeap γ pl (physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq)
          (slotsAvail - Pure.reallocSlotsCost newReq))
      (reallocGrowRetPost γ pl rb0 ptr bs oldReq physAvail slotsAvail) :=
  step_realloc_epilogue_294_gen hcode hsp0 hsp_bound hf hx20 hx23 hx24 hx25 hx26
    hnewReq hptr_nz hptr_al hptr_va hptr_64

/-- Epilogue from `+0x28c .. +0x2a4` (`ldp x23, x24, [sp, #0x30]; ldp x25, x26, [sp, #0x40]` -> `+0x294`),
    parameterized over `heap`. -/
theorem step_realloc_epilogue_28c_gen {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {heap : Nat → Nat → SepProp}
    {γ : GName} {pl : LinkPlacement} {rb0 rb : MachineRegs}
    {ptr newPtr : BitVec 64} {bs : List (BitVec 8)} {oldReq newReq physAvail slotsAvail : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4960 ≤ rb0.sp.toNat)
    (hf : ReallocFrame rb0 rb) (hx20 : rb.x20 = newPtr)
    (hnewReq : rb0.x1.toNat = newReq) (hptr_nz : newPtr ≠ 0#64) (hptr_al : newPtr.toNat % 16 = 0)
    (hptr_va : newPtr.toNat + newReq ≤ USER_VA_LIMIT) (hptr_64 : newPtr.toNat + newReq ≤ 2 ^ 64) :
    let sp' := rb0.sp - 0x50#64
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x28c#64)
      (ctx ∗ regsOwn rb ∗ reallocStackFullSep rb0 sp' ∗
        ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
        MallocngBlock γ newPtr newReq ∗
        heap (physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq)
          (slotsAvail - Pure.reallocSlotsCost newReq))
      (reallocGrowGenRetPost heap γ rb0 ptr bs oldReq physAvail slotsAvail) := by
  intro sp'
  have hsp80 : 80 ≤ rb0.sp.toNat := by omega
  have hsp'_al : sp'.toNat % 16 = 0 := sp_sub80_aligned16 hsp0 hsp80
  have hsp_lt : sp'.toNat + 80 ≤ 2 ^ 64 := by
    have := rb0.sp.isLt
    have hsp'_eq : sp'.toNat = rb0.sp.toNat - 80 := by
      dsimp only [sp']; rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 80 ≤ rb0.sp.toNat; omega))]; rfl
    omega
  have hregs : regsOwn rb = regsOwn { rb with sp := sp', x20 := newPtr } := by
    congr 1; rw [AtomSep.MachineRegs.eta_eq rb, hf.sp_eq, hx20]
  unfold reallocStackFullSep
  rw [hregs]; sym_steps 2
  refine reaches_bind_regs_realloc fun rb1 hrb1 => ?_
  have hf1 : ReallocFrame rb0 rb1 :=
    ReallocFrame.of_simd_eq hf (by rw [hrb1]) (by rw [hrb1]; exact hf.x27_eq)
      (by rw [hrb1]; exact hf.x28_eq) (by rw [hrb1])
  refine Reaches.mono_pre ?_
    (step_realloc_epilogue_294_gen hcode hsp0 hsp_bound hf1 (by rw [hrb1])
      (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
      hnewReq hptr_nz hptr_al hptr_va hptr_64)
  unfold reallocStackFullSep; dsimp only [sp']; sep_frame

theorem step_realloc_epilogue_28c_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement} {rb0 rb : MachineRegs}
    {ptr newPtr : BitVec 64} {bs : List (BitVec 8)} {oldReq newReq physAvail slotsAvail : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4960 ≤ rb0.sp.toNat)
    (hf : ReallocFrame rb0 rb) (hx20 : rb.x20 = newPtr)
    (hnewReq : rb0.x1.toNat = newReq) (hptr_nz : newPtr ≠ 0#64) (hptr_al : newPtr.toNat % 16 = 0)
    (hptr_va : newPtr.toNat + newReq ≤ USER_VA_LIMIT) (hptr_64 : newPtr.toNat + newReq ≤ 2 ^ 64) :
    let sp' := rb0.sp - 0x50#64
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x28c#64)
      (ctx ∗ regsOwn rb ∗ reallocStackFullSep rb0 sp' ∗
        ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
        MallocngBlock γ newPtr newReq ∗
        MallocngHeapAt vg γ pl (physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq)
          (slotsAvail - Pure.reallocSlotsCost newReq))
      (reallocGrowRetPostAt vg γ pl rb0 ptr bs oldReq physAvail slotsAvail) :=
  step_realloc_epilogue_28c_gen hcode hsp0 hsp_bound hf hx20 hnewReq hptr_nz hptr_al hptr_va hptr_64

theorem step_realloc_epilogue_28c {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement} {rb0 rb : MachineRegs}
    {ptr newPtr : BitVec 64} {bs : List (BitVec 8)} {oldReq newReq physAvail slotsAvail : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4960 ≤ rb0.sp.toNat)
    (hf : ReallocFrame rb0 rb) (hx20 : rb.x20 = newPtr)
    (hnewReq : rb0.x1.toNat = newReq) (hptr_nz : newPtr ≠ 0#64) (hptr_al : newPtr.toNat % 16 = 0)
    (hptr_va : newPtr.toNat + newReq ≤ USER_VA_LIMIT) (hptr_64 : newPtr.toNat + newReq ≤ 2 ^ 64) :
    let sp' := rb0.sp - 0x50#64
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x28c#64)
      (ctx ∗ regsOwn rb ∗ reallocStackFullSep rb0 sp' ∗
        ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
        MallocngBlock γ newPtr newReq ∗
        MallocngHeap γ pl (physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq)
          (slotsAvail - Pure.reallocSlotsCost newReq))
      (reallocGrowRetPost γ pl rb0 ptr bs oldReq physAvail slotsAvail) :=
  step_realloc_epilogue_28c_gen hcode hsp0 hsp_bound hf hx20 hnewReq hptr_nz hptr_al hptr_va hptr_64

/-- Atom-level `AbiCallOk` proof for `libc_reallocAtom` when `p == NULL` (`rb.x0 = 0#64`)
    at arbitrary `VaGranularity` `vg`, stepping `+0x00 .. +0x10 -> +0x5c .. +0x68` and
    tail-jumping to `__libc_malloc_impl`. -/
theorem libc_realloc_null_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) (hpl : MallocngPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (h_malloc : AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpecAt vg heap block physAvail slotsAvail 4880)) :
    AbiCallOk onExit (pl.atomAddr libc_reallocAtom.id) ctx
      (reallocNullNonOomSpecAt vg heap block physAvail slotsAvail 4960) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [reallocNullNonOomSpecAt, reallocNullNonOomSpec]
  apply Reaches.dupl_pers
  apply Reaches.assert_pure
    (φ := rb0.x0 = 0#64 ∧ 1 ≤ rb0.x1.toNat ∧ rb0.x1.toNat ≤ maxMallocReqAt vg ∧
      Pure.mallocPhysCost rb0.x1.toNat ≤ physAvail ∧ Pure.mallocSlotsCost rb0.x1.toNat ≤ slotsAvail)
    (by sep_frame)
  rintro ⟨hx0_null, hreq_lo, hreq_hi, hphys, hslots⟩
  rw [stackBelow_split_bottom (Nat.le_refl 4960)]
  apply Reaches.assert_pure (φ := 4960 ≤ rb0.sp.toNat) (by sep_frame); intro hsp4960
  rw [← stackBelow_split_bottom (Nat.le_refl 4960)]; sym_stack_alloc 0x50
  have hsp80 : 80 ≤ rb0.sp.toNat := by omega
  have hsp'_al : (rb0.sp - 80#64).toNat % 16 = 0 := sp_sub80_aligned16 hsp0 hsp80
  have hsp_restore : (rb0.sp - 80#64) + 80#64 = rb0.sp := by bv_omega
  have hpre :
      (StackBelow (rb0.sp - 80#64) 4880 ∗ ptsToUninit (rb0.sp - 80#64) 80 ∗ ctx ∗ ctx ∗ regsOwn rb0 ∗
        ⌜rb0.x0 = 0#64 ∧ 1 ≤ rb0.x1.toNat ∧ rb0.x1.toNat ≤ maxMallocReqAt vg ∧
          Pure.mallocPhysCost rb0.x1.toNat ≤ physAvail ∧ Pure.mallocSlotsCost rb0.x1.toNat ≤ slotsAvail⌝ ∗
        heap physAvail slotsAvail) ⊢
      (ctx ∗ regsOwn rb0 ∗ ptsToUninit (rb0.sp - 80#64) 80 ∗
        StackBelow (rb0.sp - 80#64) 4880 ∗ heap physAvail slotsAvail) := by sep_frame
  refine Reaches.mono_pre hpre ?_
  rw [stack80_split_realloc (rb0.sp - 80#64)]
  have hregs0 : regsOwn rb0 = regsOwn { etaRegs rb0 with x0 := 0#64 } := by
    congr 1; rw [etaRegs_eq rb0]; dsimp only [etaRegs]; rw [hx0_null]
  rw [hregs0]; dsimp only [etaRegs]; sym_steps 8; try rw [hsp_restore]
  sym_stack_free
  refine reaches_swap_stack_ctx (reaches_bind_regs_realloc fun rb1 hrb1 => ?_)
  have hx0_1 : rb1.x0 = rb0.x1 := by rw [hrb1]
  have hsp_1 : rb1.sp = rb0.sp := by rw [hrb1]
  have hx30_1 : rb1.x30 = rb0.x30 := by rw [hrb1]
  have hcs_1 : CalleeSavedPreserved rb0 rb1 := by
    rw [hrb1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hpre_tail :
      (ctx ∗ regsOwn rb1 ∗ (StackBelow rb0.sp 4960 ∗ heap physAvail slotsAvail)) ⊢
      (ctx ∗ regsOwn rb1 ∗ StackBelow rb1.sp 4960 ∗
        (mallocNonOomSpecAt vg heap block physAvail slotsAvail 4880).pre rb1 ∗ emp) := by
    dsimp only [mallocNonOomSpecAt]; rw [hsp_1, hx0_1]
    have hp : 1 ≤ rb0.x1.toNat ∧ rb0.x1.toNat ≤ maxMallocReqAt vg ∧
        Pure.mallocPhysCost rb0.x1.toNat ≤ physAvail ∧ Pure.mallocSlotsCost rb0.x1.toNat ≤ slotsAvail :=
      ⟨hreq_lo, hreq_hi, hphys, hslots⟩
    sep_frame
  refine Reaches.mono_pre hpre_tail ?_
  refine step_atom_tail_jump26_conseq (atom := libc_reallocAtom) (pl := pl) (off := 0x68)
    (rb0 := rb0) (rb := rb1) (cap := 4960)
    (spec := mallocNonOomSpecAt vg heap block physAvail slotsAvail 4880)
    (R := emp) hcode rfl rfl rfl rfl (by decide) (by decide) hx30_1 hcs_1
    (by rw [hsp_1]; exact hsp0) (by dsimp [mallocNonOomSpecAt]; decide)
    (by simp [LinkPlacement.callTarget, hpl.ven_lr_mi1, LinkPlacement.targetBase]; exact h_malloc)
    fun rb' _hcs' => ?_
  dsimp only [mallocNonOomSpecAt, mallocNonOomSpec]; rw [hsp_1, hx0_1]; sep_frame

/-- Atom-level `AbiCallOk` proof for `libc_reallocAtom` when `p == NULL` (`rb.x0 = 0#64`),
    stepping `+0x00 .. +0x10 -> +0x5c .. +0x68` and tail-jumping to `__libc_malloc_impl`. -/
theorem libc_realloc_null_atom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) (hpl : MallocngPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (h_malloc : AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpec heap block physAvail slotsAvail 4880)) :
    AbiCallOk onExit (pl.atomAddr libc_reallocAtom.id) ctx
      (reallocNullNonOomSpec heap block physAvail slotsAvail 4960) :=
  libc_realloc_null_atom_ok_at (vg := .gib64) heap block physAvail slotsAvail hpl hcode h_malloc

/-! ## 3. `packMetaFlags` Bitfield Helpers & `p ≠ NULL` `get_meta` (`+0x00 .. +0x158`) -/

theorem realloc_ptsToU64_eq_u8_rest (addr : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsToU64 addr dq v =
      (ptsToU8 addr dq (v.extractLsb' 0 8) ∗ ptsTo (addr + 1#64) dq ((leBytes64 v).drop 1)) := by
  have heq : leBytes64 v = [v.extractLsb' 0 8] ++ (leBytes64 v).drop 1 := rfl
  have happ := ptsTo_append (addr := addr) (dq := dq) (bs1 := [v.extractLsb' 0 8])
    (bs2 := (leBytes64 v).drop 1) (by simp)
  dsimp only [ptsToU64, ptsToU8]; rw [heq, happ]; rfl

theorem realloc_ptsToU64_eq_u16_rest (addr : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsToU64 addr dq v =
      (ptsToU16 addr dq (v.extractLsb' 0 16) ∗ ptsTo (addr + 2#64) dq ((leBytes64 v).drop 2)) := by
  have hb0 : (v.extractLsb' 0 16).extractLsb' 0 8 = v.extractLsb' 0 8 := by ext i hi; simp
  have hb1 : (v.extractLsb' 0 16).extractLsb' 8 8 = v.extractLsb' 8 8 := by ext i hi; simp
  have heq : leBytes64 v = leBytes16 (v.extractLsb' 0 16) ++ (leBytes64 v).drop 2 := by
    dsimp only [leBytes64, leBytes16, List.drop]; rw [hb0, hb1]; rfl
  have happ := ptsTo_append (addr := addr) (dq := dq) (bs1 := leBytes16 (v.extractLsb' 0 16))
    (bs2 := (leBytes64 v).drop 2) (by simp [leBytes16])
  dsimp only [ptsToU64, ptsToU16]; rw [heq, happ]; rfl

private theorem pow2_mono_r (a b : Nat) (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) h

private theorem getLsbD_ofNat_false_r {w x i : Nat} (hx : x < 2 ^ i) :
    (BitVec.ofNat w x).getLsbD i = false := by
  rw [BitVec.getLsbD_ofNat]
  by_cases hi : i < w
  · simp only [hi, decide_true, Bool.true_and, Nat.testBit_lt_two_pow hx]
  · simp [hi]

theorem realloc_packMetaFlags_lo8_and1f {lastIdx sc mapPages : Nat} {freeable : Bool}
    (hlast : lastIdx < 32) :
    (BitVec.zeroExtend 64
      ((Pure.packMetaFlags lastIdx freeable sc mapPages).extractLsb' 0 8)) &&& 0x1f#64 =
      BitVec.ofNat 64 lastIdx := by
  unfold Pure.packMetaFlags; rw [Nat.mod_eq_of_lt hlast]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true,
    Bool.true_and, BitVec.getLsbD_extractLsb', Nat.zero_add]
  by_cases hi5 : i < 5
  · have hi8 : i < 8 := by omega
    have h31 : (0x1f#64 : BitVec 64).getLsbD i = true := by revert hi5; decide +revert
    have hfr : (if freeable then (0x20#64 : BitVec 64) else 0#64).getLsbD i = false := by
      cases freeable <;> (revert hi5; decide +revert)
    simp only [hi8, hi, h31, hfr, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      show i < 6 by omega, show i < 12 by omega, decide_true, Bool.not_true, Bool.true_and,
      Bool.false_and, Bool.and_true, Bool.or_false]
  · have h31 : (0x1f#64 : BitVec 64).getLsbD i = false :=
      getLsbD_ofNat_false_r (Nat.lt_of_lt_of_le (by decide : 31 < 2 ^ 5) (pow2_mono_r 5 i (by omega)))
    have hli : (BitVec.ofNat 64 lastIdx).getLsbD i = false :=
      getLsbD_ofNat_false_r (Nat.lt_of_lt_of_le (show lastIdx < 2 ^ 5 by omega) (pow2_mono_r 5 i (by omega)))
    simp only [h31, hli, Bool.and_false]

theorem realloc_packMetaFlags_and_hi52 {lastIdx sc mapPages : Nat} {freeable : Bool}
    (hmp : mapPages < 2 ^ 52) :
    (Pure.packMetaFlags lastIdx freeable sc mapPages) &&& 0xfffffffffffff000#64 =
      BitVec.ofNat 64 (mapPages * 4096) := by
  have hsh : (BitVec.ofNat 64 mapPages <<< 12) = BitVec.ofNat 64 (mapPages * 4096) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt (by omega : mapPages < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : mapPages * 4096 < 2 ^ 64)]; omega
  rw [← hsh]; unfold Pure.packMetaFlags; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases hi12 : i < 12
  · have hmask : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = false := by revert hi12; decide +revert
    simp only [hmask, hi12, decide_true, Bool.not_true, Bool.false_and, Bool.and_false]
  · have hmask : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = true := by revert hi12 hi; decide +revert
    have hli : (BitVec.ofNat 64 (lastIdx % 32)).getLsbD i = false :=
      getLsbD_ofNat_false_r (Nat.lt_of_lt_of_le (show lastIdx % 32 < 2 ^ 5 by omega) (pow2_mono_r 5 i (by omega)))
    have hfr : (if freeable then (0x20#64 : BitVec 64) else 0#64).getLsbD i = false := by
      cases freeable; · simp
      · simp only [↓reduceIte]; exact getLsbD_ofNat_false_r (Nat.lt_of_lt_of_le (by decide : 32 < 2 ^ 12) (pow2_mono_r 12 i (by omega)))
    have hsc6 : (BitVec.ofNat 64 (sc % 64)).getLsbD (i - 6) = false :=
      getLsbD_ofNat_false_r (Nat.lt_of_lt_of_le (show sc % 64 < 2 ^ 6 by omega) (pow2_mono_r 6 (i - 6) (by omega)))
    simp only [hmask, hi12, hli, hfr, hsc6, show ¬(i < 6) by omega, decide_false, Bool.not_false,
      Bool.true_and, Bool.and_true, Bool.false_or]

theorem realloc_packMetaFlags_lo16_ubfx6 {lastIdx sc mapPages : Nat} {freeable : Bool}
    (hsc : sc < 64) :
    ((BitVec.zeroExtend 64
      ((Pure.packMetaFlags lastIdx freeable sc mapPages).extractLsb' 0 16)) >>> 6) &&& 0x3f#64 =
      BitVec.ofNat 64 sc := by
  unfold Pure.packMetaFlags; rw [Nat.mod_eq_of_lt hsc]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.zeroExtend,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', Nat.zero_add]
  by_cases hi6 : i < 6
  · have h63 : (0x3f#64 : BitVec 64).getLsbD i = true := by revert hi6; decide +revert
    have hli : (BitVec.ofNat 64 (lastIdx % 32)).getLsbD (6 + i) = false :=
      getLsbD_ofNat_false_r (Nat.lt_of_lt_of_le (show lastIdx % 32 < 2 ^ 5 by omega) (pow2_mono_r 5 (6 + i) (by omega)))
    have hfr : (if freeable then (0x20#64 : BitVec 64) else 0#64).getLsbD (6 + i) = false := by
      cases freeable; · simp
      · simp only [↓reduceIte]; exact getLsbD_ofNat_false_r (Nat.lt_of_lt_of_le (by decide : 32 < 2 ^ 6) (pow2_mono_r 6 (6 + i) (by omega)))
    simp only [show 6 + i < 64 by omega, show 6 + i < 16 by omega, h63, hli, hfr, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, show ¬(6 + i < 6) by omega, show 6 + i < 12 by omega, show 6 + i - 6 = i by omega,
      decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.false_or, Bool.or_false]
  · have h63 : (0x3f#64 : BitVec 64).getLsbD i = false :=
      getLsbD_ofNat_false_r (Nat.lt_of_lt_of_le (by decide : 63 < 2 ^ 6) (pow2_mono_r 6 i (by omega)))
    have hsc_hi : (BitVec.ofNat 64 sc).getLsbD i = false :=
      getLsbD_ofNat_false_r (Nat.lt_of_lt_of_le (show sc < 2 ^ 6 by omega) (pow2_mono_r 6 i (by omega)))
    simp only [h63, hsc_hi, Bool.and_false]

theorem realloc_packMetaFlags_lo16_and_fc0 {lastIdx mapPages : Nat} {freeable : Bool} :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 ((Pure.packMetaFlags lastIdx freeable 63 mapPages).extractLsb' 0 16)) &&&
        0xfc0#32) = 0xfc0#64 := by
  unfold Pure.packMetaFlags
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    BitVec.getLsbD_extractLsb', Nat.zero_add]
  by_cases hi12 : i < 12
  · by_cases hi6 : i < 6
    · have hm : (0xfc0#32 : BitVec 32).getLsbD i = false := by revert hi6; decide +revert
      have hm64 : (0xfc0#64 : BitVec 64).getLsbD i = false := by revert hi6; decide +revert
      simp only [hi, show i < 32 by omega, hm, hm64, decide_true, Bool.true_and, Bool.and_false]
    · have hm : (0xfc0#32 : BitVec 32).getLsbD i = true := by revert hi6 hi12; decide +revert
      have hm64 : (0xfc0#64 : BitVec 64).getLsbD i = true := by revert hi6 hi12; decide +revert
      have h63 : (BitVec.ofNat 64 (63 % 64)).getLsbD (i - 6) = true := by revert hi6 hi12; decide +revert
      simp only [hi, show i < 32 by omega, show i < 16 by omega, show ¬(i < 6) by omega, hi12,
        hm, hm64, h63, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.and_true, Bool.or_true, Bool.true_or]
  · have hm64 : (0xfc0#64 : BitVec 64).getLsbD i = false :=
      getLsbD_ofNat_false_r (Nat.lt_of_lt_of_le (by decide : 0xfc0 < 2 ^ 12) (pow2_mono_r 12 i (by omega)))
    by_cases hi32 : i < 32
    · have hm32 : (0xfc0#32 : BitVec 32).getLsbD i = false :=
        getLsbD_ofNat_false_r (Nat.lt_of_lt_of_le (by decide : 0xfc0 < 2 ^ 12) (pow2_mono_r 12 i (by omega)))
      simp only [hi, hi32, hm32, hm64, decide_true, Bool.true_and, Bool.and_false]
    · simp only [hi, hi32, hm64, decide_true, decide_false, Bool.true_and, Bool.false_and]

theorem realloc_and_page_mask (v : BitVec 64) :
    v &&& 0xfffffffffffff000#64 = BitVec.ofNat 64 ((v.toNat / 4096) * 4096) := by
  have hsh : v &&& 0xfffffffffffff000#64 = (v >>> 12) <<< 12 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases hi12 : i < 12
    · have hm : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = false := by revert hi12; decide +revert
      simp only [hm, hi12, decide_true, Bool.and_false, Bool.not_true, Bool.false_and]
    · have hm : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = true := by revert hi12 hi; decide +revert
      simp only [hm, hi12, hi, show 12 + (i - 12) = i by omega,
        decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.and_true]
  rw [hsh]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, BitVec.toNat_ofNat]

theorem realloc_page_and_of_lt4096 {base : BitVec 64} {d : Nat}
    (hal : base.toNat % 4096 = 0) (_hbnd : base.toNat + 4096 ≤ 2 ^ 64) (hd : d < 4096) :
    (base + BitVec.ofNat 64 d) &&& 0xfffffffffffff000#64 = base := by
  rw [realloc_and_page_mask]; apply BitVec.eq_of_toNat_eq
  have hadd : (base + BitVec.ofNat 64 d).toNat = base.toNat + d := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + d < 2 ^ 64)]
  rw [hadd, show (base.toNat + d) / 4096 * 4096 = base.toNat by omega,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt base.isLt]

def realloc_sbfmSxtw64 (v : BitVec 64) : BitVec 64 :=
  v &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
    (if v.getLsbD 31 = true then 0xffffffffffffffff#64 else 0#64) &&&
      ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)

theorem realloc_sbfmSxtw64_ofNat_lt2p31 {n : Nat} (hn : n < 2 ^ 31) :
    realloc_sbfmSxtw64 (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  unfold realloc_sbfmSxtw64; rw [getLsbD_ofNat_false_r hn]
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_and, BitVec.or_zero]
  apply BitVec.eq_of_toNat_eq; change (n % 2 ^ 64 &&& 4294967295) = n % 2 ^ 64
  rw [Nat.and_two_pow_sub_one_eq_mod _ 32, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]

theorem realloc_sxtw32_lsl1_ofNat {n : Nat} (hn : n < 48) :
    ((BitVec.ofNat 64 n).truncate 32).signExtend 64 <<< 1 = BitVec.ofNat 64 (2 * n) := by
  have htr : (BitVec.ofNat 64 n).truncate 32 = BitVec.ofNat 32 n := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
  have hse : (BitVec.ofNat 32 n).signExtend 64 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_signExtend]
    have hmsb : (BitVec.ofNat 32 n).msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt]; simp [Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]; omega
    simp [hmsb, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32), Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  rw [htr, hse]; apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 * n < 2 ^ 64)]; omega

end VerifiedLibraries.Mallocng

end
