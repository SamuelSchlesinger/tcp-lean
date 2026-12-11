/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.Mallocng.Proofs.Pure.Constants
public import VerifiedLibraries.Mallocng.Proofs.Pure.Model

/-!
# Existential Non-OOM `mallocng` Allocator Interface (`VerifiedLibraries.Mallocng.Proofs.Iface`)

Exports the abstract `MallocngIface onExit pl` bundle with opaque spatial predicates:
- `Ctx : SepProp` (`[SepPersistent Ctx]`), hiding all `mallocng` code atoms, `.rodata` size-class
  and De Bruijn tables, `MuslAllocDepsIface.Ctx`, and persistent `__libc` / `AT_RANDOM` context,
- `Heap (physAvail slotsAvail : Nat) : SepProp`, threading physical-byte and `VMA`-slot budgets
  across arbitrary sequences of slotted (`< 131,052` B) and individual-`mmap` (`≥ 131,052` B, up to
  `20 GiB`) allocations, `realloc`s, and `munmap`-refunding `free`s,
- `Block (ptr : BitVec 64) (reqSize : Nat) : SepProp`, kept **strictly separate** from caller
  payload ownership (`ptsTo ptr .full bs` / `ptsToUninit ptr reqSize`) so callers read and write
  heap buffers directly with `sym_step` without ever unfolding `Block`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. Budget-Aware Non-OOM AAPCS64 Allocator `AbiSpec`s -/

/-- Non-OOM AAPCS64 `malloc(req)` / `__libc_malloc_impl(req)` contract (`oom := False` under
    `Pure.mallocPhysCost req ≤ physAvail` and `Pure.mallocSlotsCost req ≤ slotsAvail`):
    returns a non-null 16-byte-aligned pointer `ptr` with fresh `ptsToUninit ptr req` separated
    from `block ptr req`. -/
def mallocNonOomSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let req := rb.x0.toNat
    ⌜1 ≤ req ∧
      req ≤ Pure.MAX_MALLOC_REQ ∧
      Pure.mallocPhysCost req ≤ physAvail ∧
      Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  post := fun rb rb' =>
    let req := rb.x0.toNat
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧
      ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧
      ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗
    block ptr req ∗
    heap (physAvail - Pure.mallocPhysCost req) (slotsAvail - Pure.mallocSlotsCost req)

#derive_abi_frames mallocNonOomSpec

/-- Non-OOM AAPCS64 `realloc(NULL, req)` contract (`rb.x0 = 0#64`), delegating to `malloc(req)`. -/
def reallocNullNonOomSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let req := rb.x1.toNat
    ⌜rb.x0 = 0#64 ∧
      1 ≤ req ∧
      req ≤ Pure.MAX_MALLOC_REQ ∧
      Pure.mallocPhysCost req ≤ physAvail ∧
      Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  post := fun rb rb' =>
    let req := rb.x1.toNat
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧
      ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧
      ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗
    block ptr req ∗
    heap (physAvail - Pure.mallocPhysCost req) (slotsAvail - Pure.mallocSlotsCost req)

#derive_abi_frames reallocNullNonOomSpec

/-- Non-OOM AAPCS64 `realloc(ptr, newReq)` growth contract (`oldReq ≤ newReq`, `ptr ≠ 0#64`) over
    a `Vec`-shaped buffer (`bs.length ≤ oldReq` initialized prefix + `oldReq - bs.length` uninit
    tail), preserving `bs` across in-place growth, `mremap(MREMAP_MAYMOVE)`, and `malloc+memcpy+free`
    while crediting `Pure.freePhysRefund oldReq` back to the physical budget! -/
def reallocGrowSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq : Nat)
    (physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let newReq := rb.x1.toNat
    ⌜rb.x0 = ptr ∧
      ptr ≠ 0#64 ∧
      bs.length ≤ oldReq ∧
      oldReq ≤ newReq ∧
      1 ≤ newReq ∧
      newReq ≤ Pure.MAX_MALLOC_REQ ∧
      Pure.reallocPhysCost newReq ≤ physAvail ∧
      Pure.reallocSlotsCost newReq ≤ slotsAvail⌝ ∗
    ptsTo ptr .full bs ∗
    ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block ptr oldReq ∗
    heap physAvail slotsAvail
  post := fun rb rb' =>
    let newReq := rb.x1.toNat
    let newPtr := rb'.x0
    ⌜newPtr ≠ 0#64 ∧
      newPtr.toNat % 16 = 0 ∧
      newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧
      newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
    ptsTo newPtr .full bs ∗
    ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
    block newPtr newReq ∗
    heap (physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq)
      (slotsAvail - Pure.reallocSlotsCost newReq)

#derive_abi_frames reallocGrowSpec

/-- Specialized `realloc(ptr, newReq)` contract for a fully initialized buffer (`bs.length = oldReq`). -/
def reallocFullSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let newReq := rb.x1.toNat
    ⌜rb.x0 = ptr ∧
      ptr ≠ 0#64 ∧
      bs.length ≤ newReq ∧
      1 ≤ newReq ∧
      newReq ≤ Pure.MAX_MALLOC_REQ ∧
      Pure.reallocPhysCost newReq ≤ physAvail ∧
      Pure.reallocSlotsCost newReq ≤ slotsAvail⌝ ∗
    ptsTo ptr .full bs ∗
    block ptr bs.length ∗
    heap physAvail slotsAvail
  post := fun rb rb' =>
    let newReq := rb.x1.toNat
    let newPtr := rb'.x0
    ⌜newPtr ≠ 0#64 ∧
      newPtr.toNat % 16 = 0 ∧
      newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧
      newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
    ptsTo newPtr .full bs ∗
    ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
    block newPtr newReq ∗
    heap (physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund bs.length)
      (slotsAvail - Pure.reallocSlotsCost newReq)

#derive_abi_frames reallocFullSpec

/-- AAPCS64 `free(NULL)` contract (`rb.x0 = 0#64`), preserving `(physAvail, slotsAvail)`. -/
def freeNullBudgetSpec (heap : Nat → Nat → SepProp)
    (physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜rb.x0 = 0#64⌝ ∗ heap physAvail slotsAvail
  post := fun _rb _rb' => heap physAvail slotsAvail

#derive_abi_frames freeNullBudgetSpec

/-- AAPCS64 `free(ptr)` contract for a non-null block `(ptr, req)`, refunding
    `Pure.freePhysRefund req` physical bytes (`pageAlignUp (req + 20)` on individual `mmap`
    allocations `req ≥ 131,052`) back into `heap`! -/
def freeBlockBudgetSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗
    ptsToUninit ptr req ∗
    block ptr req ∗
    heap physAvail slotsAvail
  post := fun _rb _rb' =>
    heap (physAvail + Pure.freePhysRefund req) slotsAvail

#derive_abi_frames freeBlockBudgetSpec

/-- Unified `free(p)` contract accepting either `p = 0#64` (`refund = 0`) or a valid block
    `(p, req)` (`refund = Pure.freePhysRefund req`). -/
def freeBudgetSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (refund physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    heap physAvail slotsAvail ∗
    ((⌜rb.x0 = 0#64 ∧ refund = 0⌝) ∨ₛ
      (∃ₛ req, ⌜rb.x0 ≠ 0#64 ∧ refund = Pure.freePhysRefund req⌝ ∗
        ptsToUninit rb.x0 req ∗ block rb.x0 req))
  post := fun _rb _rb' =>
    heap (physAvail + refund) slotsAvail

#derive_abi_frames freeBudgetSpec

/-! ## 2. Existential `MallocngIface` Bundle -/

/-- Existential `mallocng` allocator interface hiding all internal `mallocng` state, code/data
    atoms, and ghost allocation table behind `Ctx`, `Heap`, and `Block`. -/
structure MallocngIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  Heap : Nat → Nat → SepProp
  HeapCore : Nat → Nat → SepProp
  Block : BitVec 64 → Nat → SepProp
  heap_eq_errno_sep : ∀ physAvail slotsAvail : Nat,
    Heap physAvail slotsAvail = (ErrnoOwn ∗ HeapCore physAvail slotsAvail)
  Heap_mono : ∀ {phys phys' slots slots' : Nat},
    phys' ≤ phys → slots' ≤ slots → Heap phys slots ⊢ Heap phys' slots'
  HeapCore_mono : ∀ {phys phys' slots slots' : Nat},
    phys' ≤ phys → slots' ≤ slots → HeapCore phys slots ⊢ HeapCore phys' slots'
  mallocStackNeed : Nat := 4880
  reallocStackNeed : Nat := 4960
  freeStackNeed : Nat := 1680
  mallocStackNeed_le : mallocStackNeed ≤ 8192
  reallocStackNeed_le : reallocStackNeed ≤ 8192
  freeStackNeed_le : freeStackNeed ≤ 4096
  malloc_ok : ∀ physAvail slotsAvail : Nat,
    AbiCallOk onExit (pl.symAddr "malloc") Ctx
      (mallocNonOomSpec Heap Block physAvail slotsAvail mallocStackNeed)
  libc_malloc_impl_ok : ∀ physAvail slotsAvail : Nat,
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") Ctx
      (mallocNonOomSpec Heap Block physAvail slotsAvail mallocStackNeed)
  realloc_null_ok : ∀ physAvail slotsAvail : Nat,
    AbiCallOk onExit (pl.symAddr "realloc") Ctx
      (reallocNullNonOomSpec Heap Block physAvail slotsAvail reallocStackNeed)
  libc_realloc_null_ok : ∀ physAvail slotsAvail : Nat,
    AbiCallOk onExit (pl.symAddr "__libc_realloc") Ctx
      (reallocNullNonOomSpec Heap Block physAvail slotsAvail reallocStackNeed)
  realloc_ok : ∀ (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat),
    AbiCallOk onExit (pl.symAddr "realloc") Ctx
      (reallocGrowSpec Heap Block ptr bs oldReq physAvail slotsAvail reallocStackNeed)
  libc_realloc_ok : ∀ (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat),
    AbiCallOk onExit (pl.symAddr "__libc_realloc") Ctx
      (reallocGrowSpec Heap Block ptr bs oldReq physAvail slotsAvail reallocStackNeed)
  free_ok : ∀ refund physAvail slotsAvail : Nat,
    AbiCallOk onExit (pl.symAddr "free") Ctx
      (freeBudgetSpec Heap Block refund physAvail slotsAvail freeStackNeed)
  libc_free_ok : ∀ refund physAvail slotsAvail : Nat,
    AbiCallOk onExit (pl.symAddr "__libc_free") Ctx
      (freeBudgetSpec Heap Block refund physAvail slotsAvail freeStackNeed)

attribute [instance] MallocngIface.isPers

namespace MallocngIface

theorem malloc_ok_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {ctx : SepProp} (hctx : ctx ⊢ m.Ctx)
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocNonOomSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed) :=
  AbiCallOk.mono_ctx hctx (m.malloc_ok physAvail slotsAvail)

theorem libc_malloc_impl_ok_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {ctx : SepProp} (hctx : ctx ⊢ m.Ctx)
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed) :=
  AbiCallOk.mono_ctx hctx (m.libc_malloc_impl_ok physAvail slotsAvail)

theorem realloc_ok_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {ctx : SepProp} (hctx : ctx ⊢ m.Ctx)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocGrowSpec m.Heap m.Block ptr bs oldReq physAvail slotsAvail m.reallocStackNeed) :=
  AbiCallOk.mono_ctx hctx (m.realloc_ok ptr bs oldReq physAvail slotsAvail)

theorem realloc_null_ok_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {ctx : SepProp} (hctx : ctx ⊢ m.Ctx)
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocNullNonOomSpec m.Heap m.Block physAvail slotsAvail m.reallocStackNeed) :=
  AbiCallOk.mono_ctx hctx (m.realloc_null_ok physAvail slotsAvail)

theorem realloc_full_ok_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {ctx : SepProp} (hctx : ctx ⊢ m.Ctx)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocFullSpec m.Heap m.Block ptr bs physAvail slotsAvail m.reallocStackNeed) := by
  refine AbiCallOk.conseq
    (spec := reallocGrowSpec m.Heap m.Block ptr bs bs.length physAvail slotsAvail m.reallocStackNeed)
    (Nat.le_refl _) ?_ (fun _ _ => Entails.rfl)
    (m.realloc_ok_in_ctx hctx ptr bs bs.length physAvail slotsAvail)
  intro rb
  dsimp only [reallocFullSpec, reallocGrowSpec]
  rw [Nat.sub_self, ptsToUninit_zero, emp_sepConj]
  apply pure_sepConj_elim_left
  rintro ⟨h0, hne, hle, h1, hmax, hp, hs⟩
  exact pure_sepConj_intro_left ⟨h0, hne, Nat.le_refl _, hle, h1, hmax, hp, hs⟩ Entails.rfl

theorem free_ok_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {ctx : SepProp} (hctx : ctx ⊢ m.Ctx)
    (refund physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeBudgetSpec m.Heap m.Block refund physAvail slotsAvail m.freeStackNeed) :=
  AbiCallOk.mono_ctx hctx (m.free_ok refund physAvail slotsAvail)

theorem free_null_ok_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {ctx : SepProp} (hctx : ctx ⊢ m.Ctx)
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeNullBudgetSpec m.Heap physAvail slotsAvail m.freeStackNeed) := by
  refine AbiCallOk.conseq
    (spec := freeBudgetSpec m.Heap m.Block 0 physAvail slotsAvail m.freeStackNeed)
    (Nat.le_refl _) ?_ (fun _ _ => by dsimp only [freeBudgetSpec, freeNullBudgetSpec]; rw [Nat.add_zero]; exact Entails.rfl)
    (m.free_ok_in_ctx hctx 0 physAvail slotsAvail)
  intro rb
  dsimp only [freeNullBudgetSpec, freeBudgetSpec]
  apply pure_sepConj_elim_left
  intro hnull
  refine Entails.trans (Entails.of_eq (sepConj_emp (m.Heap physAvail slotsAvail)).symm) ?_
  refine sepConj_mono_right (m.Heap physAvail slotsAvail) ?_
  exact Entails.trans (pure_intro ⟨hnull, rfl⟩) (sepOr_intro_left _ _)

theorem free_block_ok_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {ctx : SepProp} (hctx : ctx ⊢ m.Ctx)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeBlockBudgetSpec m.Heap m.Block ptr req physAvail slotsAvail m.freeStackNeed) := by
  refine AbiCallOk.conseq
    (spec := freeBudgetSpec m.Heap m.Block (Pure.freePhysRefund req) physAvail slotsAvail m.freeStackNeed)
    (Nat.le_refl _) ?_ (fun _ _ => Entails.rfl)
    (m.free_ok_in_ctx hctx (Pure.freePhysRefund req) physAvail slotsAvail)
  intro rb
  dsimp only [freeBlockBudgetSpec, freeBudgetSpec]
  apply pure_sepConj_elim_left
  rintro ⟨rfl, hne⟩
  have hcomm :
      (ptsToUninit rb.x0 req ∗ m.Block rb.x0 req ∗ m.Heap physAvail slotsAvail) =
        (m.Heap physAvail slotsAvail ∗ (ptsToUninit rb.x0 req ∗ m.Block rb.x0 req)) := by
    rw [← sepConj_assoc, sepConj_comm]
  refine Entails.trans (Entails.of_eq hcomm) ?_
  refine sepConj_mono_right (m.Heap physAvail slotsAvail) ?_
  refine Entails.trans ?_ (sepOr_intro_right _ _)
  refine Entails.trans ?_
    (sepExists_intro
      (fun r => ⌜rb.x0 ≠ 0#64 ∧ Pure.freePhysRefund req = Pure.freePhysRefund r⌝ ∗
        ptsToUninit rb.x0 r ∗ m.Block rb.x0 r) req)
  exact pure_sepConj_intro_left ⟨hne, rfl⟩ Entails.rfl

theorem reclaim_ptsTo {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {ptr : BitVec 64} {bs : List (BitVec 8)} {req : Nat}
    (hlen : bs.length = req) :
    (ptsTo ptr .full bs ∗ m.Block ptr req) ⊢
      |==> (ptsToUninit ptr req ∗ m.Block ptr req) := by
  subst hlen
  exact Entails.trans
    (sepConj_mono_left (m.Block ptr bs.length) (ptsTo_uninit_of_full ptr bs))
    (bupd_frame_r (ptsToUninit ptr bs.length) (m.Block ptr bs.length))

theorem reclaim_vec_prefix {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {ptr : BitVec 64} {bs : List (BitVec 8)} {req : Nat}
    (hle : bs.length ≤ req) (hbound : req ≤ 2 ^ 64) :
    (ptsTo ptr .full bs ∗
      ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (req - bs.length) ∗
      m.Block ptr req) ⊢
      |==> (ptsToUninit ptr req ∗ m.Block ptr req) := by
  have h1 :
      (ptsTo ptr .full bs ∗
        (ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (req - bs.length) ∗
          m.Block ptr req)) ⊢
      |==> (ptsToUninit ptr bs.length ∗
        (ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (req - bs.length) ∗
          m.Block ptr req)) :=
    Entails.trans
      (sepConj_mono_left _ (ptsTo_uninit_of_full ptr bs))
      (bupd_frame_r (ptsToUninit ptr bs.length) _)
  refine Entails.trans h1 (bupd_mono ?_)
  rw [← sepConj_assoc]
  have hadd_le : bs.length + (req - bs.length) ≤ 2 ^ 64 := by omega
  rw [← ptsToUninit_add hadd_le]
  have heq : bs.length + (req - bs.length) = req := by omega
  rw [heq]
  exact Entails.rfl

theorem split_errno {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) :
    m.Heap physAvail slotsAvail ⊢ (ErrnoOwn ∗ m.HeapCore physAvail slotsAvail) :=
  Entails.of_eq (m.heap_eq_errno_sep physAvail slotsAvail)

theorem join_errno {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) :
    (ErrnoOwn ∗ m.HeapCore physAvail slotsAvail) ⊢ m.Heap physAvail slotsAvail :=
  Entails.of_eq (m.heap_eq_errno_sep physAvail slotsAvail).symm

/-! ### Multi-Block Live-Allocation Accounting (`AllocBlock`, `LiveBlocks`) -/

/-- Descriptor of a live heap allocation holding initialized prefix `bytes` inside capacity `cap`. -/
structure AllocBlock where
  ptr : BitVec 64
  bytes : List (BitVec 8)
  cap : Nat
  deriving DecidableEq, Repr

/-- Spatial ownership of one `AllocBlock` (`ptsTo` prefix + `ptsToUninit` suffix + `m.Block`). -/
def BlockRegion {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (b : AllocBlock) : SepProp :=
  ⌜b.ptr ≠ 0#64 ∧ b.bytes.length ≤ b.cap ∧ b.cap ≤ 2 ^ 64⌝ ∗
  ptsTo b.ptr .full b.bytes ∗
  ptsToUninit (b.ptr + BitVec.ofNat 64 b.bytes.length) (b.cap - b.bytes.length) ∗
  m.Block b.ptr b.cap

/-- Spatial ownership of a list of disjoint live heap blocks. -/
def LiveBlocks {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : List AllocBlock → SepProp
  | [] => emp
  | b :: bs => m.BlockRegion b ∗ m.LiveBlocks bs

@[simp] theorem LiveBlocks_nil {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : m.LiveBlocks [] = emp := rfl

@[simp] theorem LiveBlocks_cons {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (b : AllocBlock) (bs : List AllocBlock) :
    m.LiveBlocks (b :: bs) = (m.BlockRegion b ∗ m.LiveBlocks bs) := rfl

/-- Extract the `i`-th live block from `m.LiveBlocks bs`, leaving `m.LiveBlocks (bs.eraseIdx i)`. -/
theorem LiveBlocks_extract_eraseIdx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {bs : List AllocBlock} {i : Nat} (hi : i < bs.length) :
    m.LiveBlocks bs = (m.BlockRegion (bs[i]'hi) ∗ m.LiveBlocks (bs.eraseIdx i)) := by
  induction bs generalizing i with
  | nil => nomatch hi
  | cons a rest ih =>
    cases i with
    | zero => rfl
    | succ k =>
      have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
      simp only [LiveBlocks_cons, List.getElem_cons_succ, List.eraseIdx_cons_succ]
      rw [ih hk]
      ac_rfl

/-- Focus on the `i`-th live block and replace it with `b'` (`bs.set i b'`). -/
theorem LiveBlocks_set_eq {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {bs : List AllocBlock} {i : Nat} (hi : i < bs.length)
    (b' : AllocBlock) :
    (m.BlockRegion b' ∗ m.LiveBlocks (bs.eraseIdx i)) = m.LiveBlocks (bs.set i b') := by
  induction bs generalizing i with
  | nil => nomatch hi
  | cons a rest ih =>
    cases i with
    | zero => rfl
    | succ k =>
      have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
      simp only [LiveBlocks_cons, List.eraseIdx_cons_succ, List.set_cons_succ]
      rw [← ih hk]
      ac_rfl

/-- Push a freshly allocated uninitialized block `(ptr, cap)` onto `m.LiveBlocks bs` as `⟨ptr, [], cap⟩`. -/
theorem alloc_push {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {ptr : BitVec 64} {cap : Nat} (bs : List AllocBlock)
    (hne : ptr ≠ 0#64) (hbound : cap ≤ 2 ^ 64) :
    ((ptsToUninit ptr cap ∗ m.Block ptr cap) ∗ m.LiveBlocks bs) ⊢
      m.LiveBlocks (⟨ptr, [], cap⟩ :: bs) := by
  simp only [LiveBlocks_cons, BlockRegion, List.length_nil, ptsTo_nil, emp_sepConj,
    Nat.sub_zero]
  have h0 : ptr + BitVec.ofNat 64 0 = ptr := BitVec.add_zero ptr
  rw [h0]
  exact sepConj_mono_left (m.LiveBlocks bs)
    (pure_sepConj_intro_left (φ := ptr ≠ 0#64 ∧ 0 ≤ cap ∧ cap ≤ 2 ^ 64)
      ⟨hne, Nat.zero_le cap, hbound⟩ Entails.rfl)

/-- Re-insert a `realloc`-grown block `(ptr', oldBytes, newCap)` at index `i` of `bs`. -/
theorem realloc_grow_focus {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {bs : List AllocBlock} {i : Nat} (hi : i < bs.length)
    {ptr' : BitVec 64} {oldBytes : List (BitVec 8)} {newCap : Nat}
    (hne : ptr' ≠ 0#64) (hlen : oldBytes.length ≤ newCap) (hbound : newCap ≤ 2 ^ 64) :
    ((ptsTo ptr' .full oldBytes ∗
        ptsToUninit (ptr' + BitVec.ofNat 64 oldBytes.length) (newCap - oldBytes.length) ∗
        m.Block ptr' newCap) ∗
      m.LiveBlocks (bs.eraseIdx i)) ⊢
      m.LiveBlocks (bs.set i ⟨ptr', oldBytes, newCap⟩) := by
  rw [← m.LiveBlocks_set_eq hi ⟨ptr', oldBytes, newCap⟩]
  exact sepConj_mono_left _
    (pure_sepConj_intro_left (φ := ptr' ≠ 0#64 ∧ oldBytes.length ≤ newCap ∧ newCap ≤ 2 ^ 64)
      ⟨hne, hlen, hbound⟩ Entails.rfl)

/-- Pop the `i`-th live block for `free`, reclaiming its initialized prefix via `|==>` into
    `ptsToUninit b.ptr b.cap ∗ m.Block b.ptr b.cap` alongside `m.LiveBlocks (bs.eraseIdx i)`. -/
theorem free_pop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {bs : List AllocBlock} {i : Nat} (hi : i < bs.length) :
    let b := bs[i]'hi
    m.LiveBlocks bs ⊢
      |==> (⌜b.ptr ≠ 0#64⌝ ∗ (ptsToUninit b.ptr b.cap ∗ m.Block b.ptr b.cap) ∗
        m.LiveBlocks (bs.eraseIdx i)) := by
  intro b
  rw [m.LiveBlocks_extract_eraseIdx hi]
  change (m.BlockRegion b ∗ m.LiveBlocks (bs.eraseIdx i)) ⊢ _
  unfold BlockRegion
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hne, hle, hbound⟩ => ?_
  have hrec := m.reclaim_vec_prefix (ptr := b.ptr) (bs := b.bytes) (req := b.cap) hle hbound
  have hstep := Entails.trans (sepConj_mono_left (m.LiveBlocks (bs.eraseIdx i)) hrec)
    (bupd_frame_r _ (m.LiveBlocks (bs.eraseIdx i)))
  exact Entails.trans hstep (bupd_mono (pure_sepConj_intro_left hne Entails.rfl))

@[simp] theorem map_cap_eraseIdx (bs : List AllocBlock) (i : Nat) :
    (bs.eraseIdx i).map AllocBlock.cap = (bs.map AllocBlock.cap).eraseIdx i := by
  induction bs generalizing i with
  | nil => simp
  | cons a rest ih =>
    cases i with
    | zero => simp
    | succ k => simp [ih]

@[simp] theorem map_cap_set (bs : List AllocBlock) (i : Nat) (b' : AllocBlock) :
    (bs.set i b').map AllocBlock.cap = (bs.map AllocBlock.cap).set i b'.cap := by
  induction bs generalizing i with
  | nil => simp
  | cons a rest ih =>
    cases i with
    | zero => simp
    | succ k => simp [ih]

end MallocngIface

/-- Any non-null live block `(ptr, req)` paired with `m.Heap` lies below `USER_VA_LIMIT` (`2 ^ 48`). -/
def HasBlockVaLimit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Prop :=
  ∀ (ptr : BitVec 64) (req physAvail slotsAvail : Nat),
    ptr ≠ 0#64 →
    (m.Block ptr req ∗ m.Heap physAvail slotsAvail) ⊢ ⌜ptr.toNat + req ≤ USER_VA_LIMIT⌝

end VerifiedLibraries.Mallocng
end
