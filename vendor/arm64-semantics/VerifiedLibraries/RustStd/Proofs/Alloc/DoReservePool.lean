/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.RustStd.Proofs.Pure.RawVecHelpersPure
public import VerifiedLibraries.RustStd.Proofs.Alloc.RdlShims
public import VerifiedLibraries.RustStd.Proofs.Alloc.FinishGrow
public import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecOwn
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms

/-!
# Pool-Polymorphic `RawVecInner::{finish_grow, do_reserve_and_handle}` (`VerifiedLibraries.RustStd.Proofs.Alloc.DoReservePool`)

Generalizes `FinishGrow` and `DoReserveGen` over arbitrary allocator pool states `B` (or unbundled
`(heapIn, heapOut, block, canAlloc/canRealloc)` triples), allowing callers backed by standard
`MallocngIface`, slab pools, or custom allocator interfaces to reuse the `libstd` `finish_grow`
(`180` B) and `do_reserve_and_handle` (`140` B) proofs without duplicating symbolic execution:
1. Pool-polymorphic `__rust_alloc` / `__rust_realloc` contracts (`rustAllocPoolSpec`,
   `rustReallocPoolSpec`) and bundled capability interface `RawVecPoolOps` + `RawVecPoolOps.ofMallocng`;
2. Register-level `BitfieldOp.UBFM` capacity-growth evaluation lemmas (`grow_cap_reg_gen`,
   `grow_cap_reg_gen_fresh`, `grow_cap_reg_u8`, `grow_cap_reg_u8_fresh`, `grow_one_cap_reg`,
   `grow_one_cap_reg_u8`, `grow_one_cap_reg_min4`) and `abiCallOk_mono_stack`;
3. Unbundled and bundled pool-polymorphic `AbiCallOk` theorems for `finish_grow` and general-layout
   `do_reserve_and_handle` (including unified `RustRawVecAt` contracts handling `oldCap = 0` and
   `1 ≤ oldCap` uniformly).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng

/-! ## 1. Pool-Polymorphic `__rust_alloc` / `__rust_realloc` Specs & `RawVecPoolOps` -/

/-- Pool-polymorphic non-OOM `__rust_alloc(size, align)` contract parameterized by an arbitrary
    input heap state `heapIn`, size-indexed output heap `heapOut`, block token `block`, and
    side-condition `canAlloc req align`. -/
@[expose] def rustAllocPoolSpec (heapIn : SepProp) (heapOut : Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (canAlloc : Nat → Nat → Prop)
    (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let req := rb.x0.toNat
    let align := rb.x1.toNat
    ⌜1 ≤ req ∧
      req ≤ 2 ^ 62 ∧
      align ≤ 16 ∧
      align ≤ req ∧
      canAlloc req align⌝ ∗
    heapIn
  post := fun rb rb' =>
    let req := rb.x0.toNat
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧
      ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧
      ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗
    block ptr req ∗
    heapOut req

#derive_abi_frames rustAllocPoolSpec

/-- Pool-polymorphic non-OOM `__rust_realloc(oldPtr, oldReq, align, newReq)` growth contract
    (`oldReq ≤ newReq`), preserving initialized prefix `bs` (`bs.length ≤ oldReq`) and extending
    uninitialized spare bytes to `newReq - bs.length`. -/
@[expose] def rustReallocPoolSpec (heapIn : SepProp) (heapOut : Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (oldPtr : BitVec 64) (bs : List (BitVec 8))
    (oldReq : Nat) (canRealloc : Nat → Nat → Prop) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let align := rb.x2.toNat
    let newReq := rb.x3.toNat
    ⌜rb.x0 = oldPtr ∧
      rb.x1.toNat = oldReq ∧
      oldPtr ≠ 0#64 ∧
      align ≤ 16 ∧
      align ≤ newReq ∧
      bs.length ≤ oldReq ∧
      1 ≤ oldReq ∧
      oldReq ≤ newReq ∧
      newReq ≤ 2 ^ 62 ∧
      canRealloc newReq align⌝ ∗
    ptsTo oldPtr .full bs ∗
    ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block oldPtr oldReq ∗
    heapIn
  post := fun rb rb' =>
    let newReq := rb.x3.toNat
    let newPtr := rb'.x0
    ⌜newPtr ≠ 0#64 ∧
      newPtr.toNat % 16 = 0 ∧
      newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧
      newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
    ptsTo newPtr .full bs ∗
    ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
    block newPtr newReq ∗
    heapOut newReq

#derive_abi_frames rustReallocPoolSpec

/-- Pool-polymorphic allocator capability bundle parameterized by an arbitrary pool state type `B`
    (e.g. `Nat × Nat` for `MallocngIface`, or a slab-pool budget struct). -/
structure RawVecPoolOps (B : Type) (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [ctx_persistent : SepPersistent Ctx]
  Heap : B → SepProp
  Block : BitVec 64 → Nat → SepProp
  allocStackNeed : Nat
  reallocStackNeed : Nat
  CanAlloc : B → Nat → Nat → Prop
  afterAlloc : B → Nat → B
  CanRealloc : B → Nat → Nat → Nat → Prop
  afterRealloc : B → Nat → Nat → B
  no_alloc_shim_ok :
    AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      Ctx rustNoAllocShimSpec
  rust_alloc_ok : ∀ b : B,
    AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") Ctx
      (rustAllocPoolSpec (Heap b) (fun req => Heap (afterAlloc b req)) Block
        (CanAlloc b) allocStackNeed)
  rust_realloc_ok : ∀ (oldPtr : BitVec 64) (bs : List (BitVec 8)) (oldReq : Nat) (b : B),
    AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc") Ctx
      (rustReallocPoolSpec (Heap b) (fun newReq => Heap (afterRealloc b oldReq newReq)) Block
        oldPtr bs oldReq (CanRealloc b oldReq) reallocStackNeed)

attribute [instance] RawVecPoolOps.ctx_persistent

/-- Unified post-growth budget state (`afterRealloc` if `0 < oldCap`, else `afterAlloc`). -/
@[expose] def RawVecPoolOps.afterGrow {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl) (b : B)
    (elemSize oldCap newCap : Nat) : B :=
  if 0 < oldCap then ops.afterRealloc b (elemSize * oldCap) (elemSize * newCap)
  else ops.afterAlloc b (elemSize * newCap)

/-- Unified growth budget precondition (`CanRealloc` if `0 < oldCap`, else `CanAlloc`). -/
@[expose] def RawVecPoolOps.CanGrow {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl) (b : B)
    (elemAlign elemSize oldCap newCap : Nat) : Prop :=
  if 0 < oldCap then ops.CanRealloc b (elemSize * oldCap) (elemSize * newCap) elemAlign
  else ops.CanAlloc b (elemSize * newCap) elemAlign

/-- Turnkey instantiation of `RawVecPoolOps (Nat × Nat)` from `MallocngIface` + crate shim
    contracts for `__rust_no_alloc_shim_is_unstable_v2`, `__rust_alloc`, and `__rust_realloc`. -/
@[expose] def RawVecPoolOps.ofMallocng {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (allocStackNeed reallocStackNeed : Nat)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : ∀ physAvail slotsAvail : Nat,
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") ctx
        (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed))
    (hrealloc : ∀ (oldPtr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat),
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc") ctx
        (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    RawVecPoolOps (Nat × Nat) onExit pl where
  Ctx := ctx
  Heap := fun b => m.Heap b.1 b.2
  Block := m.Block
  allocStackNeed := allocStackNeed
  reallocStackNeed := reallocStackNeed
  CanAlloc := fun b req _align =>
    req ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
    Mallocng.Pure.mallocPhysCost req ≤ b.1 ∧
    Mallocng.Pure.mallocSlotsCost req ≤ b.2
  afterAlloc := fun b req =>
    (b.1 - Mallocng.Pure.mallocPhysCost req, b.2 - Mallocng.Pure.mallocSlotsCost req)
  CanRealloc := fun b _oldReq newReq _align =>
    newReq ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
    Mallocng.Pure.reallocPhysCost newReq ≤ b.1 ∧
    Mallocng.Pure.reallocSlotsCost newReq ≤ b.2
  afterRealloc := fun b oldReq newReq =>
    (b.1 - Mallocng.Pure.reallocPhysCost newReq + Mallocng.Pure.freePhysRefund oldReq,
     b.2 - Mallocng.Pure.reallocSlotsCost newReq)
  no_alloc_shim_ok := hshim
  rust_alloc_ok := fun b => by
    apply AbiCallOk.of_exact_stack; intro rb hsp
    dsimp only [rustAllocPoolSpec]
    have hcall := halloc b.1 b.2 rb allocStackNeed hsp (Nat.le_refl _)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall)
    · dsimp only [rdlAllocSpec]
      refine Entails.trans
        (by sep_perm :
          ctx ∗ regsOwn rb ∗ StackBelow rb.sp allocStackNeed ∗
            ⌜1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ 2 ^ 62 ∧ rb.x1.toNat ≤ 16 ∧
              rb.x1.toNat ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
              Mallocng.Pure.mallocPhysCost rb.x0.toNat ≤ b.1 ∧
              Mallocng.Pure.mallocSlotsCost rb.x0.toNat ≤ b.2⌝ ∗ m.Heap b.1 b.2 ⊢
          ⌜1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ 2 ^ 62 ∧ rb.x1.toNat ≤ 16 ∧
            rb.x1.toNat ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
            Mallocng.Pure.mallocPhysCost rb.x0.toNat ≤ b.1 ∧
            Mallocng.Pure.mallocSlotsCost rb.x0.toNat ≤ b.2⌝ ∗
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp allocStackNeed ∗ m.Heap b.1 b.2)) ?_
      refine pure_sepConj_elim_left fun ⟨h1, _, ha16, hareq, hmax, hp, hs⟩ => ?_
      have hp' : 1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ rb.x0.toNat ∧
          Mallocng.Pure.mallocPhysCost rb.x0.toNat ≤ b.1 ∧
          Mallocng.Pure.mallocSlotsCost rb.x0.toNat ≤ b.2 := ⟨h1, hmax, ha16, hareq, hp, hs⟩
      sep_frame
    · intro _; dsimp only [rdlAllocSpec]; exact Entails.rfl
  rust_realloc_ok := fun oldPtr bs oldReq b => by
    apply AbiCallOk.of_exact_stack; intro rb hsp
    dsimp only [rustReallocPoolSpec]
    have hcall := hrealloc oldPtr bs oldReq b.1 b.2 rb reallocStackNeed hsp (Nat.le_refl _)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall)
    · dsimp only [rdlReallocGrowSpec]
      refine Entails.trans
        (by sep_perm :
          ctx ∗ regsOwn rb ∗ StackBelow rb.sp reallocStackNeed ∗
            ⌜rb.x0 = oldPtr ∧ rb.x1.toNat = oldReq ∧ oldPtr ≠ 0#64 ∧
              rb.x2.toNat ≤ 16 ∧ rb.x2.toNat ≤ rb.x3.toNat ∧
              bs.length ≤ oldReq ∧ 1 ≤ oldReq ∧ oldReq ≤ rb.x3.toNat ∧ rb.x3.toNat ≤ 2 ^ 62 ∧
              rb.x3.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
              Mallocng.Pure.reallocPhysCost rb.x3.toNat ≤ b.1 ∧
              Mallocng.Pure.reallocSlotsCost rb.x3.toNat ≤ b.2⌝ ∗
            ptsTo oldPtr .full bs ∗
            ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
            m.Block oldPtr oldReq ∗ m.Heap b.1 b.2 ⊢
          ⌜rb.x0 = oldPtr ∧ rb.x1.toNat = oldReq ∧ oldPtr ≠ 0#64 ∧
            rb.x2.toNat ≤ 16 ∧ rb.x2.toNat ≤ rb.x3.toNat ∧
            bs.length ≤ oldReq ∧ 1 ≤ oldReq ∧ oldReq ≤ rb.x3.toNat ∧ rb.x3.toNat ≤ 2 ^ 62 ∧
            rb.x3.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
            Mallocng.Pure.reallocPhysCost rb.x3.toNat ≤ b.1 ∧
            Mallocng.Pure.reallocSlotsCost rb.x3.toNat ≤ b.2⌝ ∗
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp reallocStackNeed ∗
            ptsTo oldPtr .full bs ∗
            ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
            m.Block oldPtr oldReq ∗ m.Heap b.1 b.2)) ?_
      refine pure_sepConj_elim_left fun ⟨hx0, _, hne, ha16, hanew, hbs, _, hold, _, hmax, hp, hs⟩ => ?_
      have hp' : rb.x0 = oldPtr ∧ oldPtr ≠ 0#64 ∧ rb.x2.toNat ≤ 16 ∧ rb.x2.toNat ≤ rb.x3.toNat ∧
          bs.length ≤ oldReq ∧ oldReq ≤ rb.x3.toNat ∧ 1 ≤ rb.x3.toNat ∧
          rb.x3.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          Mallocng.Pure.reallocPhysCost rb.x3.toNat ≤ b.1 ∧
          Mallocng.Pure.reallocSlotsCost rb.x3.toNat ≤ b.2 :=
        ⟨hx0, hne, ha16, hanew, hbs, hold, by omega, hmax, hp, hs⟩
      sep_frame
    · intro _; dsimp only [rdlReallocGrowSpec]; exact Entails.rfl

/-! ## 2. Register-Level `UBFM` Capacity Evaluators & Stack-Monotonicity Helper -/

theorem abiCallOk_mono_stack {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec} {s₂ : Nat} (hle : spec.stackNeed ≤ s₂)
    (h : AbiCallOk onExit entry ctx spec) :
    AbiCallOk onExit entry ctx { spec with stackNeed := s₂ } :=
  AbiCallOk.conseq hle (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) h

theorem grow_cap_reg_gen {elemSize oldCap : Nat} {x1 x2 : BitVec 64}
    (hsz_lt : elemSize < 2 ^ 64)
    (hsum_lt : x1.toNat + x2.toNat < 2 ^ 64)
    (hdbl_lt : 2 * oldCap < 2 ^ 64) :
    (let minCap := if (BitVec.ofNat 64 elemSize == 1#64) = true then
        BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)
      else BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)
     let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then
        BitVec.ofNat 64 oldCap <<< 1
       else (BitVec.ofNat 64 oldCap &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     let m1 := if decide (dbl < x2 + x1) = true then x2 + x1 else dbl
     if decide (minCap < m1) = true then m1 else minCap) =
      BitVec.ofNat 64 (Pure.rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat)) := by
  have hbf : (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true := rfl
  dsimp only []
  rw [Pure.minCap_bv_eq hsz_lt, hbf]
  exact Pure.grow_cap_eval_gen (elemSize := elemSize) (oldCap := oldCap) (x1 := x1) (x2 := x2)
    hsum_lt hdbl_lt

theorem grow_cap_reg_gen_fresh {elemSize : Nat} {x1 x2 : BitVec 64}
    (hsz_lt : elemSize < 2 ^ 64) (hsum_lt : x1.toNat + x2.toNat < 2 ^ 64) :
    (let minCap := if (BitVec.ofNat 64 elemSize == 1#64) = true then
        BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)
      else BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)
     let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then 0#64
       else (0#64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     let m1 := if decide (dbl < x2 + x1) = true then x2 + x1 else dbl
     if decide (minCap < m1) = true then m1 else minCap) =
      BitVec.ofNat 64 (Pure.rawVecGrowCapGen elemSize 0 (x1.toNat + x2.toNat)) := by
  have h := grow_cap_reg_gen (elemSize := elemSize) (oldCap := 0) (x1 := x1) (x2 := x2)
    hsz_lt hsum_lt (by decide)
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.zero_shiftLeft] using h

theorem grow_cap_reg_u8 {oldCap : Nat} {x1 x2 : BitVec 64}
    (hsum_lt : x1.toNat + x2.toNat < 2 ^ 64) (hdbl_lt : 2 * oldCap < 2 ^ 64) :
    (let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then
        BitVec.ofNat 64 oldCap <<< 1
      else (BitVec.ofNat 64 oldCap &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     let m1 := if decide (dbl < x2 + x1) = true then x2 + x1 else dbl
     if decide (8#64 < m1) = true then m1 else BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)) =
      BitVec.ofNat 64 (Pure.rawVecGrowCap oldCap (x1.toNat + x2.toNat)) := by
  change (let m1 := if decide ((BitVec.ofNat 64 oldCap <<< 1) < x2 + x1) = true then x2 + x1
            else BitVec.ofNat 64 oldCap <<< 1
          if decide (8#64 < m1) = true then m1 else 8#64) = _
  exact Pure.grow_cap_eval_u8 hsum_lt hdbl_lt

theorem grow_cap_reg_u8_fresh {x1 x2 : BitVec 64}
    (hsum_lt : x1.toNat + x2.toNat < 2 ^ 64) :
    (let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then 0#64
      else (0#64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     let m1 := if decide (dbl < x2 + x1) = true then x2 + x1 else dbl
     if decide (8#64 < m1) = true then m1 else BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)) =
      BitVec.ofNat 64 (Pure.rawVecGrowCap 0 (x1.toNat + x2.toNat)) := by
  have h := grow_cap_reg_u8 (oldCap := 0) (x1 := x1) (x2 := x2) hsum_lt (by decide)
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.zero_shiftLeft] using h

theorem grow_one_cap_reg {minCap oldCap : Nat}
    (hmin_lt : minCap < 2 ^ 32) (hdbl_lt : 2 * oldCap < 2 ^ 64) :
    (let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then
        BitVec.ofNat 64 oldCap <<< 1
      else (BitVec.ofNat 64 oldCap &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     if decide (BitVec.ofNat 64 minCap < dbl) = true then dbl
     else BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 minCap))) =
      BitVec.ofNat 64 (Pure.rawVecGrowOneCap minCap oldCap) := by
  have hze : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 minCap)) =
      BitVec.ofNat 64 minCap := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : minCap < 2 ^ 64), Nat.mod_eq_of_lt hmin_lt,
      Nat.mod_eq_of_lt (by omega : minCap < 2 ^ 64)]
  have hbf : (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true := rfl
  dsimp only []
  rw [hbf, hze]
  exact Pure.grow_one_cap_eval (by omega) hdbl_lt

theorem grow_one_cap_reg_u8 {oldCap : Nat} (hdbl_lt : 2 * oldCap < 2 ^ 64) :
    (let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then
        BitVec.ofNat 64 oldCap <<< 1
      else (BitVec.ofNat 64 oldCap &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     if decide (8#64 < dbl) = true then dbl else BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)) =
      BitVec.ofNat 64 (Pure.rawVecGrowOneCap 8 oldCap) :=
  grow_one_cap_reg (minCap := 8) (by decide) hdbl_lt

theorem grow_one_cap_reg_min4 {oldCap : Nat} (hdbl_lt : 2 * oldCap < 2 ^ 64) :
    (let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then
        BitVec.ofNat 64 oldCap <<< 1
      else (BitVec.ofNat 64 oldCap &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     if decide (4#64 < dbl) = true then dbl else BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)) =
      BitVec.ofNat 64 (Pure.rawVecGrowOneCap 4 oldCap) :=
  grow_one_cap_reg (minCap := 4) (by decide) hdbl_lt

/-! ## 3. Pool-Polymorphic `RawVecInner::finish_grow` (`180` B `libstd` Atom) -/

/-- Pool-polymorphic fresh-allocation (`old_cap = 0`) contract for `libstd`'s `finish_grow`
    (`rb.x0 = outPtr`, `rb.x1 = 0#64`, `rb.x3 = new_cap`, `rb.x4 = align`, `rb.x5 = elem_size`). -/
@[expose] def finishGrowFreshPoolSpec (heapIn : SepProp) (heapOut : Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (canAlloc : Nat → Nat → Prop)
    (outPtr : BitVec 64) (allocStackNeed : Nat) : AbiSpec where
  stackNeed := 48 + allocStackNeed
  pre := fun rb =>
    let newReq := rb.x5.toNat * rb.x3.toNat
    let align := rb.x4.toNat
    ⌜rb.x0 = outPtr ∧
      outPtr.toNat + 24 ≤ 2 ^ 64 ∧
      rb.x1 = 0#64 ∧
      1 ≤ newReq ∧
      newReq ≤ 2 ^ 62 ∧
      align ≤ 16 ∧
      align ≤ newReq ∧
      canAlloc newReq align⌝ ∗
    ptsToUninit outPtr 24 ∗
    heapIn
  post := fun rb rb' =>
    let newReq := rb.x5.toNat * rb.x3.toNat
    let newPtr := rb'.x0
    ⌜newPtr ≠ 0#64 ∧
      newPtr.toNat % 16 = 0 ∧
      newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧
      newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
    ptsToU64 outPtr .full 0#64 ∗
    ptsToU64 (outPtr + 8#64) .full newPtr ∗
    ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗
    ptsToUninit newPtr newReq ∗
    block newPtr newReq ∗
    heapOut newReq

#derive_abi_frames finishGrowFreshPoolSpec

/-- Pool-polymorphic reallocation growth (`old_cap > 0`) contract for `libstd`'s `finish_grow`
    (`rb.x0 = outPtr`, `rb.x1 ≠ 0#64`, `rb.x2 = oldPtr`, `rb.x3 = new_cap`, `rb.x4 = align`,
    `rb.x5 = elem_size`), with `heapOut oldReq newReq` and `canRealloc oldReq newReq align`. -/
@[expose] def finishGrowReallocPoolSpec (heapIn : SepProp) (heapOut : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (canRealloc : Nat → Nat → Nat → Prop)
    (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8)) (reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 48 + reallocStackNeed
  pre := fun rb =>
    let oldReq := rb.x5.toNat * rb.x1.toNat
    let newReq := rb.x5.toNat * rb.x3.toNat
    let align := rb.x4.toNat
    ⌜rb.x0 = outPtr ∧
      outPtr.toNat + 24 ≤ 2 ^ 64 ∧
      rb.x1 ≠ 0#64 ∧
      rb.x2 = oldPtr ∧
      oldPtr ≠ 0#64 ∧
      bs.length ≤ oldReq ∧
      1 ≤ oldReq ∧
      oldReq ≤ newReq ∧
      newReq ≤ 2 ^ 62 ∧
      align ≤ 16 ∧
      align ≤ newReq ∧
      canRealloc oldReq newReq align⌝ ∗
    ptsToUninit outPtr 24 ∗
    ptsTo oldPtr .full bs ∗
    ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block oldPtr oldReq ∗
    heapIn
  post := fun rb rb' =>
    let oldReq := rb.x5.toNat * rb.x1.toNat
    let newReq := rb.x5.toNat * rb.x3.toNat
    let newPtr := rb'.x0
    ⌜newPtr ≠ 0#64 ∧
      newPtr.toNat % 16 = 0 ∧
      newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧
      newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
    ptsToU64 outPtr .full 0#64 ∗
    ptsToU64 (outPtr + 8#64) .full newPtr ∗
    ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗
    ptsTo newPtr .full bs ∗
    ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
    block newPtr newReq ∗
    heapOut oldReq newReq

#derive_abi_frames finishGrowReallocPoolSpec

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rustAllocPoolSpec_frameX16 rustAllocPoolSpec_frameX30
  rustReallocPoolSpec_frameX16 rustReallocPoolSpec_frameX30
  finishGrowFreshPoolSpec_frameX16 finishGrowFreshPoolSpec_frameX30
  finishGrowReallocPoolSpec_frameX16 finishGrowReallocPoolSpec_frameX30

private theorem reaches_contradict_false {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp} (hf : R ⊢ ⌜False⌝) :
    Reaches onExit pc R post :=
  Reaches.mono_pre (Entails.trans hf (false_elim (⌜False⌝ ∗ emp))) (Reaches.pure_left False.elim)

private theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm : (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) ⊢ ⌜P⌝ ∗ (A ∗ B ∗ C ∗ rest))
    (Reaches.pure_left hk)

/-- Pool-polymorphic verification of `libstd`'s `RawVecInner::finish_grow` (`180` B) on fresh
    allocations (`old_cap = 0`). -/
theorem finish_grow_fresh_pool_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heapIn : SepProp) (heapOut : Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (canAlloc : Nat → Nat → Prop) (outPtr : BitVec 64) (allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl)
    (hven_shim : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
      0x68 = none)
    (hven_alloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
      0x74 = none)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rustAllocPoolSpec heapIn heapOut block canAlloc allocStackNeed)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id)
      ctx (finishGrowFreshPoolSpec heapIn heapOut block canAlloc outPtr allocStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [finishGrowFreshPoolSpec]
  refine reaches_pure_4th fun ⟨hx0, hout_bnd, hx1, hnew1, hnew62, hal16, hal_le, hcan⟩ => ?_
  subst hx0
  have hprod_lt64 : rb.x5.toNat * rb.x3.toNat < 2 ^ 64 := by omega
  have humulh := Pure.umulh_eq_zero_of_lt64 hprod_lt64
  have hmul_eq := Pure.mul_eq_ofNat_of_lt64 hprod_lt64
  have hmul_toNat := Pure.mul_toNat_of_lt64 hprod_lt64
  sym_stack_alloc 48; sym_steps
  sym_branch hbr_umulh
  · exfalso; rw [humulh] at hbr_umulh; simp at hbr_umulh
  · sym_steps
    sym_branch hbr_isize
    · exfalso; simp only [decide_eq_true_eq] at hbr_isize
      exact Pure.not_isize_max_sub_align_lt (by rw [hmul_toNat]; exact hnew62) hal16 hbr_isize
    · sym_branch hbr_old0
      · sym_branch hbr_new0
        · exfalso; simp only [beq_iff_eq] at hbr_new0
          have hz : (rb.x5 * rb.x3).toNat = 0 := by rw [hbr_new0]; rfl
          rw [hmul_toNat] at hz; omega
        · sym_call hshim; sym_steps
          have hpre_alloc :
              1 ≤ (rb.x5 * rb.x3).toNat ∧ (rb.x5 * rb.x3).toNat ≤ 2 ^ 62 ∧
              rb.x4.toNat ≤ 16 ∧ rb.x4.toNat ≤ (rb.x5 * rb.x3).toNat ∧
              canAlloc (rb.x5 * rb.x3).toNat rb.x4.toNat := by
            rw [hmul_toNat]; exact ⟨hnew1, hnew62, hal16, hal_le, hcan⟩
          sym_call halloc
          sym_branch hbr_nz
          · sym_steps; sym_stack_free
            rw [hmul_toNat, hmul_eq]; sym_ret
          · simp only [bne_eq_false_iff_eq] at hbr_nz
            simp only [hbr_nz, ne_eq, not_true_eq_false, false_and]
            exact reaches_contradict_false (by sep_cancel)
      · exfalso; rw [hx1] at hbr_old0; simp at hbr_old0

/-- Pool-polymorphic verification of `libstd`'s `RawVecInner::finish_grow` (`180` B) on existing
    allocations (`old_cap > 0`). -/
theorem finish_grow_realloc_pool_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heapIn : SepProp) (heapOut : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (canRealloc : Nat → Nat → Nat → Prop) (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (reallocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl)
    (hven_realloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
      0x58 = none)
    (hrealloc : ∀ oldReq : Nat,
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc") ctx
        (rustReallocPoolSpec heapIn (heapOut oldReq) block oldPtr bs oldReq
          (canRealloc oldReq) reallocStackNeed)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id)
      ctx (finishGrowReallocPoolSpec heapIn heapOut block canRealloc outPtr oldPtr bs
        reallocStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [finishGrowReallocPoolSpec]
  refine reaches_pure_4th fun ⟨hx0, hout_bnd, hx1_nz, hx2, hold_nz, hbs_le, hold1,
    hold_le, hnew62, hal16, hal_le, hcan⟩ => ?_
  subst hx0
  have hnew_lt64 : rb.x5.toNat * rb.x3.toNat < 2 ^ 64 := by omega
  have hold_lt64 : rb.x5.toNat * rb.x1.toNat < 2 ^ 64 := by omega
  have humulh := Pure.umulh_eq_zero_of_lt64 hnew_lt64
  have hmul_new_eq := Pure.mul_eq_ofNat_of_lt64 hnew_lt64
  have hmul_new_toNat := Pure.mul_toNat_of_lt64 hnew_lt64
  have hmul_old_toNat := Pure.mul_toNat_of_lt64 hold_lt64
  have hrealloc_inst := hrealloc (rb.x5.toNat * rb.x1.toNat)
  sym_stack_alloc 48; sym_steps
  sym_branch hbr_umulh
  · exfalso; rw [humulh] at hbr_umulh; simp at hbr_umulh
  · sym_steps
    sym_branch hbr_isize
    · exfalso; simp only [decide_eq_true_eq] at hbr_isize
      exact Pure.not_isize_max_sub_align_lt (by rw [hmul_new_toNat]; exact hnew62) hal16 hbr_isize
    · sym_branch hbr_old0
      · exfalso; simp only [beq_iff_eq] at hbr_old0; exact hx1_nz hbr_old0
      · sym_steps; rw [hx2]
        have hpre_realloc :
            True ∧ (rb.x5 * rb.x1).toNat = rb.x5.toNat * rb.x1.toNat ∧
            oldPtr ≠ 0#64 ∧ rb.x4.toNat ≤ 16 ∧ rb.x4.toNat ≤ (rb.x5 * rb.x3).toNat ∧
            bs.length ≤ rb.x5.toNat * rb.x1.toNat ∧ 1 ≤ rb.x5.toNat * rb.x1.toNat ∧
            rb.x5.toNat * rb.x1.toNat ≤ (rb.x5 * rb.x3).toNat ∧
            (rb.x5 * rb.x3).toNat ≤ 2 ^ 62 ∧
            canRealloc (rb.x5.toNat * rb.x1.toNat) (rb.x5 * rb.x3).toNat rb.x4.toNat := by
          rw [hmul_old_toNat, hmul_new_toNat]
          exact ⟨trivial, rfl, hold_nz, hal16, hal_le, hbs_le, hold1, hold_le, hnew62, hcan⟩
        sym_call hrealloc_inst
        sym_branch hbr_nz
        · sym_steps; sym_stack_free
          rw [hmul_new_toNat, hmul_new_eq]; sym_ret
        · simp only [bne_eq_false_iff_eq] at hbr_nz
          simp only [hbr_nz, ne_eq, not_true_eq_false, false_and]
          exact reaches_contradict_false (by sep_cancel)

/-! ## 4. Pool-Polymorphic General-Layout `RawVecInner::do_reserve_and_handle` (`140` B) -/

/-- Pool-polymorphic initial-allocation (`oldCap = 0`) contract for `libstd`'s
    `RawVecInner::do_reserve_and_handle` over arbitrary element layout `(elemAlign, elemSize)`. -/
@[expose] def doReserveFreshPoolSpec (heapIn : SepProp) (heapOut : Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (canAlloc : Nat → Nat → Prop)
    (selfPtr oldPtr : BitVec 64) (elemAlign elemSize allocStackNeed : Nat) : AbiSpec where
  stackNeed := 112 + allocStackNeed
  pre := fun rb =>
    let newCap := Pure.rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat)
    let newReq := elemSize * newCap
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      rb.x3 = BitVec.ofNat 64 elemAlign ∧ rb.x4 = BitVec.ofNat 64 elemSize ∧
      1 ≤ elemSize ∧ elemAlign ≤ 16 ∧ elemAlign ≤ elemSize ∧
      newReq ≤ 2 ^ 62 ∧
      canAlloc newReq elemAlign⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    heapIn
  post := fun rb _rb' =>
    let newCap := Pure.rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat)
    let newReq := elemSize * newCap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newReq ∗ block newPtr newReq ∗
      heapOut newReq

#derive_abi_frames doReserveFreshPoolSpec

/-- Pool-polymorphic growth (`1 ≤ oldCap`) contract for `libstd`'s
    `RawVecInner::do_reserve_and_handle` over arbitrary element layout `(elemAlign, elemSize)`. -/
@[expose] def doReserveGrowPoolSpec (heapIn : SepProp) (heapOut : Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (canRealloc : Nat → Nat → Prop)
    (selfPtr oldPtr : BitVec 64) (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8))
    (reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 112 + reallocStackNeed
  pre := fun rb =>
    let oldReq := elemSize * oldCap
    let newCap := Pure.rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat)
    let newReq := elemSize * newCap
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      rb.x3 = BitVec.ofNat 64 elemAlign ∧ rb.x4 = BitVec.ofNat 64 elemSize ∧
      1 ≤ elemSize ∧ elemAlign ≤ 16 ∧ elemAlign ≤ elemSize ∧
      1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ oldReq ∧
      newReq ≤ 2 ^ 62 ∧
      canRealloc newReq elemAlign⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block oldPtr oldReq ∗ heapIn
  post := fun rb _rb' =>
    let newCap := Pure.rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat)
    let newReq := elemSize * newCap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗ ptsTo newPtr .full bs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      block newPtr newReq ∗ heapOut newReq

#derive_abi_frames doReserveGrowPoolSpec

private theorem sp_out_no_wrap {sp : BitVec 64} (h64 : 64 ≤ sp.toNat) :
    ((sp - 64#64) + 8#64).toNat + 24 ≤ 2 ^ 64 := by
  have hsp_lt : sp.toNat < 2 ^ 64 := sp.isLt
  have hsub : (sp - 64#64).toNat = sp.toNat - 64 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 64 ≤ sp.toNat; exact h64)]; rfl
  have hadd : ((sp - 64#64) + 8#64).toNat = (sp.toNat - 64) + 8 := by
    rw [BitVec.toNat_add, hsub]; change (sp.toNat - 64 + 8) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  omega

/-- Pool-polymorphic verification of `libstd`'s `RawVecInner::do_reserve_and_handle` (`140` B) on
    an empty `RawVecInner` (`oldCap = 0`) for any element layout `(elemAlign, elemSize)`. -/
theorem do_reserve_fresh_pool_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heapIn : SepProp) (heapOut : Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (canAlloc : Nat → Nat → Prop) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl)
    (hven_fg : pl.veneerAt
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id
      0x54 = none)
    (hven_shim : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
      0x68 = none)
    (hven_alloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
      0x74 = none)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rustAllocPoolSpec heapIn heapOut block canAlloc allocStackNeed)) :
    AbiCallOk onExit
      (pl.atomAddr
        rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id)
      ctx (doReserveFreshPoolSpec heapIn heapOut block canAlloc selfPtr oldPtr
        elemAlign elemSize allocStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [doReserveFreshPoolSpec]
  refine reaches_pure_4th fun ⟨hx0, hself_bnd, hx3, hx4, hsz1, hal16, hal_le, hreq62, hcan⟩ => ?_
  subst hx0
  have hsum_lt64 : rb.x1.toNat + rb.x2.toNat < 2 ^ 64 :=
    Pure.req_sum_lt_pow64_of_growCap (elemSize := elemSize) (oldCap := 0) hsz1 (by omega)
  have hsz_lt64 : elemSize < 2 ^ 64 := by
    have := Pure.elemSize_le_elemSize_mul (elemSize := elemSize) (oldCap := 0)
      (req := rb.x1.toNat + rb.x2.toNat)
    omega
  have hcap_lt64 : Pure.rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat) < 2 ^ 64 := by
    have := Pure.newCap_le_elemSize_mul (elemSize := elemSize) (oldCap := 0)
      (req := rb.x1.toNat + rb.x2.toNat) hsz1
    omega
  have hfg := finish_grow_fresh_pool_atom_ok heapIn heapOut block canAlloc
    ((rb.sp - 64#64) + 8#64) allocStackNeed hcode_fg hven_shim hven_alloc hshim halloc
  sym_stack_alloc 64; sym_steps
  sym_branch hbr_ovf
  · exfalso; simp at hbr_ovf; omega
  · sym_steps; rw [hx3, hx4]
    have hgrow := grow_cap_reg_gen_fresh (elemSize := elemSize) (x1 := rb.x1) (x2 := rb.x2)
      hsz_lt64 hsum_lt64
    dsimp only [] at hgrow; rw [hgrow]
    have hcap_toNat : (BitVec.ofNat 64 (Pure.rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat))).toNat =
        Pure.rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat) := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt64]
    have hsz_toNat : (BitVec.ofNat 64 elemSize).toNat = elemSize := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz_lt64]
    have hal_toNat : (BitVec.ofNat 64 elemAlign).toNat = elemAlign := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hnew_pos : 1 ≤ elemSize * Pure.rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat) :=
      Nat.mul_pos hsz1 (Pure.rawVecGrowCapGen_pos _ _ _)
    have hal_le_req : elemAlign ≤ elemSize * Pure.rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat) :=
      Nat.le_trans hal_le (Pure.elemSize_le_elemSize_mul)
    have hpre_can :
        canAlloc
          ((BitVec.ofNat 64 elemSize).toNat *
            (BitVec.ofNat 64 (Pure.rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat))).toNat)
          (BitVec.ofNat 64 elemAlign).toNat := by
      rw [hsz_toNat, hcap_toNat, hal_toNat]; exact hcan
    have hpre_fg :
        True ∧ (rb.sp - 64#64 + 8#64).toNat + 24 ≤ 2 ^ 64 ∧ True ∧
        1 ≤ (BitVec.ofNat 64 elemSize).toNat *
          (BitVec.ofNat 64 (Pure.rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat))).toNat ∧
        (BitVec.ofNat 64 elemSize).toNat *
          (BitVec.ofNat 64 (Pure.rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat))).toNat ≤ 2 ^ 62 ∧
        (BitVec.ofNat 64 elemAlign).toNat ≤ 16 ∧
        (BitVec.ofNat 64 elemAlign).toNat ≤
          (BitVec.ofNat 64 elemSize).toNat *
            (BitVec.ofNat 64 (Pure.rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat))).toNat := by
      rw [hsz_toNat, hcap_toNat, hal_toNat]
      exact ⟨trivial, sp_out_no_wrap hsp_bound, trivial, hnew_pos, hreq62, hal16, hal_le_req⟩
    sym_call hfg
    rw [hsz_toNat, hcap_toNat]
    sym_steps; sym_stack_free; sym_ret; sym_pack_post [rb_ret.x0]

/-- Pool-polymorphic verification of `libstd`'s `RawVecInner::do_reserve_and_handle` (`140` B) on
    a non-empty `RawVecInner` (`1 ≤ oldCap`) for any element layout `(elemAlign, elemSize)`. -/
theorem do_reserve_grow_pool_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heapIn : SepProp) (heapOut : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (canRealloc : Nat → Nat → Nat → Prop) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8)) (reallocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl)
    (hven_fg : pl.veneerAt
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id
      0x54 = none)
    (hven_realloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
      0x58 = none)
    (hrealloc : ∀ oldReq : Nat,
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc") ctx
        (rustReallocPoolSpec heapIn (heapOut oldReq) block oldPtr bs oldReq
          (canRealloc oldReq) reallocStackNeed)) :
    AbiCallOk onExit
      (pl.atomAddr
        rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id)
      ctx (doReserveGrowPoolSpec heapIn (heapOut (elemSize * oldCap)) block
        (canRealloc (elemSize * oldCap)) selfPtr oldPtr elemAlign elemSize oldCap bs
        reallocStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [doReserveGrowPoolSpec]
  refine reaches_pure_4th fun ⟨hx0, hself_bnd, hx3, hx4, hsz1, hal16, hal_le, hold1,
    hold_nz, hbs_le, hreq62, hcan⟩ => ?_
  subst hx0
  have hsum_lt64 : rb.x1.toNat + rb.x2.toNat < 2 ^ 64 :=
    Pure.req_sum_lt_pow64_of_growCap (elemSize := elemSize) (oldCap := oldCap) hsz1 (by omega)
  have hdbl_lt64 : 2 * oldCap < 2 ^ 64 :=
    Pure.oldCap_dbl_lt_pow64_of_growCap (elemSize := elemSize) (oldCap := oldCap)
      (req := rb.x1.toNat + rb.x2.toNat) hsz1 (by omega)
  have hsz_lt64 : elemSize < 2 ^ 64 := by
    have := Pure.elemSize_le_elemSize_mul (elemSize := elemSize) (oldCap := oldCap)
      (req := rb.x1.toNat + rb.x2.toNat)
    omega
  have hcap_lt64 : Pure.rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat) < 2 ^ 64 := by
    have := Pure.newCap_le_elemSize_mul (elemSize := elemSize) (oldCap := oldCap)
      (req := rb.x1.toNat + rb.x2.toNat) hsz1
    omega
  have hfg := finish_grow_realloc_pool_atom_ok heapIn heapOut block canRealloc
    ((rb.sp - 64#64) + 8#64) oldPtr bs reallocStackNeed hcode_fg hven_realloc hrealloc
  sym_stack_alloc 64; sym_steps
  sym_branch hbr_ovf
  · exfalso; simp at hbr_ovf; omega
  · sym_steps; rw [hx3, hx4]
    have hgrow := grow_cap_reg_gen (elemSize := elemSize) (oldCap := oldCap)
      (x1 := rb.x1) (x2 := rb.x2) hsz_lt64 hsum_lt64 hdbl_lt64
    dsimp only [] at hgrow; rw [hgrow]
    have hcap_toNat : (BitVec.ofNat 64 (Pure.rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat))).toNat =
        Pure.rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat) := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt64]
    have hold_toNat : (BitVec.ofNat 64 oldCap).toNat = oldCap := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hsz_toNat : (BitVec.ofNat 64 elemSize).toNat = elemSize := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz_lt64]
    have hal_toNat : (BitVec.ofNat 64 elemAlign).toNat = elemAlign := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hold_bv_nz : BitVec.ofNat 64 oldCap ≠ 0#64 := fun h => by
      have hz : (BitVec.ofNat 64 oldCap).toNat = 0 := by rw [h]; rfl
      rw [hold_toNat] at hz; omega
    have hold_le_new : elemSize * oldCap ≤
        elemSize * Pure.rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat) :=
      Nat.mul_le_mul_left elemSize (Nat.le_of_lt (Pure.rawVecGrowCapGen_gt_old _ _ _))
    have hal_le_req : elemAlign ≤
        elemSize * Pure.rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat) :=
      Nat.le_trans hal_le Pure.elemSize_le_elemSize_mul
    have hpre_can :
        canRealloc
          ((BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 oldCap).toNat)
          ((BitVec.ofNat 64 elemSize).toNat *
            (BitVec.ofNat 64 (Pure.rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat))).toNat)
          (BitVec.ofNat 64 elemAlign).toNat := by
      rw [hsz_toNat, hold_toNat, hcap_toNat, hal_toNat]; exact hcan
    have hpre_fg :
        True ∧ (rb.sp - 64#64 + 8#64).toNat + 24 ≤ 2 ^ 64 ∧
        BitVec.ofNat 64 oldCap ≠ 0#64 ∧ True ∧ oldPtr ≠ 0#64 ∧
        bs.length ≤ (BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 oldCap).toNat ∧
        1 ≤ (BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 oldCap).toNat ∧
        (BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 oldCap).toNat ≤
          (BitVec.ofNat 64 elemSize).toNat *
            (BitVec.ofNat 64 (Pure.rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat))).toNat ∧
        (BitVec.ofNat 64 elemSize).toNat *
          (BitVec.ofNat 64 (Pure.rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat))).toNat ≤ 2 ^ 62 ∧
        (BitVec.ofNat 64 elemAlign).toNat ≤ 16 ∧
        (BitVec.ofNat 64 elemAlign).toNat ≤
          (BitVec.ofNat 64 elemSize).toNat *
            (BitVec.ofNat 64 (Pure.rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat))).toNat := by
      rw [hsz_toNat, hold_toNat, hcap_toNat, hal_toNat]
      exact ⟨trivial, sp_out_no_wrap hsp_bound, hold_bv_nz, trivial, hold_nz, hbs_le,
        Nat.mul_pos hsz1 hold1, hold_le_new, hreq62, hal16, hal_le_req⟩
    have hblk_eq : block oldPtr (elemSize * oldCap) =
        block oldPtr ((BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 oldCap).toNat) := by
      rw [hsz_toNat, hold_toNat]
    have htail_eq : ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (elemSize * oldCap - bs.length) =
        ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length)
          ((BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 oldCap).toNat - bs.length) := by
      rw [hsz_toNat, hold_toNat]
    rw [hblk_eq, htail_eq]
    sym_call hfg
    rw [hsz_toNat, hold_toNat, hcap_toNat]
    sym_steps; sym_stack_free; sym_ret; sym_pack_post [rb_ret.x0]

/-! ## 5. Unified `RustRawVecAt` Pool Contract & `RawVecPoolOps` Convenience Wrappers -/

/-- Unified pool-polymorphic `RawVecInner::do_reserve_and_handle` contract over `RustRawVecAt`
    handling both `oldCap = 0` (fresh allocation) and `1 ≤ oldCap` (reallocation growth) under a
    single specification for any `ops : RawVecPoolOps B onExit pl` and any `(elemAlign, elemSize)`. -/
@[expose] def doReservePoolSpec {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : RawVecPoolOps B onExit pl) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8)) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := 112 + Nat.max ops.allocStackNeed ops.reallocStackNeed
  pre := fun rb =>
    let newCap := Pure.rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat)
    let newReq := elemSize * newCap
    ⌜rb.x0 = selfPtr ∧
      rb.x3 = BitVec.ofNat 64 elemAlign ∧ rb.x4 = BitVec.ofNat 64 elemSize ∧
      1 ≤ elemSize ∧ elemAlign ≤ 16 ∧ elemAlign ≤ elemSize ∧
      newReq ≤ maxReq ∧ newReq ≤ 2 ^ 62 ∧
      ops.CanGrow b elemAlign elemSize oldCap newCap⌝ ∗
    RustRawVecAt ops.Block elemSize selfPtr oldCap oldPtr bs maxReq ∗
    ops.Heap b
  post := fun rb _rb' =>
    let newCap := Pure.rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat)
    ∃ₛ newPtr : BitVec 64,
      RustRawVecAt ops.Block elemSize selfPtr newCap newPtr bs maxReq ∗
      ops.Heap (ops.afterGrow b elemSize oldCap newCap)

#derive_abi_frames doReservePoolSpec

/-- Unified pool-polymorphic theorem for `libstd`'s `do_reserve_and_handle` (`140` B) over
    `RustRawVecAt`, dispatching cleanly to fresh (`oldCap = 0`) vs realloc (`1 ≤ oldCap`). -/
theorem do_reserve_pool_atom_ok {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8)) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hcode : ctx ⊢ CodeAtomLoaded
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl)
    (hven_fg : pl.veneerAt
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id
      0x54 = none)
    (hven_realloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
      0x58 = none)
    (hven_shim : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
      0x68 = none)
    (hven_alloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
      0x74 = none) :
    AbiCallOk onExit
      (pl.atomAddr
        rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id)
      ctx (doReservePoolSpec ops selfPtr oldPtr elemAlign elemSize oldCap bs b maxReq) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [doReservePoolSpec, RawVecPoolOps.CanGrow, RawVecPoolOps.afterGrow]
  refine reaches_pure_4th fun ⟨hx0, hx3, hx4, hsz1, hal16, hal_le, hmax, hreq62, hcan⟩ => ?_
  unfold RustRawVecAt
  refine Reaches.mono_pre
    (by sep_perm :
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp (112 + Nat.max ops.allocStackNeed ops.reallocStackNeed) ∗
        (⌜selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
          ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
          ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
          RustVecBufOwn ops.Block elemSize oldCap oldPtr bs maxReq) ∗
        ops.Heap b ⊢
      ⌜selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (112 + Nat.max ops.allocStackNeed ops.reallocStackNeed) ∗
          ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
          ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
          RustVecBufOwn ops.Block elemSize oldCap oldPtr bs maxReq ∗
          ops.Heap b)) ?_
  refine Reaches.pure_left fun ⟨hself_nz, hself_al, hself_bnd⟩ => ?_
  let newCap := Pure.rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat)
  have hnew_pos : 0 < newCap := Pure.rawVecGrowCapGen_pos _ _ _
  by_cases hold_pos : 0 < oldCap
  · simp only [hold_pos, ↓reduceIte] at hcan ⊢
    rw [RustVecBufOwn.pos_eq hold_pos]
    refine Reaches.mono_pre
      (by sep_perm :
        ctx ∗ regsOwn rb ∗ StackBelow rb.sp (112 + Nat.max ops.allocStackNeed ops.reallocStackNeed) ∗
          ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
          ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
          (⌜bs.length ≤ elemSize * oldCap ∧ elemSize * oldCap ≤ maxReq ∧ oldPtr ≠ 0#64 ∧
            oldPtr.toNat < 2 ^ 63 ∧
            (0 < oldCap → oldPtr.toNat % 16 = 0 ∧
              oldPtr.toNat + elemSize * oldCap ≤ USER_VA_LIMIT ∧
              oldPtr.toNat + elemSize * oldCap ≤ 2 ^ 64)⌝ ∗
            ptsTo oldPtr .full bs ∗
            ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (elemSize * oldCap - bs.length) ∗
            ops.Block oldPtr (elemSize * oldCap)) ∗
          ops.Heap b ⊢
        ⌜bs.length ≤ elemSize * oldCap ∧ elemSize * oldCap ≤ maxReq ∧ oldPtr ≠ 0#64 ∧
          oldPtr.toNat < 2 ^ 63 ∧
          (0 < oldCap → oldPtr.toNat % 16 = 0 ∧
            oldPtr.toNat + elemSize * oldCap ≤ USER_VA_LIMIT ∧
            oldPtr.toNat + elemSize * oldCap ≤ 2 ^ 64)⌝ ∗
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (112 + Nat.max ops.allocStackNeed ops.reallocStackNeed) ∗
            ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
            ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
            ptsTo oldPtr .full bs ∗
            ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (elemSize * oldCap - bs.length) ∗
            ops.Block oldPtr (elemSize * oldCap) ∗ ops.Heap b)) ?_
    refine Reaches.pure_left fun ⟨hbs_le, _, hold_nz, _, _⟩ => ?_
    have hcall := do_reserve_grow_pool_atom_ok (ops.Heap b)
      (fun oldReq newReq => ops.Heap (ops.afterRealloc b oldReq newReq))
      ops.Block (ops.CanRealloc b)
      selfPtr oldPtr elemAlign elemSize oldCap bs ops.reallocStackNeed
      hcode hcode_fg hven_fg hven_realloc
      (fun oldReq => AbiCallOk.mono_ctx hops_ctx (ops.rust_realloc_ok oldPtr bs oldReq b))
      rb (112 + Nat.max ops.allocStackNeed ops.reallocStackNeed) hsp
      (Nat.add_le_add_left (Nat.le_max_right _ _) 112)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall)
    · dsimp only [doReserveGrowPoolSpec]
      have hp : rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
          rb.x3 = BitVec.ofNat 64 elemAlign ∧ rb.x4 = BitVec.ofNat 64 elemSize ∧
          1 ≤ elemSize ∧ elemAlign ≤ 16 ∧ elemAlign ≤ elemSize ∧
          1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ elemSize * oldCap ∧
          elemSize * newCap ≤ 2 ^ 62 ∧
          ops.CanRealloc b (elemSize * oldCap) (elemSize * newCap) elemAlign :=
        ⟨hx0, hself_bnd, hx3, hx4, hsz1, hal16, hal_le, hold_pos, hold_nz, hbs_le, hreq62, hcan⟩
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left hp Entails.rfl))))
      sep_perm
    · intro pc'
      dsimp only [doReserveGrowPoolSpec]
      refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      refine sepExists_elim fun newPtr => ?_
      refine pure_sepConj_elim_left fun ⟨hnew_nz, hnew_al, hnew_va, hnew_bnd64⟩ => ?_
      refine Entails.trans ?_ (sepExists_intro _ newPtr)
      have hbs_le_new : bs.length ≤ elemSize * newCap :=
        Nat.le_trans hbs_le (Nat.mul_le_mul_left elemSize
          (Nat.le_of_lt (Pure.rawVecGrowCapGen_gt_old _ _ _)))
      have hnew_lt63 : newPtr.toNat < 2 ^ 63 := AtomSep.ABI.Rust.user_va_lt_two_pow_63 hnew_va
      rw [RustVecBufOwn.pos_eq hnew_pos]
      refine Entails.trans
        (by sep_perm :
          ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
            ptsToU64 (selfPtr + 8#64) .full newPtr ∗
            ptsTo newPtr .full bs ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (elemSize * newCap - bs.length) ∗
            ops.Block newPtr (elemSize * newCap) ∗
            ops.Heap (ops.afterRealloc b (elemSize * oldCap) (elemSize * newCap)) ⊢
          (ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
            ptsToU64 (selfPtr + 8#64) .full newPtr ∗
            (ptsTo newPtr .full bs ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (elemSize * newCap - bs.length) ∗
              ops.Block newPtr (elemSize * newCap))) ∗
            ops.Heap (ops.afterRealloc b (elemSize * oldCap) (elemSize * newCap))) ?_
      refine sepConj_mono_left _ (pure_sepConj_intro_left ⟨hself_nz, hself_al, hself_bnd⟩
        (sepConj_mono_right _ (sepConj_mono_right _
          (pure_sepConj_intro_left
            ⟨hbs_le_new, hmax, hnew_nz, hnew_lt63, fun _ => ⟨hnew_al, hnew_va, hnew_bnd64⟩⟩
            Entails.rfl))))
  · obtain rfl : oldCap = 0 := by omega
    simp only [Nat.lt_irrefl, ↓reduceIte] at hcan ⊢
    rw [RustVecBufOwn.zero_eq]
    refine Reaches.mono_pre
      (by sep_perm :
        ctx ∗ regsOwn rb ∗ StackBelow rb.sp (112 + Nat.max ops.allocStackNeed ops.reallocStackNeed) ∗
          ptsToU64 selfPtr .full 0#64 ∗
          ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
          (⌜bs.length ≤ 0 ∧ 0 ≤ maxReq ∧ oldPtr ≠ 0#64 ∧ oldPtr.toNat < 2 ^ 63 ∧
            (0 < 0 → oldPtr.toNat % 16 = 0 ∧ oldPtr.toNat + 0 ≤ USER_VA_LIMIT ∧
              oldPtr.toNat + 0 ≤ 2 ^ 64)⌝ ∗ ⌜bs = []⌝) ∗
          ops.Heap b ⊢
        ⌜bs = []⌝ ∗
          (⌜bs.length ≤ 0 ∧ 0 ≤ maxReq ∧ oldPtr ≠ 0#64 ∧ oldPtr.toNat < 2 ^ 63 ∧
            (0 < 0 → oldPtr.toNat % 16 = 0 ∧ oldPtr.toNat + 0 ≤ USER_VA_LIMIT ∧
              oldPtr.toNat + 0 ≤ 2 ^ 64)⌝ ∗
            (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (112 + Nat.max ops.allocStackNeed ops.reallocStackNeed) ∗
              ptsToU64 selfPtr .full 0#64 ∗
              ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
              ops.Heap b))) ?_
    refine Reaches.pure_left fun hbs => Reaches.pure_left fun _ => ?_
    subst hbs
    have hcall := do_reserve_fresh_pool_atom_ok (ops.Heap b)
      (fun newReq => ops.Heap (ops.afterAlloc b newReq))
      ops.Block (ops.CanAlloc b)
      selfPtr oldPtr elemAlign elemSize ops.allocStackNeed
      hcode hcode_fg hven_fg hven_shim hven_alloc
      (AbiCallOk.mono_ctx hops_ctx ops.no_alloc_shim_ok)
      (AbiCallOk.mono_ctx hops_ctx (ops.rust_alloc_ok b))
      rb (112 + Nat.max ops.allocStackNeed ops.reallocStackNeed) hsp
      (Nat.add_le_add_left (Nat.le_max_left _ _) 112)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall)
    · dsimp only [doReserveFreshPoolSpec]
      have hp : rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
          rb.x3 = BitVec.ofNat 64 elemAlign ∧ rb.x4 = BitVec.ofNat 64 elemSize ∧
          1 ≤ elemSize ∧ elemAlign ≤ 16 ∧ elemAlign ≤ elemSize ∧
          elemSize * newCap ≤ 2 ^ 62 ∧
          ops.CanAlloc b (elemSize * newCap) elemAlign :=
        ⟨hx0, hself_bnd, hx3, hx4, hsz1, hal16, hal_le, hreq62, hcan⟩
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left hp Entails.rfl))))
      sep_perm
    · intro pc'
      dsimp only [doReserveFreshPoolSpec]
      refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      refine sepExists_elim fun newPtr => ?_
      refine pure_sepConj_elim_left fun ⟨hnew_nz, hnew_al, hnew_va, hnew_bnd64⟩ => ?_
      refine Entails.trans ?_ (sepExists_intro _ newPtr)
      have hnew_lt63 : newPtr.toNat < 2 ^ 63 := AtomSep.ABI.Rust.user_va_lt_two_pow_63 hnew_va
      rw [RustVecBufOwn.pos_eq hnew_pos]
      simp only [List.length_nil, Nat.sub_zero, ptsTo_nil, emp_sepConj, BitVec.add_zero]
      refine Entails.trans
        (by sep_perm :
          ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
            ptsToU64 (selfPtr + 8#64) .full newPtr ∗
            ptsToUninit newPtr (elemSize * newCap) ∗
            ops.Block newPtr (elemSize * newCap) ∗
            ops.Heap (ops.afterAlloc b (elemSize * newCap)) ⊢
          (ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
            ptsToU64 (selfPtr + 8#64) .full newPtr ∗
            (ptsToUninit newPtr (elemSize * newCap) ∗
              ops.Block newPtr (elemSize * newCap))) ∗
            ops.Heap (ops.afterAlloc b (elemSize * newCap))) ?_
      refine sepConj_mono_left _ (pure_sepConj_intro_left ⟨hself_nz, hself_al, hself_bnd⟩
        (sepConj_mono_right _ (sepConj_mono_right _
          (pure_sepConj_intro_left
            ⟨Nat.zero_le _, hmax, hnew_nz, hnew_lt63, fun _ => ⟨hnew_al, hnew_va, hnew_bnd64⟩⟩
            Entails.rfl))))

/-- Symbol-addressed wrapper for `finish_grow_fresh_pool_atom_ok`. -/
theorem finish_grow_fresh_pool_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heapIn : SepProp) (heapOut : Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (canAlloc : Nat → Nat → Prop) (outPtr : BitVec 64) (allocStackNeed : Nat)
    (hsym : pl.symAddr "_RNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3std" =
      pl.atomAddr rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl)
    (hven_shim : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
      0x68 = none)
    (hven_alloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
      0x74 = none)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rustAllocPoolSpec heapIn heapOut block canAlloc allocStackNeed)) :
    AbiCallOk onExit
      (pl.symAddr "_RNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3std")
      ctx (finishGrowFreshPoolSpec heapIn heapOut block canAlloc outPtr allocStackNeed) := by
  rw [hsym]
  exact finish_grow_fresh_pool_atom_ok heapIn heapOut block canAlloc outPtr allocStackNeed
    hcode hven_shim hven_alloc hshim halloc

/-- Symbol-addressed wrapper for `finish_grow_realloc_pool_atom_ok`. -/
theorem finish_grow_realloc_pool_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heapIn : SepProp) (heapOut : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (canRealloc : Nat → Nat → Nat → Prop) (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (reallocStackNeed : Nat)
    (hsym : pl.symAddr "_RNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3std" =
      pl.atomAddr rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl)
    (hven_realloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
      0x58 = none)
    (hrealloc : ∀ oldReq : Nat,
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc") ctx
        (rustReallocPoolSpec heapIn (heapOut oldReq) block oldPtr bs oldReq
          (canRealloc oldReq) reallocStackNeed)) :
    AbiCallOk onExit
      (pl.symAddr "_RNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3std")
      ctx (finishGrowReallocPoolSpec heapIn heapOut block canRealloc outPtr oldPtr bs
        reallocStackNeed) := by
  rw [hsym]
  exact finish_grow_realloc_pool_atom_ok heapIn heapOut block canRealloc outPtr oldPtr bs
    reallocStackNeed hcode hven_realloc hrealloc

/-- Symbol-addressed wrapper for `do_reserve_pool_atom_ok`. -/
theorem do_reserve_pool_sym_ok {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8)) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hsym : pl.symAddr "_RINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3std" =
      pl.atomAddr rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hcode : ctx ⊢ CodeAtomLoaded
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl)
    (hven_fg : pl.veneerAt
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id
      0x54 = none)
    (hven_realloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
      0x58 = none)
    (hven_shim : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
      0x68 = none)
    (hven_alloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
      0x74 = none) :
    AbiCallOk onExit
      (pl.symAddr "_RINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3std")
      ctx (doReservePoolSpec ops selfPtr oldPtr elemAlign elemSize oldCap bs b maxReq) := by
  rw [hsym]
  exact do_reserve_pool_atom_ok ops selfPtr oldPtr elemAlign elemSize oldCap bs b maxReq
    hops_ctx hcode hcode_fg hven_fg hven_realloc hven_shim hven_alloc

end VerifiedLibraries.RustStd

end
