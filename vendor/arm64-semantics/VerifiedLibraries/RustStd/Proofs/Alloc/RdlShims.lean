/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.RustStd.Proofs.Pure.RawVecPure
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms

/-!
# Rust Default Allocator Shims & Outlined Prologue Helpers (`VerifiedLibraries.RustStd.Proofs.Alloc.RdlShims`)

Verifies 5 `RustStd` code atoms over the existential `MallocngIface`:
1. `_RNvCs1njKG4L9aB3_7___rustc11___rdl_alloc` (`__rdl_alloc`)
2. `_RNvCs1njKG4L9aB3_7___rustc13___rdl_dealloc` (`__rdl_dealloc`)
3. `_RNvCs1njKG4L9aB3_7___rustc13___rdl_realloc` (`__rdl_realloc`)
4. `OUTLINED_FUNCTION_72` (compiler-outlined panic-location `adrp+add` helper)
5. `OUTLINED_FUNCTION_31` (compiler-outlined `OnceLock::initialize` -> `Once::call` tail-call shim)
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng

/-! ## 1. `__rdl_alloc` -/

def rdlAllocCtx {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) : SepProp :=
  CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl ∗ m.Ctx

instance instSepPersistentRdlAllocCtx {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) : SepPersistent (rdlAllocCtx pl m) := by
  unfold rdlAllocCtx
  infer_instance

/-- Non-OOM contract for `__rdl_alloc(size, align)` / `__rust_alloc(size, align)` on the
    `align ≤ 16 ∧ align ≤ size` fast path delegating to `malloc(size)`. -/
def rdlAllocSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let req := rb.x0.toNat
    let align := rb.x1.toNat
    ⌜1 ≤ req ∧
      req ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      align ≤ 16 ∧
      align ≤ req ∧
      Mallocng.Pure.mallocPhysCost req ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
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
    heap (physAvail - Mallocng.Pure.mallocPhysCost req)
      (slotsAvail - Mallocng.Pure.mallocSlotsCost req)

#derive_abi_frames rdlAllocSpec

theorem rdl_alloc_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id 0x18 = none) :
    AbiCallOk onExit (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id)
      (rdlAllocCtx pl m)
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed) := by
  have hm_ctx : rdlAllocCtx pl m ⊢ m.Ctx := sepConj_elim_right _ _
  have hcode : rdlAllocCtx pl m ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl :=
    sepConj_elim_left _ _
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [rdlAllocSpec]
  have hpure_front :
      (rdlAllocCtx pl m ∗
        regsOwn rb ∗
        StackBelow rb.sp m.mallocStackNeed ∗
        (⌜1 ≤ rb.x0.toNat ∧
          rb.x0.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          rb.x1.toNat ≤ 16 ∧
          rb.x1.toNat ≤ rb.x0.toNat ∧
          Mallocng.Pure.mallocPhysCost rb.x0.toNat ≤ physAvail ∧
          Mallocng.Pure.mallocSlotsCost rb.x0.toNat ≤ slotsAvail⌝ ∗
        m.Heap physAvail slotsAvail)) =
      (⌜1 ≤ rb.x0.toNat ∧
          rb.x0.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          rb.x1.toNat ≤ 16 ∧
          rb.x1.toNat ≤ rb.x0.toNat ∧
          Mallocng.Pure.mallocPhysCost rb.x0.toNat ≤ physAvail ∧
          Mallocng.Pure.mallocSlotsCost rb.x0.toNat ≤ slotsAvail⌝ ∗
        (rdlAllocCtx pl m ∗
          regsOwn rb ∗
          StackBelow rb.sp m.mallocStackNeed ∗
          m.Heap physAvail slotsAvail)) := by ac_rfl
  rw [hpure_front]
  refine Reaches.pure_left fun ⟨hreq1, hreqMax, halign16, halignReq, hphys, hslots⟩ => ?_
  sym_steps
  sym_branch hbr
  · exfalso
    simp [BitVec.lt_def] at hbr
    omega
  · sym_steps
    sym_branch hbr2
    · exfalso
      simp [BitVec.lt_def] at hbr2
      omega
    · sym_steps
      have hmalloc := m.malloc_ok_in_ctx hm_ctx physAvail slotsAvail
      sym_call hmalloc

@[fn_spec "_RNvCs1njKG4L9aB3_7___rustc11___rdl_alloc"]
theorem rdl_alloc_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat)
    (hsym : pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc11___rdl_alloc" =
      pl.atomAddr rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id 0x18 = none) :
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc11___rdl_alloc")
      (rdlAllocCtx pl m)
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed) := by
  rw [hsym]
  exact rdl_alloc_atom_ok m physAvail slotsAvail hven

/-! ## 2. `__rdl_dealloc` -/

def rdlDeallocCtx {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) : SepProp :=
  CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl ∗ m.Ctx

instance instSepPersistentRdlDeallocCtx {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) : SepPersistent (rdlDeallocCtx pl m) := by
  unfold rdlDeallocCtx
  infer_instance

theorem rdl_dealloc_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (refund physAvail slotsAvail : Nat)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id 0x0 = none) :
    AbiCallOk onExit (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id)
      (rdlDeallocCtx pl m)
      (freeBudgetSpec m.Heap m.Block refund physAvail slotsAvail m.freeStackNeed) := by
  have hcode : rdlDeallocCtx pl m ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl :=
    sepConj_elim_left _ _
  have hm_ctx : rdlDeallocCtx pl m ⊢ m.Ctx := sepConj_elim_right _ _
  have hfree := m.free_ok_in_ctx hm_ctx refund physAvail slotsAvail
  have hrel :
      relocSiteAt rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.relocs 0 =
        some { offset := 0x0, kind := .jump26, target := .sym "free" false, addend := 0 } := by
    decide
  have htgt :
      pl.callTarget rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id 0 (.sym "free" false) =
        pl.symAddr "free" := by
    simp [LinkPlacement.callTarget, hven, LinkPlacement.targetBase]
  rw [← htgt] at hfree
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  have hpc :
      pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id =
        pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id + BitVec.ofNat 64 0 := by
    simp
  rw [hpc]
  exact step_atom_tail_jump26 hcode hrel (hndef := rfl) (hsp := hsp) (hcap := Nat.le_refl _)
    (hok := hfree)

@[fn_spec "_RNvCs1njKG4L9aB3_7___rustc13___rdl_dealloc"]
theorem rdl_dealloc_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (refund physAvail slotsAvail : Nat)
    (hsym : pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc13___rdl_dealloc" =
      pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id 0x0 = none) :
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc13___rdl_dealloc")
      (rdlDeallocCtx pl m)
      (freeBudgetSpec m.Heap m.Block refund physAvail slotsAvail m.freeStackNeed) := by
  rw [hsym]
  exact rdl_dealloc_atom_ok m refund physAvail slotsAvail hven

theorem rdl_dealloc_block_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (req physAvail slotsAvail : Nat)
    (hsym : pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc13___rdl_dealloc" =
      pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id 0x0 = none) :
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc13___rdl_dealloc")
      (rdlDeallocCtx pl m)
      (freeBlockBudgetSpec m.Heap m.Block ptr req physAvail slotsAvail m.freeStackNeed) := by
  rw [hsym]
  have hcode : rdlDeallocCtx pl m ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl :=
    sepConj_elim_left _ _
  have hm_ctx : rdlDeallocCtx pl m ⊢ m.Ctx := sepConj_elim_right _ _
  have hfree := m.free_block_ok_in_ctx hm_ctx ptr req physAvail slotsAvail
  have hrel :
      relocSiteAt rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.relocs 0 =
        some { offset := 0x0, kind := .jump26, target := .sym "free" false, addend := 0 } := by
    decide
  have htgt :
      pl.callTarget rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id 0 (.sym "free" false) =
        pl.symAddr "free" := by
    simp [LinkPlacement.callTarget, hven, LinkPlacement.targetBase]
  rw [← htgt] at hfree
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  have hpc :
      pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id =
        pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id + BitVec.ofNat 64 0 := by
    simp
  rw [hpc]
  exact step_atom_tail_jump26 hcode hrel (hndef := rfl) (hsp := hsp) (hcap := Nat.le_refl _)
    (hok := hfree)

/-! ## 3. `__rdl_realloc` -/

def rdlReallocCtx {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) : SepProp :=
  CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom pl ∗ m.Ctx

instance instSepPersistentRdlReallocCtx {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) : SepPersistent (rdlReallocCtx pl m) := by
  unfold rdlReallocCtx
  infer_instance

/-- Non-OOM growth contract for `__rdl_realloc(ptr, old_size, align, new_size)` /
    `__rust_realloc(ptr, old_size, align, new_size)` (`rb.x0 = ptr`, `rb.x2 = align`,
    `rb.x3 = new_size`) on the `align ≤ 16 ∧ align ≤ new_size` fast path delegating to
    `realloc(ptr, new_size)`. -/
def rdlReallocGrowSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq : Nat)
    (physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let align := rb.x2.toNat
    let newReq := rb.x3.toNat
    ⌜rb.x0 = ptr ∧
      ptr ≠ 0#64 ∧
      align ≤ 16 ∧
      align ≤ newReq ∧
      bs.length ≤ oldReq ∧
      oldReq ≤ newReq ∧
      1 ≤ newReq ∧
      newReq ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      Mallocng.Pure.reallocPhysCost newReq ≤ physAvail ∧
      Mallocng.Pure.reallocSlotsCost newReq ≤ slotsAvail⌝ ∗
    ptsTo ptr .full bs ∗
    ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block ptr oldReq ∗
    heap physAvail slotsAvail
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
    heap (physAvail - Mallocng.Pure.reallocPhysCost newReq + Mallocng.Pure.freePhysRefund oldReq)
      (slotsAvail - Mallocng.Pure.reallocSlotsCost newReq)

#derive_abi_frames rdlReallocGrowSpec

theorem rdl_realloc_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (bs : List (BitVec 8))
    (oldReq physAvail slotsAvail : Nat)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id 0x40 = none) :
    AbiCallOk onExit (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id)
      (rdlReallocCtx pl m)
      (rdlReallocGrowSpec m.Heap m.Block ptr bs oldReq physAvail slotsAvail
        (Nat.max 64 m.reallocStackNeed)) := by
  have hm_ctx : rdlReallocCtx pl m ⊢ m.Ctx := sepConj_elim_right _ _
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [rdlReallocGrowSpec]
  have hpure_front :
      (rdlReallocCtx pl m ∗
        regsOwn rb ∗
        StackBelow rb.sp (Nat.max 64 m.reallocStackNeed) ∗
        (⌜rb.x0 = ptr ∧
          ptr ≠ 0#64 ∧
          rb.x2.toNat ≤ 16 ∧
          rb.x2.toNat ≤ rb.x3.toNat ∧
          bs.length ≤ oldReq ∧
          oldReq ≤ rb.x3.toNat ∧
          1 ≤ rb.x3.toNat ∧
          rb.x3.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          Mallocng.Pure.reallocPhysCost rb.x3.toNat ≤ physAvail ∧
          Mallocng.Pure.reallocSlotsCost rb.x3.toNat ≤ slotsAvail⌝ ∗
        ptsTo ptr .full bs ∗
        ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
        m.Block ptr oldReq ∗
        m.Heap physAvail slotsAvail)) =
      (⌜rb.x0 = ptr ∧
          ptr ≠ 0#64 ∧
          rb.x2.toNat ≤ 16 ∧
          rb.x2.toNat ≤ rb.x3.toNat ∧
          bs.length ≤ oldReq ∧
          oldReq ≤ rb.x3.toNat ∧
          1 ≤ rb.x3.toNat ∧
          rb.x3.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          Mallocng.Pure.reallocPhysCost rb.x3.toNat ≤ physAvail ∧
          Mallocng.Pure.reallocSlotsCost rb.x3.toNat ≤ slotsAvail⌝ ∗
        (rdlReallocCtx pl m ∗
          regsOwn rb ∗
          StackBelow rb.sp (Nat.max 64 m.reallocStackNeed) ∗
          ptsTo ptr .full bs ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          m.Block ptr oldReq ∗
          m.Heap physAvail slotsAvail)) := by ac_rfl
  rw [hpure_front]
  refine Reaches.pure_left fun ⟨hx0, hne, halign16, halignNew, hbsOld, holdNew, hnew1, hnewMax, hphys, hslots⟩ => ?_
  subst hx0
  sym_stack_alloc 64
  sym_steps
  sym_branch hbr
  · exfalso
    simp [BitVec.lt_def] at hbr
    omega
  · sym_steps
    sym_branch hbr2
    · exfalso
      simp [BitVec.lt_def] at hbr2
      omega
    · sym_steps
      sym_stack_free
      have hx19_restore :
          word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 rb.x20 ++ leBytes64 rb.x19) 0 16) 8 =
            rb.x19 := by
        simp [AtomSep.Pure.readSlice, List.take_of_length_le]
      have hx20_restore :
          word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 rb.x20 ++ leBytes64 rb.x19) 0 16) 0 =
            rb.x20 := by
        simp [AtomSep.Pure.readSlice, List.take_of_length_le]
      rw [hx19_restore, hx20_restore]
      have hpre_exact :
          rb.x0 ≠ 0#64 ∧ bs.length ≤ oldReq ∧ oldReq ≤ rb.x3.toNat ∧
            1 ≤ rb.x3.toNat ∧ rb.x3.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
            Mallocng.Pure.reallocPhysCost rb.x3.toNat ≤ physAvail ∧
            Mallocng.Pure.reallocSlotsCost rb.x3.toNat ≤ slotsAvail :=
        ⟨hne, hbsOld, holdNew, hnew1, hnewMax, hphys, hslots⟩
      have hrealloc := m.realloc_ok_in_ctx hm_ctx rb.x0 bs oldReq physAvail slotsAvail
      sym_call hrealloc

@[fn_spec "_RNvCs1njKG4L9aB3_7___rustc13___rdl_realloc"]
theorem rdl_realloc_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (bs : List (BitVec 8))
    (oldReq physAvail slotsAvail : Nat)
    (hsym : pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc13___rdl_realloc" =
      pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id 0x40 = none) :
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc13___rdl_realloc")
      (rdlReallocCtx pl m)
      (rdlReallocGrowSpec m.Heap m.Block ptr bs oldReq physAvail slotsAvail
        (Nat.max 64 m.reallocStackNeed)) := by
  rw [hsym]
  exact rdl_realloc_atom_ok m ptr bs oldReq physAvail slotsAvail hven

/-! ## 4. `OUTLINED_FUNCTION_72` -/

/-- Compiler-outlined helper `OUTLINED_FUNCTION_72`: loads the panic-location `.rodata` pointer
    `pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_5AtomId` into `x4` while preserving all
    other caller-saved general-purpose registers (`x0..x3`, `x5..x15`, `x17`, `x18`). -/
def outlinedFunction72Spec (pl : LinkPlacement) : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0 ∧
      rb'.x1 = rb.x1 ∧
      rb'.x2 = rb.x2 ∧
      rb'.x3 = rb.x3 ∧
      rb'.x4 = pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_5AtomId ∧
      rb'.x5 = rb.x5 ∧
      rb'.x6 = rb.x6 ∧
      rb'.x7 = rb.x7 ∧
      rb'.x8 = rb.x8 ∧
      rb'.x9 = rb.x9 ∧
      rb'.x10 = rb.x10 ∧
      rb'.x11 = rb.x11 ∧
      rb'.x12 = rb.x12 ∧
      rb'.x13 = rb.x13 ∧
      rb'.x14 = rb.x14 ∧
      rb'.x15 = rb.x15 ∧
      rb'.x17 = rb.x17 ∧
      rb'.x18 = rb.x18⌝

#derive_abi_frames outlinedFunction72Spec

theorem outlined_function_72_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr oUTLINED_FUNCTION_72Atom.id)
      (CodeAtomLoaded oUTLINED_FUNCTION_72Atom pl)
      (outlinedFunction72Spec pl) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [outlinedFunction72Spec]
  sym_steps
  sym_ret

/-! ## 5. `OUTLINED_FUNCTION_31` -/

/-- General compositional contract for `OUTLINED_FUNCTION_31`, which materializes the 24-byte
    `OnceLock::initialize` closure environment `[sp .. sp + 24) := (x8, x9, x10)`, sets
    `x1 := 1#64` (`ignore_poisoning = true`) and `x2 := sp + 16#64`, and tail-jumps to
    `Once::call` under any `callSpec` whose precondition consumes the newly written 24-byte slot
    (or leaves it framed via `outlinedFunction31FrameSpec` below). -/
def outlinedFunction31EnvSpec (stackNeed : Nat)
    (extraPre : MachineRegs → SepProp)
    (outPost : MachineRegs → MachineRegs → SepProp) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.sp.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb.sp 24 ∗
    extraPre rb
  post := outPost

/-- Specialization of `OUTLINED_FUNCTION_31` when `callSpec` does not touch the 24-byte
    caller-stack closure slot `[sp .. sp + 24)` (e.g. `Once::call` on an already-`COMPLETE`
    `Once`). -/
def outlinedFunction31FrameSpec (callSpec : AbiSpec) : AbiSpec where
  stackNeed := callSpec.stackNeed
  pre := fun rb =>
    ⌜rb.sp.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb.sp 24 ∗
    callSpec.pre { rb with x1 := 1#64, x2 := rb.sp + 16#64 }
  post := fun rb rb' =>
    ptsToU64 rb.sp .full rb.x8 ∗
    ptsToU64 (rb.sp + 8#64) .full rb.x9 ∗
    ptsToU64 (rb.sp + 16#64) .full rb.x10 ∗
    callSpec.post { rb with x1 := 1#64, x2 := rb.sp + 16#64 } rb'

theorem outlined_function_31_frame_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded oUTLINED_FUNCTION_31Atom pl)
    (hven : pl.veneerAt oUTLINED_FUNCTION_31Atom.id 0x10 = none)
    (callSpec : AbiSpec)
    (hcall : AbiCallOk onExit
      (pl.symAddr "_RNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4call")
      ctx callSpec) :
    AbiCallOk onExit (pl.atomAddr oUTLINED_FUNCTION_31Atom.id) ctx
      (outlinedFunction31FrameSpec callSpec) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [outlinedFunction31FrameSpec]
  have hpure_front :
      (ctx ∗
        regsOwn rb ∗
        StackBelow rb.sp callSpec.stackNeed ∗
        (⌜rb.sp.toNat + 24 ≤ 2 ^ 64⌝ ∗
          ptsToUninit rb.sp 24 ∗
          callSpec.pre { rb with x1 := 1#64, x2 := rb.sp + 16#64 })) =
      (⌜rb.sp.toNat + 24 ≤ 2 ^ 64⌝ ∗
        (ctx ∗
          regsOwn rb ∗
          StackBelow rb.sp callSpec.stackNeed ∗
          ptsToUninit rb.sp 24 ∗
          callSpec.pre { rb with x1 := 1#64, x2 := rb.sp + 16#64 })) := by ac_rfl
  rw [hpure_front]
  refine Reaches.pure_left fun hsp24 => ?_
  sym_steps
  sym_call hcall
  rw [ptsTo_append (by simp)]
  exact Entails.rfl

theorem outlined_function_31_env_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded oUTLINED_FUNCTION_31Atom pl)
    (hven : pl.veneerAt oUTLINED_FUNCTION_31Atom.id 0x10 = none)
    (callSpec : AbiSpec)
    {extraPre : MachineRegs → SepProp}
    {frameR : MachineRegs → SepProp}
    {outPost : MachineRegs → MachineRegs → SepProp}
    (hpre : ∀ rb : MachineRegs,
      (ptsToU64 rb.sp .full rb.x8 ∗
        ptsToU64 (rb.sp + 8#64) .full rb.x9 ∗
        ptsToU64 (rb.sp + 16#64) .full rb.x10 ∗
        extraPre rb) ⊢
      (callSpec.pre { rb with x1 := 1#64, x2 := rb.sp + 16#64 } ∗ frameR rb))
    (hpost : ∀ rb rb' : MachineRegs,
      CalleeSavedPreserved rb rb' →
      (callSpec.post { rb with x1 := 1#64, x2 := rb.sp + 16#64 } rb' ∗ frameR rb) ⊢
      outPost rb rb')
    (hcall : AbiCallOk onExit
      (pl.symAddr "_RNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4call")
      ctx callSpec) :
    AbiCallOk onExit (pl.atomAddr oUTLINED_FUNCTION_31Atom.id) ctx
      (outlinedFunction31EnvSpec callSpec.stackNeed extraPre outPost) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [outlinedFunction31EnvSpec]
  have hpure_front :
      (ctx ∗
        regsOwn rb ∗
        StackBelow rb.sp callSpec.stackNeed ∗
        (⌜rb.sp.toNat + 24 ≤ 2 ^ 64⌝ ∗
          ptsToUninit rb.sp 24 ∗
          extraPre rb)) =
      (⌜rb.sp.toNat + 24 ≤ 2 ^ 64⌝ ∗
        (ctx ∗
          regsOwn rb ∗
          StackBelow rb.sp callSpec.stackNeed ∗
          ptsToUninit rb.sp 24 ∗
          extraPre rb)) := by ac_rfl
  rw [hpure_front]
  refine Reaches.pure_left fun hsp24 => ?_
  sym_steps
  have hsimd_eq :
      ({ v0 := rb.simd.v0, v1 := rb.simd.v1, v2 := rb.simd.v2, v3 := rb.simd.v3
         v4 := rb.simd.v4, v5 := rb.simd.v5, v6 := rb.simd.v6, v7 := rb.simd.v7
         v8 := rb.simd.v8, v9 := rb.simd.v9, v10 := rb.simd.v10, v11 := rb.simd.v11
         v12 := rb.simd.v12, v13 := rb.simd.v13, v14 := rb.simd.v14, v15 := rb.simd.v15
         v16 := rb.simd.v16, v17 := rb.simd.v17, v18 := rb.simd.v18, v19 := rb.simd.v19
         v20 := rb.simd.v20, v21 := rb.simd.v21, v22 := rb.simd.v22, v23 := rb.simd.v23
         v24 := rb.simd.v24, v25 := rb.simd.v25, v26 := rb.simd.v26, v27 := rb.simd.v27
         v28 := rb.simd.v28, v29 := rb.simd.v29, v30 := rb.simd.v30, v31 := rb.simd.v31 } :
        SimdRegs) = rb.simd := by
    cases rb.simd; rfl
  have hrb_eq :
      ({ rb with
        x1 := BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)
        x2 := rb.sp + 16#64
        simd :=
          { v0 := rb.simd.v0, v1 := rb.simd.v1, v2 := rb.simd.v2, v3 := rb.simd.v3
            v4 := rb.simd.v4, v5 := rb.simd.v5, v6 := rb.simd.v6, v7 := rb.simd.v7
            v8 := rb.simd.v8, v9 := rb.simd.v9, v10 := rb.simd.v10, v11 := rb.simd.v11
            v12 := rb.simd.v12, v13 := rb.simd.v13, v14 := rb.simd.v14, v15 := rb.simd.v15
            v16 := rb.simd.v16, v17 := rb.simd.v17, v18 := rb.simd.v18, v19 := rb.simd.v19
            v20 := rb.simd.v20, v21 := rb.simd.v21, v22 := rb.simd.v22, v23 := rb.simd.v23
            v24 := rb.simd.v24, v25 := rb.simd.v25, v26 := rb.simd.v26, v27 := rb.simd.v27
            v28 := rb.simd.v28, v29 := rb.simd.v29, v30 := rb.simd.v30, v31 := rb.simd.v31 } } :
        MachineRegs) = { rb with x1 := 1#64, x2 := rb.sp + 16#64 } := by
    rw [hsimd_eq]; rfl
  rw [hrb_eq]
  have hsplit16 :
      ptsTo rb.sp .full (leBytes64 rb.x8 ++ leBytes64 rb.x9) =
        (ptsToU64 rb.sp .full rb.x8 ∗ ptsToU64 (rb.sp + 8#64) .full rb.x9) :=
    ptsTo_append (by simp)
  rw [hsplit16]
  have hu64_16 : ptsTo (rb.sp + 16#64) .full (leBytes64 rb.x10) = ptsToU64 (rb.sp + 16#64) .full rb.x10 := rfl
  rw [hu64_16]
  refine Reaches.mono_pre (P' :=
      (ctx ∗
        regsOwn { rb with x1 := 1#64, x2 := rb.sp + 16#64 } ∗
        StackBelow rb.sp callSpec.stackNeed) ∗
      (callSpec.pre { rb with x1 := 1#64, x2 := rb.sp + 16#64 } ∗ frameR rb)) ?_ ?_
  · refine Entails.trans (Entails.of_eq ?_) (sepConj_mono_right _ (hpre rb))
    change _ =
      (ctx ∗ regsOwn { rb with x1 := 1#64, x2 := rb.sp + 16#64 } ∗ StackBelow rb.sp callSpec.stackNeed) ∗
      (ptsToU64 rb.sp .full rb.x8 ∗ ptsToU64 (rb.sp + 8#64) .full rb.x9 ∗
        ptsToU64 (rb.sp + 16#64) .full rb.x10 ∗ extraPre rb)
    ac_rfl
  · sym_call hcall
    have hcs0 : CalleeSavedPreserved rb { rb with x1 := 1#64, x2 := rb.sp + 16#64 } := by
      constructor <;> rfl
    exact hpost rb rb_ret (CalleeSavedPreserved.trans hcs0 hcs)

end VerifiedLibraries.RustStd
end
