/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.Base

/-!
# Allocator Shim Contracts for `CaseStudies.Hashbrown` (`CaseStudies.Hashbrown.Proofs.AllocShims`)

Verifies the 5 crate-local `hashbrown_cli_alloc_shim` code atoms (`__rust_alloc`, `__rust_dealloc`,
`__rust_realloc`, `__rust_alloc_zeroed`, `__rust_no_alloc_shim_is_unstable_v2`) together with
`__rdl_alloc` and `__rdl_dealloc` under two contract views:
1. **`m.Heap` startup/stdio view (`mkHashbrownAllocShimDeps`)**: instantiates
   `RustStdAllocShimDeps onExit pl extraCtx m` for `mkRustStdIface` (`Link.lean`).
2. **`ta.Pool` SwissTable backing-allocation view (`rust_alloc_table_ok`, `rust_dealloc_table_ok`)**:
   delegates `align ≤ 16` table allocations and deallocations through `__rdl_alloc` / `__rdl_dealloc`
   directly to `ta.malloc_table_ok` and `ta.free_table_ok`.
-/

set_option autoImplicit false

@[expose] public section

namespace CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries VerifiedLibraries.Mallocng VerifiedLibraries.RustStd
open CaseStudies.Hashbrown.Pure

/-! ## 1. Persistent Code Context & Generic Tail-Jump Helper -/

/-- Symbol name for `__rdl_alloc_zeroed` (target of unused `__rust_alloc_zeroed` shim). -/
abbrev rdlAllocZeroedSym : String := "_RNvCs1njKG4L9aB3_7___rustc18___rdl_alloc_zeroed"

/-- Persistent `CodeAtomLoaded` bundle for the 5 `hashbrown_cli_alloc_shim` atoms. -/
def HashbrownAllocShimCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rustAllocShimAtom pl ∗
  CodeAtomLoaded rustDeallocShimAtom pl ∗
  CodeAtomLoaded rustReallocShimAtom pl ∗
  CodeAtomLoaded rustAllocZeroedShimAtom pl ∗
  CodeAtomLoaded rustNoAllocShimAtom pl

instance instSepPersistentHashbrownAllocShimCtx (pl : LinkPlacement) :
    SepPersistent (HashbrownAllocShimCtx pl) := by
  unfold HashbrownAllocShimCtx; infer_instance

/-- Generic 1-instruction `.jump26` tail-call wrapper for a 4-byte `b targetSym` shim atom. -/
theorem alloc_shim_tail_jump26_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom} {targetSym : String}
    {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hrel : relocSiteAt atom.relocs 0 =
      some { offset := 0, kind := .jump26, target := .sym targetSym false, addend := 0 })
    (hw0 : (word32OfBytesLE atom.bytes 0) &&& 0xfc000000#32 = 0x14000000#32 := by decide)
    (halign : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hven : pl.veneerAt atom.id 0x0 = none)
    (hcallee : AbiCallOk onExit (pl.symAddr targetSym) ctx spec) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx spec := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  have hpc : pl.atomAddr atom.id = pl.atomAddr atom.id + BitVec.ofNat 64 0 := by simp
  have htgt : pl.callTarget atom.id 0 (.sym targetSym false) = pl.symAddr targetSym := by
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven]; rfl
  rw [hpc]
  refine step_atom_tail_jump26 hcode hrel (by rfl) (by rfl) (by rfl) hw0 halign
    hsp (Nat.le_refl _) ?_
  rw [htgt]
  exact hcallee

/-! ## 2. `__rust_no_alloc_shim_is_unstable_v2` -/

/-- `___rust_no_alloc_shim_is_unstable_v2` (`ret`, 4 B) satisfies `rustNoAllocShimSpec`. -/
theorem rust_no_alloc_shim_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr rustNoAllocShimAtom.id)
      (CodeAtomLoaded rustNoAllocShimAtom pl) rustNoAllocShimSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [rustNoAllocShimSpec]
  sym_ret

@[fn_spec "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2"]
theorem rust_no_alloc_shim_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr rustNoAllocShimSym = pl.atomAddr rustNoAllocShimAtom.id) :
    AbiCallOk onExit (pl.symAddr rustNoAllocShimSym)
      (CodeAtomLoaded rustNoAllocShimAtom pl) rustNoAllocShimSpec := by
  rw [hsym]
  exact rust_no_alloc_shim_atom_ok onExit pl

theorem rust_no_alloc_shim_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl_app : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded rustNoAllocShimAtom pl) :
    AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec :=
  AbiCallOk.mono_ctx hcode (rust_no_alloc_shim_sym_ok hpl_app.sym_rust_no_alloc_shim)

/-! ## 3. `m.Heap` Contracts & `RustStdAllocShimDeps` Constructor -/

@[fn_spec "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc"]
theorem rust_alloc_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat)
    (hsym_shim : pl.symAddr rustAllocSym = pl.atomAddr rustAllocShimAtom.id)
    (hven_shim : pl.veneerAt rustAllocShimAtom.id 0x0 = none)
    (hsym_rdl : pl.symAddr rdlAllocSym =
      pl.atomAddr rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id)
    (hven_rdl : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id 0x18 = none) :
    AbiCallOk onExit (pl.symAddr rustAllocSym)
      (CodeAtomLoaded rustAllocShimAtom pl ∗ rdlAllocCtx pl m)
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed) := by
  rw [hsym_shim]
  exact alloc_shim_tail_jump26_ok (sepConj_elim_left _ _) rfl (by decide) (by decide) hven_shim
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (rdl_alloc_sym_ok m physAvail slotsAvail hsym_rdl hven_rdl))

@[fn_spec "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc"]
theorem rust_dealloc_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (refund physAvail slotsAvail : Nat)
    (hsym_shim : pl.symAddr rustDeallocSym = pl.atomAddr rustDeallocShimAtom.id)
    (hven_shim : pl.veneerAt rustDeallocShimAtom.id 0x0 = none)
    (hsym_rdl : pl.symAddr rdlDeallocSym =
      pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id)
    (hven_rdl : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id 0x0 = none) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym)
      (CodeAtomLoaded rustDeallocShimAtom pl ∗ rdlDeallocCtx pl m)
      (freeBudgetSpec m.Heap m.Block refund physAvail slotsAvail m.freeStackNeed) := by
  rw [hsym_shim]
  exact alloc_shim_tail_jump26_ok (sepConj_elim_left _ _) rfl (by decide) (by decide) hven_shim
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (rdl_dealloc_sym_ok m refund physAvail slotsAvail hsym_rdl hven_rdl))

theorem rust_dealloc_block_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (req physAvail slotsAvail : Nat)
    (hsym_shim : pl.symAddr rustDeallocSym = pl.atomAddr rustDeallocShimAtom.id)
    (hven_shim : pl.veneerAt rustDeallocShimAtom.id 0x0 = none)
    (hsym_rdl : pl.symAddr rdlDeallocSym =
      pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id)
    (hven_rdl : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id 0x0 = none) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym)
      (CodeAtomLoaded rustDeallocShimAtom pl ∗ rdlDeallocCtx pl m)
      (freeBlockBudgetSpec m.Heap m.Block ptr req physAvail slotsAvail m.freeStackNeed) := by
  rw [hsym_shim]
  exact alloc_shim_tail_jump26_ok (sepConj_elim_left _ _) rfl (by decide) (by decide) hven_shim
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (rdl_dealloc_block_sym_ok m ptr req physAvail slotsAvail hsym_rdl hven_rdl))

@[fn_spec "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc"]
theorem rust_realloc_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (bs : List (BitVec 8))
    (oldReq physAvail slotsAvail : Nat)
    (hsym_shim : pl.symAddr rustReallocSym = pl.atomAddr rustReallocShimAtom.id)
    (hven_shim : pl.veneerAt rustReallocShimAtom.id 0x0 = none)
    (hsym_rdl : pl.symAddr rdlReallocSym =
      pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id)
    (hven_rdl : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id 0x40 = none) :
    AbiCallOk onExit (pl.symAddr rustReallocSym)
      (CodeAtomLoaded rustReallocShimAtom pl ∗ rdlReallocCtx pl m)
      (rdlReallocGrowSpec m.Heap m.Block ptr bs oldReq physAvail slotsAvail
        (Nat.max 64 m.reallocStackNeed)) := by
  rw [hsym_shim]
  exact alloc_shim_tail_jump26_ok (sepConj_elim_left _ _) rfl (by decide) (by decide) hven_shim
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (rdl_realloc_sym_ok m ptr bs oldReq physAvail slotsAvail hsym_rdl hven_rdl))

@[fn_spec "_RNvCs1njKG4L9aB3_7___rustc19___rust_alloc_zeroed"]
theorem rust_alloc_zeroed_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded rustAllocZeroedShimAtom pl)
    (hsym_shim : pl.symAddr rustAllocZeroedSym = pl.atomAddr rustAllocZeroedShimAtom.id)
    (hven_shim : pl.veneerAt rustAllocZeroedShimAtom.id 0x0 = none)
    (hcallee : AbiCallOk onExit (pl.symAddr rdlAllocZeroedSym) ctx spec) :
    AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx spec := by
  rw [hsym_shim]
  exact alloc_shim_tail_jump26_ok hcode rfl (by decide) (by decide) hven_shim hcallee

/-- Construct `RustStdAllocShimDeps` for `mkRustStdIface` directly from `m : MallocngIface`,
    `RustStdPlacement pl`, and `HashbrownAppPlacement pl`. -/
def mkHashbrownAllocShimDeps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {extraCtx : SepProp} [SepPersistent extraCtx]
    (m : MallocngIface onExit pl)
    (hpl_rs : RustStdPlacement pl) (hpl_app : HashbrownAppPlacement pl)
    (hshims_ctx : extraCtx ⊢ HashbrownAllocShimCtx pl)
    (hm_ctx : extraCtx ⊢ m.Ctx)
    (hrdl_alloc : extraCtx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hrdl_dealloc : extraCtx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl)
    (hrdl_realloc : extraCtx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom pl) :
    RustStdAllocShimDeps onExit pl extraCtx m where
  allocStackNeed := m.mallocStackNeed
  deallocStackNeed := m.freeStackNeed
  reallocStackNeed := Nat.max 64 m.reallocStackNeed
  no_alloc_shim_ok :=
    rust_no_alloc_shim_in_ctx hpl_app
      (Entails.trans hshims_ctx (by dsimp only [HashbrownAllocShimCtx]; sep_cancel))
  rust_alloc_ok := fun physAvail slotsAvail => by
    have hdup1 : extraCtx ⊢ extraCtx ∗ extraCtx := by rw [← pers_dup extraCtx]; exact Entails.rfl
    have hdup : extraCtx ⊢ extraCtx ∗ (extraCtx ∗ extraCtx) :=
      Entails.trans hdup1 (sepConj_mono Entails.rfl hdup1)
    have ha : extraCtx ⊢ CodeAtomLoaded rustAllocShimAtom pl :=
      Entails.trans hshims_ctx (by dsimp only [HashbrownAllocShimCtx]; sep_cancel)
    have hc : extraCtx ⊢ CodeAtomLoaded rustAllocShimAtom pl ∗ rdlAllocCtx pl m :=
      Entails.trans hdup (sepConj_mono ha (sepConj_mono hrdl_alloc hm_ctx))
    exact AbiCallOk.mono_ctx hc (rust_alloc_sym_ok m physAvail slotsAvail
      hpl_app.sym_rust_alloc hpl_app.ven_rust_alloc hpl_rs.sym_rdl_alloc hpl_rs.ven_rdl_alloc)
  rust_dealloc_block_ok := fun ptr req physAvail slotsAvail => by
    have hdup1 : extraCtx ⊢ extraCtx ∗ extraCtx := by rw [← pers_dup extraCtx]; exact Entails.rfl
    have hdup : extraCtx ⊢ extraCtx ∗ (extraCtx ∗ extraCtx) :=
      Entails.trans hdup1 (sepConj_mono Entails.rfl hdup1)
    have hd : extraCtx ⊢ CodeAtomLoaded rustDeallocShimAtom pl :=
      Entails.trans hshims_ctx (by dsimp only [HashbrownAllocShimCtx]; sep_cancel)
    have hc : extraCtx ⊢ CodeAtomLoaded rustDeallocShimAtom pl ∗ rdlDeallocCtx pl m :=
      Entails.trans hdup (sepConj_mono hd (sepConj_mono hrdl_dealloc hm_ctx))
    exact AbiCallOk.mono_ctx hc (rust_dealloc_block_sym_ok m ptr req physAvail slotsAvail
      hpl_app.sym_rust_dealloc hpl_app.ven_rust_dealloc hpl_rs.sym_rdl_dealloc hpl_rs.ven_rdl_dealloc)
  rust_realloc_ok := fun oldPtr bs oldReq physAvail slotsAvail => by
    have hdup1 : extraCtx ⊢ extraCtx ∗ extraCtx := by rw [← pers_dup extraCtx]; exact Entails.rfl
    have hdup : extraCtx ⊢ extraCtx ∗ (extraCtx ∗ extraCtx) :=
      Entails.trans hdup1 (sepConj_mono Entails.rfl hdup1)
    have hr : extraCtx ⊢ CodeAtomLoaded rustReallocShimAtom pl :=
      Entails.trans hshims_ctx (by dsimp only [HashbrownAllocShimCtx]; sep_cancel)
    have hc : extraCtx ⊢ CodeAtomLoaded rustReallocShimAtom pl ∗ rdlReallocCtx pl m :=
      Entails.trans hdup (sepConj_mono hr (sepConj_mono hrdl_realloc hm_ctx))
    exact AbiCallOk.mono_ctx hc (rust_realloc_sym_ok m oldPtr bs oldReq physAvail slotsAvail
      hpl_app.sym_rust_realloc hpl_app.ven_rust_realloc hpl_rs.sym_rdl_realloc hpl_rs.ven_rdl_realloc)

/-! ## 4. Pool-Backed SwissTable Allocator Shims (`rust_alloc_table_ok`, `rust_dealloc_table_ok`) -/

export VerifiedLibraries.RustStd
  (rustAllocTablePoolSpec rustAllocTablePoolSpec_frameX16 rustAllocTablePoolSpec_frameX30
   rdl_alloc_table_atom_ok rdl_dealloc_table_atom_ok)

attribute [local simp]
  mallocTablePoolSpec_frameX16 mallocTablePoolSpec_frameX30
  freeTablePoolSpec_frameX16 freeTablePoolSpec_frameX30
  rustAllocTablePoolSpec_frameX16 rustAllocTablePoolSpec_frameX30

/-- Pool-backed `__rust_alloc(size, align)` (`align ≤ 16`, `IsSwissTableReq size`) over
    arbitrary persistent `ctx`. -/
theorem rust_alloc_table_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (netBudget liveUsed liveTables : Nat) (sc : Bool)
    (hpl_rs : RustStdPlacement pl) (hpl_app : HashbrownAppPlacement pl)
    (hshim : ctx ⊢ CodeAtomLoaded rustAllocShimAtom pl)
    (hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rustAllocTablePoolSpec ta.Pool m.Block netBudget liveUsed liveTables sc m.mallocStackNeed) := by
  have hdup1 : ctx ⊢ ctx ∗ ctx := by rw [← pers_dup ctx]; exact Entails.rfl
  have hrdl_ctx : ctx ⊢ rdlAllocCtx pl m :=
    Entails.trans hdup1 (sepConj_mono hrdl hm)
  have hrdl_sym : AbiCallOk onExit (pl.symAddr rdlAllocSym) ctx
      (rustAllocTablePoolSpec ta.Pool m.Block netBudget liveUsed liveTables sc m.mallocStackNeed) := by
    rw [hpl_rs.sym_rdl_alloc]
    exact AbiCallOk.mono_ctx hrdl_ctx
      (rdl_alloc_table_atom_ok m ta netBudget liveUsed liveTables sc hpl_rs.ven_rdl_alloc)
  rw [hpl_app.sym_rust_alloc]
  exact alloc_shim_tail_jump26_ok hshim rfl (by decide) (by decide) hpl_app.ven_rust_alloc hrdl_sym

/-- Pool-backed `__rust_dealloc(ptr, size, align)` over arbitrary persistent `ctx`. -/
theorem rust_dealloc_table_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (ptr : BitVec 64) (req netBudget liveUsed liveTables : Nat) (sc : Bool)
    (hpl_rs : RustStdPlacement pl) (hpl_app : HashbrownAppPlacement pl)
    (hshim : ctx ⊢ CodeAtomLoaded rustDeallocShimAtom pl)
    (hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl)
    (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeTablePoolSpec ta.Pool m.Block ptr req netBudget liveUsed liveTables sc m.freeStackNeed) := by
  have hdup1 : ctx ⊢ ctx ∗ ctx := by rw [← pers_dup ctx]; exact Entails.rfl
  have hrdl_ctx : ctx ⊢ rdlDeallocCtx pl m :=
    Entails.trans hdup1 (sepConj_mono hrdl hm)
  have hrdl_sym : AbiCallOk onExit (pl.symAddr rdlDeallocSym) ctx
      (freeTablePoolSpec ta.Pool m.Block ptr req netBudget liveUsed liveTables sc m.freeStackNeed) := by
    rw [hpl_rs.sym_rdl_dealloc]
    exact AbiCallOk.mono_ctx hrdl_ctx
      (rdl_dealloc_table_atom_ok m ta ptr req netBudget liveUsed liveTables sc hpl_rs.ven_rdl_dealloc)
  rw [hpl_app.sym_rust_dealloc]
  exact alloc_shim_tail_jump26_ok hshim rfl (by decide) (by decide) hpl_app.ven_rust_dealloc hrdl_sym

end CaseStudies.Hashbrown

end
