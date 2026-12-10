/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Startup.InitDummy
public import VerifiedLibraries.MuslRust.Proofs.Startup.LibcStartInit

/-!
# MuslRust `__libc_exit_fini` Proof (`VerifiedLibraries.MuslRust.Proofs.Startup.ExitFini`)

Verifies GCC-compiled `libc_exit_finiAtom` (`libc_exit_fini` / `__libc_exit_fini`) for a
1-entry `.fini_array` (`finiArrStart .. finiArrStart + 8#64`):
1. Loads frozen GOT slots for `__fini_array_end` (`finiArrStart + 8#64`) and
   `__fini_array_start` (`finiArrStart`).
2. Unrolls the 1 backward destructor call (`ldr x0, [x19, #-8]!; blr x0`) at `fnFini0`,
   transitioning `QFini0 → QFini1`.
3. Restores `x19, x20, x29, x30, sp` and tail-calls `_fini` (`crtFiniCtx`, `initFiniNoopSpec`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-- Persistent code, GOT, and read-only `.fini_array` table context for `libc_exit_finiAtom`. -/
def libcExitFiniRustCtx (pl : LinkPlacement) (finiArrStart fnFini0 : BitVec 64) : SepProp :=
  CodeAtomLoaded libc_exit_finiAtom pl ∗
  crtFiniCtx pl ∗
  GotSlotFrozen pl (.sym "__fini_array_end" true) ∗
  GotSlotFrozen pl (.sym "__fini_array_start" true) ∗
  ptsToU64 finiArrStart .discarded fnFini0

instance instSepPersistentLibcExitFiniRustCtx (pl : LinkPlacement)
    (finiArrStart fnFini0 : BitVec 64) :
    SepPersistent (libcExitFiniRustCtx pl finiArrStart fnFini0) := by
  unfold libcExitFiniRustCtx
  infer_instance

/-- AAPCS64 contract for `__libc_exit_fini`: allocates a 32-byte frame, runs the single
    `.fini_array` destructor (`sFini` bytes of stack), restores the frame, and tail-calls `_fini`
    (`16 ≤ 32 + sFini`), transitioning `QFini0` to `QFini1`. -/
def libcExitFiniRustSpec (sFini : Nat) (QFini0 QFini1 : SepProp) : AbiSpec where
  stackNeed := 32 + sFini
  pre := fun _ => QFini0
  post := fun _ _ => QFini1

#derive_abi_frames libcExitFiniRustSpec

private theorem sp_sub32_aligned_fini {sp : BitVec 64} (hsp : sp.toNat % 16 = 0)
    (hbound : 32 ≤ sp.toNat) :
    (sp - 32#64).toNat % 16 = 0 := by
  have hle : 32#64 ≤ sp := BitVec.le_def.mpr hbound
  have h32 : (32#64 : BitVec 64).toNat = 32 := rfl
  rw [BitVec.toNat_sub_of_le hle, h32]
  omega

private theorem fini_end_not_le_start {base : BitVec 64}
    (hbound : base.toNat + 8 < 2 ^ 64) :
    ¬ (base + 8#64 ≤ base) := by
  intro hle
  have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
  have h1 : (base + 8#64).toNat = base.toNat + 8 := by
    rw [BitVec.toNat_add, h8, Nat.mod_eq_of_lt hbound]
  have hle_nat : (base + 8#64).toNat ≤ base.toNat := BitVec.le_def.mp hle
  omega

/-- `libc_exit_finiAtom` runs the 1-entry `.fini_array` (`fnFini0`) and tail-calls `_fini`,
    transitioning `QFini0 → QFini1`. -/
theorem libc_exit_fini_atom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement}
    {finiArrStart fnFini0 : BitVec 64}
    {sFini : Nat}
    {specFini0 : AbiSpec}
    {QFini0 QFini1 RFini0 : SepProp}
    (hctx : ctx ⊢ libcExitFiniRustCtx pl finiArrStart fnFini0)
    (hfini : pl.symAddr "_fini" = pl.atomAddr finiAtom.id)
    (hfall_fini : pl.atomAddr crtn_fini_s4Atom.id = pl.atomAddr finiAtom.id + 8#64)
    (hndef_fini : pl.undefWeak "_fini" = false)
    (hven_fini : pl.veneerAt libc_exit_finiAtom.id 0x38 = none)
    (hfini_start : pl.symAddr "__fini_array_start" = finiArrStart)
    (hfini_end : pl.symAddr "__fini_array_end" = finiArrStart + 8#64)
    (hfini_bound : finiArrStart.toNat + 8 < 2 ^ 64)
    (hs0 : specFini0.stackNeed ≤ sFini)
    (hx30_0 : specFini0.FrameX30)
    (hfn0 : AbiCallOk onExit fnFini0 ctx specFini0)
    (hpre0 : ∀ rb, QFini0 ⊢ specFini0.pre rb ∗ RFini0)
    (hpost0 : ∀ rb rb', CalleeSavedPreserved rb rb' → (specFini0.post rb rb' ∗ RFini0) ⊢ QFini1) :
    AbiCallOk onExit (pl.atomAddr libc_exit_finiAtom.id)
      ctx (libcExitFiniRustSpec sFini QFini0 QFini1) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [libcExitFiniRustSpec]
  have hcode_self : ctx ⊢ CodeAtomLoaded libc_exit_finiAtom pl :=
    Entails.trans hctx (sepConj_elim_left _ _)
  have hdup : ctx ⊢
      ctx ∗ CodeAtomLoaded libc_exit_finiAtom pl ∗ crtFiniCtx pl ∗
      GotSlotFrozen pl (.sym "__fini_array_end" true) ∗
      GotSlotFrozen pl (.sym "__fini_array_start" true) ∗
      ptsToU64 finiArrStart .discarded fnFini0 := by
    conv => lhs; rw [pers_dup ctx]
    exact sepConj_mono_right ctx hctx
  refine Reaches.mono_pre (sepConj_mono_left _ hdup) ?_
  sym_stack_alloc 32
  have hsp32 : (rb.sp - 32#64).toNat % 16 = 0 := sp_sub32_aligned_fini hsp hsp_bound
  have hcap0 : specFini0.stackNeed ≤ 32 + sFini - 32 := by omega
  sym_steps
  sym_branch hbr0
  · exfalso
    rw [hfini_start, hfini_end] at hbr0
    exact fini_end_not_le_start hfini_bound (of_decide_eq_true hbr0)
  · rw [hfini_start, hfini_end]
    sym_steps 1
    apply step_atom_blr_at (atom := libc_exit_finiAtom) (off := 0x28)
      (rn := .gpr 0#5) hx30_0 hcode_self hcap0 hpre0 hpost0 hfn0
    · sep_cancel; exact Entails.rfl
    · rfl
    · exact hsp32
    · intro rb1 hcs1
      sym_steps 2
      sym_branch hbr1
      · rw [hcs1.sp_eq]
        sym_steps
        sym_stack_free
        sym_call (fini_sym_ok hfini hfall_fini)
      · exfalso
        rw [hcs1.x19_eq, hcs1.x20_eq] at hbr1
        simp at hbr1

@[fn_spec "__libc_exit_fini"]
theorem libc_exit_fini_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement}
    {finiArrStart fnFini0 : BitVec 64}
    {sFini : Nat}
    {specFini0 : AbiSpec}
    {QFini0 QFini1 RFini0 : SepProp}
    (hsym : pl.symAddr "__libc_exit_fini" = pl.atomAddr libc_exit_finiAtom.id)
    (hctx : ctx ⊢ libcExitFiniRustCtx pl finiArrStart fnFini0)
    (hfini : pl.symAddr "_fini" = pl.atomAddr finiAtom.id)
    (hfall_fini : pl.atomAddr crtn_fini_s4Atom.id = pl.atomAddr finiAtom.id + 8#64)
    (hndef_fini : pl.undefWeak "_fini" = false)
    (hven_fini : pl.veneerAt libc_exit_finiAtom.id 0x38 = none)
    (hfini_start : pl.symAddr "__fini_array_start" = finiArrStart)
    (hfini_end : pl.symAddr "__fini_array_end" = finiArrStart + 8#64)
    (hfini_bound : finiArrStart.toNat + 8 < 2 ^ 64)
    (hs0 : specFini0.stackNeed ≤ sFini)
    (hx30_0 : specFini0.FrameX30)
    (hfn0 : AbiCallOk onExit fnFini0 ctx specFini0)
    (hpre0 : ∀ rb, QFini0 ⊢ specFini0.pre rb ∗ RFini0)
    (hpost0 : ∀ rb rb', CalleeSavedPreserved rb rb' → (specFini0.post rb rb' ∗ RFini0) ⊢ QFini1) :
    AbiCallOk onExit (pl.symAddr "__libc_exit_fini")
      ctx (libcExitFiniRustSpec sFini QFini0 QFini1) := by
  rw [hsym]
  exact libc_exit_fini_atom_ok hctx hfini hfall_fini hndef_fini hven_fini
    hfini_start hfini_end hfini_bound hs0 hx30_0 hfn0 hpre0 hpost0

@[fn_spec "libc_exit_fini"]
theorem libc_exit_fini_alias_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement}
    {finiArrStart fnFini0 : BitVec 64}
    {sFini : Nat}
    {specFini0 : AbiSpec}
    {QFini0 QFini1 RFini0 : SepProp}
    (hsym : pl.symAddr "libc_exit_fini" = pl.atomAddr libc_exit_finiAtom.id)
    (hctx : ctx ⊢ libcExitFiniRustCtx pl finiArrStart fnFini0)
    (hfini : pl.symAddr "_fini" = pl.atomAddr finiAtom.id)
    (hfall_fini : pl.atomAddr crtn_fini_s4Atom.id = pl.atomAddr finiAtom.id + 8#64)
    (hndef_fini : pl.undefWeak "_fini" = false)
    (hven_fini : pl.veneerAt libc_exit_finiAtom.id 0x38 = none)
    (hfini_start : pl.symAddr "__fini_array_start" = finiArrStart)
    (hfini_end : pl.symAddr "__fini_array_end" = finiArrStart + 8#64)
    (hfini_bound : finiArrStart.toNat + 8 < 2 ^ 64)
    (hs0 : specFini0.stackNeed ≤ sFini)
    (hx30_0 : specFini0.FrameX30)
    (hfn0 : AbiCallOk onExit fnFini0 ctx specFini0)
    (hpre0 : ∀ rb, QFini0 ⊢ specFini0.pre rb ∗ RFini0)
    (hpost0 : ∀ rb rb', CalleeSavedPreserved rb rb' → (specFini0.post rb rb' ∗ RFini0) ⊢ QFini1) :
    AbiCallOk onExit (pl.symAddr "libc_exit_fini")
      ctx (libcExitFiniRustSpec sFini QFini0 QFini1) := by
  rw [hsym]
  exact libc_exit_fini_atom_ok hctx hfini hfall_fini hndef_fini hven_fini
    hfini_start hfini_end hfini_bound hs0 hx30_0 hfn0 hpre0 hpost0

end VerifiedLibraries.MuslRust

end
