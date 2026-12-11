/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic
public import ProofLib.Core.ObjUnit
public import VerifiedLibraries.CxxAbi.Generated.CxxAbiAtoms

import ProofLib.SymExec.FnRegistry
import ProofLib.SymExec.Stepper
import ProofLib.Sep.Tactics
import ProofLib.BV.Solve
import ProofLib.ABI.FrameAuto

/-!
# C++ ABI Static-Local Guard, Exit-Registration, & Abort Proofs (`VerifiedLibraries.CxxAbi.Proofs.GuardsAndAbort`)

Verifies the 6 runtime/guard atoms in `VerifiedLibraries.CxxAbi.Generated.CxxAbiAtoms` compiled
under `-fno-exceptions -fno-rtti -fno-threadsafe-statics -fno-c++-static-destructors`:

1. `__cxa_guard_acquire` (`cxa_guard_acquireAtom`, 4 insns, `stackNeed := 0`)
2. `__cxa_guard_release` (`cxa_guard_releaseAtom`, 3 insns, `stackNeed := 0`)
3. `__cxa_guard_abort` (`cxa_guard_abortAtom`, 1 insn, `stackNeed := 0`)
4. `__cxa_atexit` (`cxa_atexitAtom`, 2 insns, `stackNeed := 0`)
5. `__cxa_pure_virtual` (`cxa_pure_virtualAtom`, 3 insns, `stackNeed := abortSpec.stackNeed + 16`)
6. `std::__1::__libcpp_verbose_abort` (`std_1_libcpp_verbose_abortAtom`, 3 insns,
   `stackNeed := abortSpec.stackNeed + 16`)
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.CxxAbi

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. `__cxa_guard_acquire` -/

/-- AAPCS64 contract for single-threaded `__cxa_guard_acquire(uint64_t *guard)` (`stackNeed := 0`):
    reads the low guard byte `b` at `[x0]` and returns `1#64` iff `b = 0#8` (uninitialized) and
    `0#64` otherwise, leaving `[x0]` unchanged. -/
@[expose] def cxaGuardAcquireSpec (dq : Dfrac) (b : BitVec 8) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ptsToU8 rb.x0 dq b
  post := fun rb rb' =>
    ⌜rb'.x0 = (if b = 0#8 then 1#64 else 0#64)⌝ ∗ ptsToU8 rb.x0 dq b

#derive_abi_frames cxaGuardAcquireSpec

/-- `cxa_guard_acquireAtom` satisfies `cxaGuardAcquireSpec`. -/
theorem cxa_guard_acquire_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (b : BitVec 8) :
    AbiCallOk onExit (pl.atomAddr cxa_guard_acquireAtom.id)
      (CodeAtomLoaded cxa_guard_acquireAtom pl)
      (cxaGuardAcquireSpec dq b) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [cxaGuardAcquireSpec, ptsToU8]
  sym_steps
  sym_ret
  bv_solve

@[fn_spec "__cxa_guard_acquire"]
theorem cxa_guard_acquire_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dq : Dfrac) (b : BitVec 8)
    (hsym : pl.symAddr "__cxa_guard_acquire" = pl.atomAddr cxa_guard_acquireAtom.id) :
    AbiCallOk onExit (pl.symAddr "__cxa_guard_acquire")
      (CodeAtomLoaded cxa_guard_acquireAtom pl)
      (cxaGuardAcquireSpec dq b) := by
  rw [hsym]
  exact cxa_guard_acquire_atom_ok onExit pl dq b

/-! ## 2. `__cxa_guard_release` -/

/-- AAPCS64 contract for single-threaded `__cxa_guard_release(uint64_t *guard)` (`stackNeed := 0`):
    stores `1#8` into the low guard byte at `[x0]`. -/
@[expose] def cxaGuardReleaseSpec (old : BitVec 8) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ptsToU8 rb.x0 .full old
  post := fun rb _ => ptsToU8 rb.x0 .full 1#8

#derive_abi_frames cxaGuardReleaseSpec

/-- `cxa_guard_releaseAtom` satisfies `cxaGuardReleaseSpec`. -/
theorem cxa_guard_release_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (old : BitVec 8) :
    AbiCallOk onExit (pl.atomAddr cxa_guard_releaseAtom.id)
      (CodeAtomLoaded cxa_guard_releaseAtom pl)
      (cxaGuardReleaseSpec old) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [cxaGuardReleaseSpec, ptsToU8]
  sym_steps
  sym_ret

@[fn_spec "__cxa_guard_release"]
theorem cxa_guard_release_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (old : BitVec 8)
    (hsym : pl.symAddr "__cxa_guard_release" = pl.atomAddr cxa_guard_releaseAtom.id) :
    AbiCallOk onExit (pl.symAddr "__cxa_guard_release")
      (CodeAtomLoaded cxa_guard_releaseAtom pl)
      (cxaGuardReleaseSpec old) := by
  rw [hsym]
  exact cxa_guard_release_atom_ok onExit pl old

/-! ## 3. `__cxa_guard_abort` -/

/-- AAPCS64 contract for `__cxa_guard_abort(uint64_t *)` (`stackNeed := 0`): immediate `ret`
    no-op under `-fno-exceptions`. -/
@[expose] def cxaGuardAbortSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun _ _ => emp

#derive_abi_frames cxaGuardAbortSpec

/-- `cxa_guard_abortAtom` satisfies `cxaGuardAbortSpec`. -/
theorem cxa_guard_abort_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr cxa_guard_abortAtom.id)
      (CodeAtomLoaded cxa_guard_abortAtom pl)
      cxaGuardAbortSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [cxaGuardAbortSpec]
  sym_ret

@[fn_spec "__cxa_guard_abort"]
theorem cxa_guard_abort_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__cxa_guard_abort" = pl.atomAddr cxa_guard_abortAtom.id) :
    AbiCallOk onExit (pl.symAddr "__cxa_guard_abort")
      (CodeAtomLoaded cxa_guard_abortAtom pl)
      cxaGuardAbortSpec := by
  rw [hsym]
  exact cxa_guard_abort_atom_ok onExit pl

/-! ## 4. `__cxa_atexit` -/

/-- AAPCS64 contract for `__cxa_atexit(...)` (`stackNeed := 0`): ignores its arguments and returns
    `0#64` (success) under `-fno-c++-static-destructors`. -/
@[expose] def cxaAtexitSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun _ rb' => ⌜rb'.x0 = 0#64⌝

#derive_abi_frames cxaAtexitSpec

/-- `cxa_atexitAtom` satisfies `cxaAtexitSpec`. -/
theorem cxa_atexit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr cxa_atexitAtom.id)
      (CodeAtomLoaded cxa_atexitAtom pl)
      cxaAtexitSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [cxaAtexitSpec]
  sym_steps
  sym_ret

@[fn_spec "__cxa_atexit"]
theorem cxa_atexit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__cxa_atexit" = pl.atomAddr cxa_atexitAtom.id) :
    AbiCallOk onExit (pl.symAddr "__cxa_atexit")
      (CodeAtomLoaded cxa_atexitAtom pl)
      cxaAtexitSpec := by
  rw [hsym]
  exact cxa_atexit_atom_ok onExit pl

/-! ## 5. `__cxa_pure_virtual` & `std::__1::__libcpp_verbose_abort` -/

/-- Parametric non-returning AAPCS64 contract for C++ runtime abort wrappers
    (`__cxa_pure_virtual`, `std::__1::__libcpp_verbose_abort`) that push a 16-byte frame and
    invoke `abort()`. -/
@[expose] def cxxAbortCallSpec (abortPre : MachineRegs → SepProp) (stackNeed : Nat := 16) :
    AbiSpec where
  stackNeed := stackNeed
  pre := abortPre
  post := fun _ _ => ⌜False⌝

@[simp] theorem cxxAbortCallSpec_frameX16 (abortPre : MachineRegs → SepProp)
    (stackNeed : Nat := 16)
    (hx16 : ∀ rb v, abortPre { rb with x16 := v } = abortPre rb := by intro _ _; rfl) :
    (cxxAbortCallSpec abortPre stackNeed).FrameX16 :=
  ⟨hx16, fun _ _ _ => rfl⟩

@[simp] theorem cxxAbortCallSpec_frameX30 (abortPre : MachineRegs → SepProp)
    (stackNeed : Nat := 16)
    (hx30 : ∀ rb v, abortPre { rb with x30 := v } = abortPre rb := by intro _ _; rfl) :
    (cxxAbortCallSpec abortPre stackNeed).FrameX30 :=
  ⟨hx30, fun _ _ _ => rfl⟩

/-- `cxa_pure_virtualAtom` lifts any non-returning `abort` contract with `+16` bytes of stack. -/
theorem cxa_pure_virtual_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (abortCtx : SepProp) [SepPersistent abortCtx]
    (abortSpec : AbiSpec)
    (habort : AbiCallOk onExit (pl.symAddr "abort") abortCtx abortSpec)
    (hpost : ∀ rb rb', abortSpec.post rb rb' ⊢ ⌜False⌝ := by intro _ _; exact Entails.refl _)
    (hpre_frame : ∀ rb sp' x29' x30',
      abortSpec.pre rb ⊢ abortSpec.pre { rb with sp := sp', x29 := x29', x30 := x30' } := by
      intro _ _ _ _; exact Entails.refl _)
    (hven : pl.veneerAt cxa_pure_virtualAtom.id 0x08 = none) :
    AbiCallOk onExit (pl.atomAddr cxa_pure_virtualAtom.id)
      (CodeAtomLoaded cxa_pure_virtualAtom pl ∗ abortCtx)
      (cxxAbortCallSpec abortSpec.pre (abortSpec.stackNeed + 16)) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [cxxAbortCallSpec]
  sym_stack_alloc 16
  sym_steps
  have hpre :
      abortSpec.pre rb0 ⊢
        abortSpec.pre { rb0 with
          sp := rb0.sp - 16#64
          x29 := rb0.sp - 16#64
          x30 := pl.atomAddr cxa_pure_virtualAtom.id + 12#64 } :=
    hpre_frame rb0 (rb0.sp - 16#64) (rb0.sp - 16#64) (pl.atomAddr cxa_pure_virtualAtom.id + 12#64)
  sep_rw [hpre]
  sym_call habort
  sep_apply hpost
  simp only [pure_false_sepConj, sepConj_pure_false]
  exact Reaches.false_left _ _ _

@[fn_spec "__cxa_pure_virtual"]
theorem cxa_pure_virtual_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (abortCtx : SepProp) [SepPersistent abortCtx]
    (abortSpec : AbiSpec)
    (habort : AbiCallOk onExit (pl.symAddr "abort") abortCtx abortSpec)
    (hsym : pl.symAddr "__cxa_pure_virtual" = pl.atomAddr cxa_pure_virtualAtom.id)
    (hven : pl.veneerAt cxa_pure_virtualAtom.id 0x08 = none)
    (hpost : ∀ rb rb', abortSpec.post rb rb' ⊢ ⌜False⌝ := by intro _ _; exact Entails.refl _)
    (hpre_frame : ∀ rb sp' x29' x30',
      abortSpec.pre rb ⊢ abortSpec.pre { rb with sp := sp', x29 := x29', x30 := x30' } := by
      intro _ _ _ _; exact Entails.refl _) :
    AbiCallOk onExit (pl.symAddr "__cxa_pure_virtual")
      (CodeAtomLoaded cxa_pure_virtualAtom pl ∗ abortCtx)
      (cxxAbortCallSpec abortSpec.pre (abortSpec.stackNeed + 16)) := by
  rw [hsym]
  exact cxa_pure_virtual_atom_ok onExit pl abortCtx abortSpec habort hpost hpre_frame hven

/-- `std_1_libcpp_verbose_abortAtom` lifts any non-returning `abort` contract with `+16` bytes
    of stack. -/
theorem libcpp_verbose_abort_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (abortCtx : SepProp) [SepPersistent abortCtx]
    (abortSpec : AbiSpec)
    (habort : AbiCallOk onExit (pl.symAddr "abort") abortCtx abortSpec)
    (hpost : ∀ rb rb', abortSpec.post rb rb' ⊢ ⌜False⌝ := by intro _ _; exact Entails.refl _)
    (hpre_frame : ∀ rb sp' x29' x30',
      abortSpec.pre rb ⊢ abortSpec.pre { rb with sp := sp', x29 := x29', x30 := x30' } := by
      intro _ _ _ _; exact Entails.refl _)
    (hven : pl.veneerAt std_1_libcpp_verbose_abortAtom.id 0x08 = none) :
    AbiCallOk onExit (pl.atomAddr std_1_libcpp_verbose_abortAtom.id)
      (CodeAtomLoaded std_1_libcpp_verbose_abortAtom pl ∗ abortCtx)
      (cxxAbortCallSpec abortSpec.pre (abortSpec.stackNeed + 16)) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [cxxAbortCallSpec]
  sym_stack_alloc 16
  sym_steps
  have hpre :
      abortSpec.pre rb0 ⊢
        abortSpec.pre { rb0 with
          sp := rb0.sp - 16#64
          x29 := rb0.sp - 16#64
          x30 := pl.atomAddr std_1_libcpp_verbose_abortAtom.id + 12#64 } :=
    hpre_frame rb0 (rb0.sp - 16#64) (rb0.sp - 16#64)
      (pl.atomAddr std_1_libcpp_verbose_abortAtom.id + 12#64)
  sep_rw [hpre]
  sym_call habort
  sep_apply hpost
  simp only [pure_false_sepConj, sepConj_pure_false]
  exact Reaches.false_left _ _ _

@[fn_spec "_ZNSt3__122__libcpp_verbose_abortEPKcz"]
theorem libcpp_verbose_abort_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (abortCtx : SepProp) [SepPersistent abortCtx]
    (abortSpec : AbiSpec)
    (habort : AbiCallOk onExit (pl.symAddr "abort") abortCtx abortSpec)
    (hsym : pl.symAddr "_ZNSt3__122__libcpp_verbose_abortEPKcz" =
      pl.atomAddr std_1_libcpp_verbose_abortAtom.id)
    (hven : pl.veneerAt std_1_libcpp_verbose_abortAtom.id 0x08 = none)
    (hpost : ∀ rb rb', abortSpec.post rb rb' ⊢ ⌜False⌝ := by intro _ _; exact Entails.refl _)
    (hpre_frame : ∀ rb sp' x29' x30',
      abortSpec.pre rb ⊢ abortSpec.pre { rb with sp := sp', x29 := x29', x30 := x30' } := by
      intro _ _ _ _; exact Entails.refl _) :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__122__libcpp_verbose_abortEPKcz")
      (CodeAtomLoaded std_1_libcpp_verbose_abortAtom pl ∗ abortCtx)
      (cxxAbortCallSpec abortSpec.pre (abortSpec.stackNeed + 16)) := by
  rw [hsym]
  exact libcpp_verbose_abort_atom_ok onExit pl abortCtx abortSpec habort hpost hpre_frame hven

end VerifiedLibraries.CxxAbi

end
