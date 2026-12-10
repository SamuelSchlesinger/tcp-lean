/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Interfaces
public import VerifiedLibraries.Musl.Proofs.InitDummy

/-!
# Musl `__libc_exit_fini` Proof (`VerifiedLibraries.Musl.Proofs.ExitFini`)

Verifies `libc_exit_finiAtom` (`__libc_exit_fini`) when `__fini_array_start = __fini_array_end`
(no global destructors), loading the frozen GOT slots for `__fini_array_start` and
`__fini_array_end`, taking the immediate `b.ls` branch, restoring `x20, x19, x30, sp`, and
tail-calling `_fini` (`funcs_on_exitAtom`, `dummyNoopSpec`) via `.jump26` (`libcExitFiniEmptySpec`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.Musl

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-- Persistent code and GOT context required by `libc_exit_finiAtom`. -/
def libcExitFiniCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded libc_exit_finiAtom pl ∗
  CodeAtomLoaded funcs_on_exitAtom pl ∗
  GotSlotFrozen pl (.sym "__fini_array_start" true) ∗
  GotSlotFrozen pl (.sym "__fini_array_end" true)

instance instSepPersistentLibcExitFiniCtx (pl : LinkPlacement) :
    SepPersistent (libcExitFiniCtx pl) := by
  unfold libcExitFiniCtx
  infer_instance

/-- `libc_exit_finiAtom` satisfies `libcExitFiniEmptySpec` when `__fini_array_start = __fini_array_end`. -/
theorem libc_exit_fini_empty_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hfini : pl.symAddr "_fini" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_fini : pl.undefWeak "_fini" = false)
    (hven_fini : pl.veneerAt libc_exit_finiAtom.id 0x40 = none)
    (hempty : pl.symAddr "__fini_array_start" = pl.symAddr "__fini_array_end") :
    AbiCallOk onExit (pl.atomAddr libc_exit_finiAtom.id)
      (libcExitFiniCtx pl) libcExitFiniEmptySpec := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [libcExitFiniEmptySpec, libcExitFiniCtx]
  sym_stack_alloc 32
  sym_steps
  sym_branch hbr
  · sym_steps
    sym_stack_free
    sym_call (fini_sym_ok hfini)
  · exfalso
    simp [hempty] at hbr

@[fn_spec "__libc_exit_fini"]
theorem libc_exit_fini_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__libc_exit_fini" = pl.atomAddr libc_exit_finiAtom.id)
    (hfini : pl.symAddr "_fini" = pl.atomAddr funcs_on_exitAtom.id)
    (hndef_fini : pl.undefWeak "_fini" = false)
    (hven_fini : pl.veneerAt libc_exit_finiAtom.id 0x40 = none)
    (hempty : pl.symAddr "__fini_array_start" = pl.symAddr "__fini_array_end") :
    AbiCallOk onExit (pl.symAddr "__libc_exit_fini")
      (libcExitFiniCtx pl) libcExitFiniEmptySpec := by
  rw [hsym]
  exact libc_exit_fini_empty_ok onExit pl hfini hndef_fini hven_fini hempty

end VerifiedLibraries.Musl

end
