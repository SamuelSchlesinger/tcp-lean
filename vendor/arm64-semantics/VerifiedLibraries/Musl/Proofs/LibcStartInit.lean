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
# Musl `__libc_start_init` Proof (`VerifiedLibraries.Musl.Proofs.LibcStartInit`)

Verifies `libc_start_initAtom` (`__libc_start_init`) when `__init_array_start = __init_array_end`
(no global C++/constructor initializers), calling `_init` (`initAtom`, `dummyNoopSpec`), loading the
frozen GOT slots for `__init_array_end` and `__init_array_start`, taking the immediate `b.hs`
exit branch, restoring callee-saved registers and stack pointer, and returning (`libcStartInitEmptySpec`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.Musl

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-- Persistent code and GOT context required by `libc_start_initAtom`. -/
def libcStartInitCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded libc_start_initAtom pl ∗
  CodeAtomLoaded initAtom pl ∗
  GotSlotFrozen pl (.sym "__init_array_end" true) ∗
  GotSlotFrozen pl (.sym "__init_array_start" true)

instance instSepPersistentLibcStartInitCtx (pl : LinkPlacement) :
    SepPersistent (libcStartInitCtx pl) := by
  unfold libcStartInitCtx
  infer_instance

/-- `libc_start_initAtom` satisfies `libcStartInitEmptySpec` when `__init_array_start = __init_array_end`. -/
theorem libc_start_init_empty_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hinit : pl.symAddr "_init" = pl.atomAddr initAtom.id)
    (hndef_init : pl.undefWeak "_init" = false)
    (hven_init : pl.veneerAt libc_start_initAtom.id 0x08 = none)
    (hempty : pl.symAddr "__init_array_start" = pl.symAddr "__init_array_end") :
    AbiCallOk onExit (pl.atomAddr libc_start_initAtom.id)
      (libcStartInitCtx pl) libcStartInitEmptySpec := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [libcStartInitEmptySpec, libcStartInitCtx]
  sym_stack_alloc 32
  sym_steps
  sym_call (init_sym_ok hinit)
  sym_steps
  sym_branch hbr
  · sym_steps
    sym_stack_free
    sym_ret
  · exfalso
    simp [hempty] at hbr

@[fn_spec "__libc_start_init"]
theorem libc_start_init_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__libc_start_init" = pl.atomAddr libc_start_initAtom.id)
    (hinit : pl.symAddr "_init" = pl.atomAddr initAtom.id)
    (hndef_init : pl.undefWeak "_init" = false)
    (hven_init : pl.veneerAt libc_start_initAtom.id 0x08 = none)
    (hempty : pl.symAddr "__init_array_start" = pl.symAddr "__init_array_end") :
    AbiCallOk onExit (pl.symAddr "__libc_start_init")
      (libcStartInitCtx pl) libcStartInitEmptySpec := by
  rw [hsym]
  exact libc_start_init_empty_ok onExit pl hinit hndef_init hven_init hempty

end VerifiedLibraries.Musl

end
