/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

/-!
# MuslRust `__errno_location` Proof (`VerifiedLibraries.MuslRust.Proofs.Leaves.ErrnoLocation`)

Verifies `errno_locationAtom` (`mrs x0, TPIDR_EL0; sub x0, x0, #0xa4; ret`) against
`errnoLocationSpec`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-- `errno_locationAtom` satisfies `errnoLocationSpec tp`. -/
theorem errno_location_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (tp : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr errno_locationAtom.id)
      (CodeAtomLoaded errno_locationAtom pl) (errnoLocationSpec tp) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [errnoLocationSpec]
  sym_steps
  sym_ret

@[fn_spec "__errno_location"]
theorem errno_location_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (tp : BitVec 64)
    (hsym : pl.symAddr "__errno_location" = pl.atomAddr errno_locationAtom.id) :
    AbiCallOk onExit (pl.symAddr "__errno_location")
      (CodeAtomLoaded errno_locationAtom pl) (errnoLocationSpec tp) := by
  rw [hsym]
  exact errno_location_atom_ok onExit pl tp

@[fn_spec "___errno_location"]
theorem errno_location_alias_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (tp : BitVec 64)
    (hsym : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id) :
    AbiCallOk onExit (pl.symAddr "___errno_location")
      (CodeAtomLoaded errno_locationAtom pl) (errnoLocationSpec tp) := by
  rw [hsym]
  exact errno_location_atom_ok onExit pl tp

end VerifiedLibraries.MuslRust
end
