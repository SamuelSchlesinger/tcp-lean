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

/-!
# MuslRust `__set_thread_area` Proof (`VerifiedLibraries.MuslRust.Proofs.Startup.SetThreadArea`)

Verifies `set_thread_areaAtom` (`msr TPIDR_EL0, x0; mov w0, #0; ret`) against `setThreadAreaSpec`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-- `set_thread_areaAtom` satisfies `setThreadAreaSpec oldTp`. -/
theorem set_thread_area_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (oldTp : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr set_thread_areaAtom.id)
      (CodeAtomLoaded set_thread_areaAtom pl) (setThreadAreaSpec oldTp) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [setThreadAreaSpec]
  sym_steps
  sym_ret

@[fn_spec "__set_thread_area"]
theorem set_thread_area_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (oldTp : BitVec 64)
    (hsym : pl.symAddr "__set_thread_area" = pl.atomAddr set_thread_areaAtom.id) :
    AbiCallOk onExit (pl.symAddr "__set_thread_area")
      (CodeAtomLoaded set_thread_areaAtom pl) (setThreadAreaSpec oldTp) := by
  rw [hsym]
  exact set_thread_area_atom_ok onExit pl oldTp

end VerifiedLibraries.MuslRust
end
