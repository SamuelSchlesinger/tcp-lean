/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Interfaces

/-!
# Musl No-Op Stubs (`_init`, `__init_ssp`, `__funcs_on_exit`, `_fini`, `__stdio_exit`)

Verifies musl's 1-instruction `ret` hook atoms (`initAtom`, `init_sspAtom`, `funcs_on_exitAtom`)
against `dummyNoopSpec` and registers `@[fn_spec]` entries for their exported symbol aliases.
-/

public section

namespace VerifiedLibraries.Musl

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-- `initAtom` (`_init` / `dummy`) satisfies `dummyNoopSpec`. -/
theorem init_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr initAtom.id) (CodeAtomLoaded initAtom pl) dummyNoopSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [dummyNoopSpec]
  sym_steps
  sym_ret

@[fn_spec "_init"]
theorem init_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "_init" = pl.atomAddr initAtom.id) :
    AbiCallOk onExit (pl.symAddr "_init") (CodeAtomLoaded initAtom pl) dummyNoopSpec := by
  rw [hsym]
  exact init_atom_ok onExit pl

/-- `init_sspAtom` (`__init_ssp` / `dummy1`) satisfies `dummyNoopSpec`. -/
theorem init_ssp_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr init_sspAtom.id) (CodeAtomLoaded init_sspAtom pl)
      dummyNoopSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [dummyNoopSpec]
  sym_steps
  sym_ret

@[fn_spec "__init_ssp"]
theorem init_ssp_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__init_ssp" = pl.atomAddr init_sspAtom.id) :
    AbiCallOk onExit (pl.symAddr "__init_ssp") (CodeAtomLoaded init_sspAtom pl)
      dummyNoopSpec := by
  rw [hsym]
  exact init_ssp_atom_ok onExit pl

/-- `funcs_on_exitAtom` (`__funcs_on_exit` / `_fini` / `__stdio_exit`) satisfies `dummyNoopSpec`. -/
theorem funcs_on_exit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr funcs_on_exitAtom.id) (CodeAtomLoaded funcs_on_exitAtom pl)
      dummyNoopSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [dummyNoopSpec]
  sym_steps
  sym_ret

@[fn_spec "__funcs_on_exit"]
theorem funcs_on_exit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__funcs_on_exit" = pl.atomAddr funcs_on_exitAtom.id) :
    AbiCallOk onExit (pl.symAddr "__funcs_on_exit") (CodeAtomLoaded funcs_on_exitAtom pl)
      dummyNoopSpec := by
  rw [hsym]
  exact funcs_on_exit_atom_ok onExit pl

@[fn_spec "_fini"]
theorem fini_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "_fini" = pl.atomAddr funcs_on_exitAtom.id) :
    AbiCallOk onExit (pl.symAddr "_fini") (CodeAtomLoaded funcs_on_exitAtom pl)
      dummyNoopSpec := by
  rw [hsym]
  exact funcs_on_exit_atom_ok onExit pl

@[fn_spec "__stdio_exit"]
theorem stdio_exit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__stdio_exit" = pl.atomAddr funcs_on_exitAtom.id) :
    AbiCallOk onExit (pl.symAddr "__stdio_exit") (CodeAtomLoaded funcs_on_exitAtom pl)
      dummyNoopSpec := by
  rw [hsym]
  exact funcs_on_exit_atom_ok onExit pl

end VerifiedLibraries.Musl
