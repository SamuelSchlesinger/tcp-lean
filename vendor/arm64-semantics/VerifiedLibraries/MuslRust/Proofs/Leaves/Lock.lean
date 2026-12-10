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
# MuslRust Single-Threaded `__lock` & `__unlock` Proofs (`VerifiedLibraries.MuslRust.Proofs.Leaves.Lock`)

Verifies `lockAtom` against `lockNoopSpec (pl.symAddr "__libc") dqLibc` (`need_locks == 0`) and
`unlockAtom` against `unlockNoopSpec dqLock` (`*l == 0`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-- `lockAtom` satisfies `lockNoopSpec (pl.symAddr "__libc") dqLibc`. -/
theorem lock_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLibc : Dfrac) :
    AbiCallOk onExit (pl.atomAddr lockAtom.id)
      (CodeAtomLoaded lockAtom pl) (lockNoopSpec (pl.symAddr "__libc") dqLibc) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [lockNoopSpec]
  sym_steps
  have hpage :
      Add.add (Obj.pageOf (pl.symAddr "__libc")) (Obj.lo12Of (pl.symAddr "__libc")) =
      pl.symAddr "__libc" :=
    AtomSep.Pure.pageOf_add_lo12Of _
  rw [hpage]
  sym_steps
  sym_ret

@[fn_spec "__lock"]
theorem lock_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqLibc : Dfrac)
    (hsym : pl.symAddr "__lock" = pl.atomAddr lockAtom.id) :
    AbiCallOk onExit (pl.symAddr "__lock")
      (CodeAtomLoaded lockAtom pl) (lockNoopSpec (pl.symAddr "__libc") dqLibc) := by
  rw [hsym]
  exact lock_atom_ok onExit pl dqLibc

/-- `unlockAtom` satisfies `unlockNoopSpec dqLock`. -/
theorem unlock_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLock : Dfrac) :
    AbiCallOk onExit (pl.atomAddr unlockAtom.id)
      (CodeAtomLoaded unlockAtom pl) (unlockNoopSpec dqLock) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [unlockNoopSpec, ptsToU32]
  sym_steps
  sym_ret

@[fn_spec "__unlock"]
theorem unlock_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqLock : Dfrac)
    (hsym : pl.symAddr "__unlock" = pl.atomAddr unlockAtom.id) :
    AbiCallOk onExit (pl.symAddr "__unlock")
      (CodeAtomLoaded unlockAtom pl) (unlockNoopSpec dqLock) := by
  rw [hsym]
  exact unlock_atom_ok onExit pl dqLock

end VerifiedLibraries.MuslRust
end
