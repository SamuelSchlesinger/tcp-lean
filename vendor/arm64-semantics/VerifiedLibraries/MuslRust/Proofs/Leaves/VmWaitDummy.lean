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
# MuslRust `__vm_wait` Dummy Proofs (`VerifiedLibraries.MuslRust.Proofs.Leaves.VmWaitDummy`)

Verifies musl's 1-instruction `ret` weak `__vm_wait` atoms (`vm_waitAtom`, `mremap_vm_waitAtom`,
and `munmap_vm_waitAtom`) against `dummyNoopSpec` and registers `@[fn_spec "__vm_wait"]`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-- `vm_waitAtom` (`⟨"mmap", 3⟩`) satisfies `dummyNoopSpec`. -/
theorem vm_wait_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr vm_waitAtom.id) (CodeAtomLoaded vm_waitAtom pl) dummyNoopSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [dummyNoopSpec]
  sym_steps
  sym_ret

/-- `mremap_vm_waitAtom` (`⟨"mremap", 3⟩`) satisfies `dummyNoopSpec`. -/
theorem mremap_vm_wait_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr mremap_vm_waitAtom.id) (CodeAtomLoaded mremap_vm_waitAtom pl)
      dummyNoopSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [dummyNoopSpec]
  sym_steps
  sym_ret

/-- `munmap_vm_waitAtom` (`⟨"munmap", 3⟩`) satisfies `dummyNoopSpec`. -/
theorem munmap_vm_wait_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr munmap_vm_waitAtom.id) (CodeAtomLoaded munmap_vm_waitAtom pl)
      dummyNoopSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [dummyNoopSpec]
  sym_steps
  sym_ret

@[fn_spec "__vm_wait"]
theorem vm_wait_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id) :
    AbiCallOk onExit (pl.symAddr "__vm_wait") (CodeAtomLoaded vm_waitAtom pl) dummyNoopSpec := by
  rw [hsym]
  exact vm_wait_atom_ok onExit pl

end VerifiedLibraries.MuslRust
end
