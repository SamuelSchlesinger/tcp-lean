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
# MuslRust `sysconf(_SC_PAGESIZE)` Proof (`VerifiedLibraries.MuslRust.Proofs.Leaves.Sysconf`)

Verifies `sysconfAtom` against `sysconfPagesizeSpec (pl.symAddr "__libc") dqLibc` (`_SC_PAGESIZE = 30`,
reading `values_4486Atom` and `[__libc + 0x30] = 4096`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

private theorem values_4486_bytes_len : values_4486Atom.bytes.length = values_4486Atom.size := by
  decide +kernel

/-- `sysconfAtom` satisfies `sysconfPagesizeSpec (pl.symAddr "__libc") dqLibc`. -/
theorem sysconf_pagesize_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLibc : Dfrac) :
    AbiCallOk onExit (pl.atomAddr sysconfAtom.id)
      (CodeAtomLoaded sysconfAtom pl ∗ RODataAtomLoaded values_4486Atom pl)
      (sysconfPagesizeSpec (pl.symAddr "__libc") dqLibc) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [sysconfPagesizeSpec, ptsToU64]
  apply Reaches.mono_pre (P' := ⌜rb.x0.truncate 32 = 30#32⌝ ∗
    (CodeAtomLoaded sysconfAtom pl ∗
      regsOwn rb ∗ StackBelow rb.sp 400 ∗
      ptsTo (pl.atomAddr values_4486AtomId + 60#64) .discarded
        ((values_4486Atom.bytes.drop 60).take 2) ∗
      ptsTo (pl.symAddr "__libc" + 0x30#64) dqLibc (leBytes64 4096#64)))
  · have hslice := roDataAtomLoaded_extract_slice (atom := values_4486Atom) (pl := pl)
      (off := 60) (len := 2) (by decide) rfl values_4486_bytes_len
    sep_rw [hslice]
    sep_perm
  apply Reaches.pure_left
  intro hx0
  sym_stack_alloc 400
  sym_steps
  rw [hx0]
  sym_steps 3
  rw [hx0]
  have hx19 :
      BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 30#32)) =
      30#64 := by decide
  rw [hx19]
  sym_steps
  sym_stack_free
  sym_ret

@[fn_spec "sysconf"]
theorem sysconf_pagesize_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqLibc : Dfrac)
    (hsym : pl.symAddr "sysconf" = pl.atomAddr sysconfAtom.id) :
    AbiCallOk onExit (pl.symAddr "sysconf")
      (CodeAtomLoaded sysconfAtom pl ∗ RODataAtomLoaded values_4486Atom pl)
      (sysconfPagesizeSpec (pl.symAddr "__libc") dqLibc) := by
  rw [hsym]
  exact sysconf_pagesize_atom_ok onExit pl dqLibc

end VerifiedLibraries.MuslRust
end
