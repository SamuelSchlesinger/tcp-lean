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
# MuslRust CRT Stubs, `_init`/`_fini`, & `__do_init`/`__do_fini` (`VerifiedLibraries.MuslRust.Proofs.Startup.InitDummy`)

Verifies `7` CRT startup/teardown helper functions in `MuslRust`:
1. `libc_start_main_initAtom` (`dummy`), `init_sspAtom` (`dummy1` / `__init_ssp`), and
   `funcs_on_exitAtom` (`dummy` / `__funcs_on_exit`): 1-instruction `ret` (`dummyNoopSpec`).
2. `_init` (`initAtom` + fallthrough `crtn_init_s3Atom`) and `_fini` (`finiAtom` + fallthrough
   `crtn_fini_s4Atom`): 16-byte CRT prologue/epilogue (`initFiniNoopSpec`).
3. `__do_init` (`do_initAtom`) and `__do_fini` (`do_finiAtom`) from GCC `crtbegin.o`: mark
   `__initialized` / `__finalized` := `1#8` and return cleanly when weak DWARF/atexit hooks
   (`__register_frame_info`, `__cxa_finalize`, `__deregister_frame_info`) resolve to `0#64`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-! ## 1. 1-Instruction `ret` Stubs (`dummy`, `dummy1` / `__init_ssp`, `__funcs_on_exit`) -/

/-- `libc_start_main_initAtom` (`dummy` in `__libc_start_main.lo`) satisfies `dummyNoopSpec`. -/
theorem libc_start_main_init_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr libc_start_main_initAtom.id)
      (CodeAtomLoaded libc_start_main_initAtom pl) dummyNoopSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [dummyNoopSpec]
  sym_steps
  sym_ret

/-- `init_sspAtom` (`dummy1` / `__init_ssp`) satisfies `dummyNoopSpec`. -/
theorem init_ssp_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr init_sspAtom.id)
      (CodeAtomLoaded init_sspAtom pl) dummyNoopSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [dummyNoopSpec]
  sym_steps
  sym_ret

@[fn_spec "__init_ssp"]
theorem init_ssp_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__init_ssp" = pl.atomAddr init_sspAtom.id) :
    AbiCallOk onExit (pl.symAddr "__init_ssp")
      (CodeAtomLoaded init_sspAtom pl) dummyNoopSpec := by
  rw [hsym]
  exact init_ssp_atom_ok onExit pl

/-- `funcs_on_exitAtom` (`dummy` / `__funcs_on_exit`) satisfies `dummyNoopSpec`. -/
theorem funcs_on_exit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr funcs_on_exitAtom.id)
      (CodeAtomLoaded funcs_on_exitAtom pl) dummyNoopSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [dummyNoopSpec]
  sym_steps
  sym_ret

@[fn_spec "__funcs_on_exit"]
theorem funcs_on_exit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__funcs_on_exit" = pl.atomAddr funcs_on_exitAtom.id) :
    AbiCallOk onExit (pl.symAddr "__funcs_on_exit")
      (CodeAtomLoaded funcs_on_exitAtom pl) dummyNoopSpec := by
  rw [hsym]
  exact funcs_on_exit_atom_ok onExit pl

/-! ## 2. 16-Byte `_init` and `_fini` (`crti.o` + `crtn.o`, `initFiniNoopSpec`) -/

/-- Persistent code context for `_init` (`crti.o` prologue + `crtn.o` epilogue). -/
def crtInitCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded initAtom pl ∗ CodeAtomLoaded crtn_init_s3Atom pl

instance instSepPersistentCrtInitCtx (pl : LinkPlacement) :
    SepPersistent (crtInitCtx pl) := by
  unfold crtInitCtx
  infer_instance

/-- `_init` (`initAtom` falling through at `+8#64` to `crtn_init_s3Atom`) satisfies
    `initFiniNoopSpec`. -/
theorem init_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hfall : pl.atomAddr crtn_init_s3Atom.id = pl.atomAddr initAtom.id + 8#64) :
    AbiCallOk onExit (pl.atomAddr initAtom.id) (crtInitCtx pl) initFiniNoopSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [initFiniNoopSpec, crtInitCtx]
  sym_stack_alloc 16
  sym_steps
  rw [← hfall]
  sym_steps
  sym_stack_free
  sym_ret

@[fn_spec "_init"]
theorem init_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "_init" = pl.atomAddr initAtom.id)
    (hfall : pl.atomAddr crtn_init_s3Atom.id = pl.atomAddr initAtom.id + 8#64) :
    AbiCallOk onExit (pl.symAddr "_init") (crtInitCtx pl) initFiniNoopSpec := by
  rw [hsym]
  exact init_atom_ok onExit pl hfall

/-- Persistent code context for `_fini` (`crti.o` prologue + `crtn.o` epilogue). -/
def crtFiniCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded finiAtom pl ∗ CodeAtomLoaded crtn_fini_s4Atom pl

instance instSepPersistentCrtFiniCtx (pl : LinkPlacement) :
    SepPersistent (crtFiniCtx pl) := by
  unfold crtFiniCtx
  infer_instance

/-- `_fini` (`finiAtom` falling through at `+8#64` to `crtn_fini_s4Atom`) satisfies
    `initFiniNoopSpec`. -/
theorem fini_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hfall : pl.atomAddr crtn_fini_s4Atom.id = pl.atomAddr finiAtom.id + 8#64) :
    AbiCallOk onExit (pl.atomAddr finiAtom.id) (crtFiniCtx pl) initFiniNoopSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [initFiniNoopSpec, crtFiniCtx]
  sym_stack_alloc 16
  sym_steps
  rw [← hfall]
  sym_steps
  sym_stack_free
  sym_ret

@[fn_spec "_fini"]
theorem fini_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "_fini" = pl.atomAddr finiAtom.id)
    (hfall : pl.atomAddr crtn_fini_s4Atom.id = pl.atomAddr finiAtom.id + 8#64) :
    AbiCallOk onExit (pl.symAddr "_fini") (crtFiniCtx pl) initFiniNoopSpec := by
  rw [hsym]
  exact fini_atom_ok onExit pl hfall

/-! ## 3. GCC `crtbegin.o` `__do_init` and `__do_fini` -/

/-- Persistent code and GOT context for `__do_init` (`do_initAtom`). -/
def doInitCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded do_initAtom pl ∗
  GotSlotFrozen pl (.sym "__register_frame_info" true)

instance instSepPersistentDoInitCtx (pl : LinkPlacement) :
    SepPersistent (doInitCtx pl) := by
  unfold doInitCtx
  infer_instance

/-- Contract for `__do_init` when weak `__register_frame_info` is undefined (`0#64`):
    transitions `initialized_3266Atom` from `[0#8]` to `[1#8]`. -/
def doInitSpec (pl : LinkPlacement) : AbiSpec where
  stackNeed := 0
  pre := fun _ => ptsTo (pl.atomAddr initialized_3266Atom.id) .full [0#8]
  post := fun _ _ => ptsTo (pl.atomAddr initialized_3266Atom.id) .full [1#8]

#derive_abi_frames doInitSpec

/-- `do_initAtom` satisfies `doInitSpec pl` when `pl.symAddr "__register_frame_info" = 0#64`. -/
theorem do_init_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hreg_zero : pl.symAddr "__register_frame_info" = 0#64) :
    AbiCallOk onExit (pl.atomAddr do_initAtom.id) (doInitCtx pl) (doInitSpec pl) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [doInitSpec, doInitCtx]
  sym_steps
  sym_branch hbr
  · sym_steps
    sym_ret
  · exfalso
    simp [hreg_zero] at hbr

/-- Persistent code and GOT context for `__do_fini` (`do_finiAtom`). -/
def doFiniCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded do_finiAtom pl ∗
  GotSlotFrozen pl (.sym "__cxa_finalize" true) ∗
  GotSlotFrozen pl (.sym "__deregister_frame_info" true)

instance instSepPersistentDoFiniCtx (pl : LinkPlacement) :
    SepPersistent (doFiniCtx pl) := by
  unfold doFiniCtx
  infer_instance

/-- Contract for `__do_fini` when weak `__cxa_finalize` and `__deregister_frame_info` are `0#64`:
    transitions `finalized_3275Atom` from `[0#8]` to `[1#8]`. -/
def doFiniSpec (pl : LinkPlacement) : AbiSpec where
  stackNeed := 0
  pre := fun _ => ptsTo (pl.atomAddr finalized_3275Atom.id) .full [0#8]
  post := fun _ _ => ptsTo (pl.atomAddr finalized_3275Atom.id) .full [1#8]

#derive_abi_frames doFiniSpec

/-- `do_finiAtom` satisfies `doFiniSpec pl` when weak `__cxa_finalize` and
    `__deregister_frame_info` resolve to `0#64`. -/
theorem do_fini_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hcxa_zero : pl.symAddr "__cxa_finalize" = 0#64)
    (hdereg_zero : pl.symAddr "__deregister_frame_info" = 0#64) :
    AbiCallOk onExit (pl.atomAddr do_finiAtom.id) (doFiniCtx pl) (doFiniSpec pl) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [doFiniSpec, doFiniCtx]
  sym_steps
  sym_branch hbr1
  · sym_steps
    sym_branch hbr2
    · sym_steps
      sym_ret
    · exfalso
      simp [hdereg_zero] at hbr2
  · exfalso
    simp [hcxa_zero] at hbr1

end VerifiedLibraries.MuslRust
end
