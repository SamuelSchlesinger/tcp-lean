/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib

/-!
# Cross-Module Symbolic Execution Regression Tests (`ProofLib.Testing.CrossModuleSymExecTest`)

Verifies `ProofLib` symbolic execution inside a `module` that privately imports `ProofLib`:
1. Symbolic `sym_steps` over `cmp` + `csinv x10, x10, xzr, lo` (`0xda9f314a#32`) and register
   `csinv` succeeds with zero `.match_1` or kernel `Nat.xor` visibility errors.
2. `sym_call` across stage cuts where `regsOwn` has `sp := spF` and the spatial precondition
   carries `StackBelow (rb0.sp - 384#64) 512` with `hspF` in local context (both orientations),
   plus negative `#guard_msgs` coverage when `spF` is unrelated.
-/

set_option autoImplicit false

namespace AtomSep.Testing.CrossModuleSymExec

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink

def wordsToBytes (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap Arm64.leBytes32

/-! ## 1. Cross-Module Symbolic `cmp` + `csinv x10, x10, xzr, lo` -/

def alphaCsinvAtom : CodeAtom :=
  { id := { unit := "cross_mod_test.o", idx := 0 }
    align := 4
    bytes := wordsToBytes [
      0xeb01001f#32, -- 0x00: cmp x0, x1
      0xda9f314a#32, -- 0x04: csinv x10, x10, xzr, lo
      0xaa0a03e0#32, -- 0x08: mov x0, x10
      0xd65f03c0#32  -- 0x0c: ret
    ] }

theorem test_csinv_xzr_cross_module (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr alphaCsinvAtom.id)
      (CodeAtomLoaded alphaCsinvAtom pl)
      { stackNeed := 0
        pre := fun _ => emp
        post := fun rb rb' =>
          ⌜rb'.x0 = if decide (rb.x0 < rb.x1) = true then rb.x10 else 18446744073709551615#64⌝ } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only
  sym_steps
  sym_ret

/-! ## 2. `sym_call` Stage-Cut `StackBelow` `sp` Equality Fallback -/

def stageCalleeSpec : AbiSpec where
  stackNeed := 128
  pre := fun _ => emp
  post := fun rb rb' => ⌜rb'.x0 = rb.x0 + 7#64⌝

def stageCallerAtom : CodeAtom :=
  { id := { unit := "cross_mod_test.o", idx := 1 }
    align := 4
    bytes := wordsToBytes [
      0x94000000#32, -- 0x00: bl stage_callee
      0x91000400#32  -- 0x04: add x0, x0, #1
    ]
    relocs := [{ offset := 0, kind := .call26, target := .sym "stage_callee" false, addend := 0 }] }

theorem test_sym_call_stage_cut_sp_eq (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb0 : MachineRegs) (spF : BitVec 64)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hspF : spF = rb0.sp - 384#64)
    (hven : pl.veneerAt stageCallerAtom.id 0 = none)
    (hcallee : AbiCallOk onExit (pl.symAddr "stage_callee")
      (CodeAtomLoaded stageCallerAtom pl) stageCalleeSpec) :
    Reaches onExit (pl.atomAddr stageCallerAtom.id)
      (CodeAtomLoaded stageCallerAtom pl ∗
       regsOwn { rb0 with sp := spF } ∗
       StackBelow (rb0.sp - 384#64) 512)
      (fun pc' => ∃ₛ rb',
        ⌜pc' = pl.atomAddr stageCallerAtom.id + 8#64 ∧
          rb'.x0 = rb0.x0 + 7#64 + 1#64 ∧ rb'.sp = spF⌝ ∗
        CodeAtomLoaded stageCallerAtom pl ∗ regsOwn rb' ∗ StackBelow spF 512) := by
  sym_call hcallee
  sym_open_inv as ⟨hx0⟩
  sym_step
  refine Reaches.mono_pre ?_ (Reaches.refl_post _ _ _)
  refine Entails.trans ?_ (sepExists_intro _ ?_)
  sep_frame
  rotate_left
  · exact sepConj_elim_right _ _
  · exact ⟨rfl, congrArg (· + 1#64) hx0, rfl⟩

theorem test_sym_call_stage_cut_sp_eq_symm (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb0 : MachineRegs) (spF : BitVec 64)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hspF : rb0.sp - 384#64 = spF)
    (hven : pl.veneerAt stageCallerAtom.id 0 = none)
    (hcallee : AbiCallOk onExit (pl.symAddr "stage_callee")
      (CodeAtomLoaded stageCallerAtom pl) stageCalleeSpec) :
    Reaches onExit (pl.atomAddr stageCallerAtom.id)
      (CodeAtomLoaded stageCallerAtom pl ∗
       regsOwn { rb0 with sp := spF } ∗
       StackBelow (rb0.sp - 384#64) 512)
      (fun pc' => ∃ₛ rb',
        ⌜pc' = pl.atomAddr stageCallerAtom.id + 8#64 ∧ rb'.sp = spF⌝ ∗
        CodeAtomLoaded stageCallerAtom pl ∗ regsOwn rb' ∗ StackBelow spF 512) := by
  sym_call hcallee
  sym_open_inv as ⟨_hx0⟩
  sym_step
  refine Reaches.mono_pre ?_ (Reaches.refl_post _ _ _)
  refine Entails.trans ?_ (sepExists_intro _ ?_)
  sep_frame
  rotate_left
  · exact sepConj_elim_right _ _
  · exact ⟨rfl, rfl⟩

/-- could not find `StackBelow spF <cap>` in spatial precondition -/
#guard_msgs (substring := true) in
example (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb0 : MachineRegs) (spF : BitVec 64)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hven : pl.veneerAt stageCallerAtom.id 0 = none)
    (hcallee : AbiCallOk onExit (pl.symAddr "stage_callee")
      (CodeAtomLoaded stageCallerAtom pl) stageCalleeSpec) :
    Reaches onExit (pl.atomAddr stageCallerAtom.id)
      (CodeAtomLoaded stageCallerAtom pl ∗
       regsOwn { rb0 with sp := spF } ∗
       StackBelow (rb0.sp - 384#64) 512)
      (fun _ => emp) := by
  sym_call hcallee

end AtomSep.Testing.CrossModuleSymExec
