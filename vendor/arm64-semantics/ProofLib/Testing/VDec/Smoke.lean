/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Lift.AbiBridge
public import ProofLib.VDec.Lift.FnCert
import ProofLib.VDec.IR.Tactics

/-!
# End-to-End CI Smoke Test for `ProofLib.VDec` (`ProofLib.Testing.VDec.Smoke`)

Exercises the full verified-decompilation pipeline on a synthetic 10-instruction AArch64 `CodeAtom`
(16B stack frame, `cmp` + `b.cc`, `.call26`): per-block `FnCert` kernel certificate, `LowIR` proof
(`ir_enter`, `ir_steps`, `ir_branch_bv`, `wpOps_call1`), `liftFnAtom_abi_sound` transfer to
`AtomSep.AbiCallOk`, strict axiom guard, and negative corrupted-hint rejection.
-/

public section

set_option autoImplicit false

namespace ProofLib.Testing.VDec.Smoke

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VDec.IR VDec.Lift

@[expose] def blk0Bytes : List (BitVec 8) :=
  leBytes32 0xa9bf7bfd#32 ++ leBytes32 0xf100281f#32 ++ leBytes32 0x540000a3#32
@[expose] def blk1Bytes : List (BitVec 8) :=
  leBytes32 0x94000000#32 ++ leBytes32 0x91000400#32 ++ leBytes32 0xa8c17bfd#32 ++ leBytes32 0xd65f03c0#32
@[expose] def blk2Bytes : List (BitVec 8) :=
  leBytes32 0xd2800000#32 ++ leBytes32 0xa8c17bfd#32 ++ leBytes32 0xd65f03c0#32

@[expose] def smokeAtom : CodeAtom := {
  id := ⟨"smoke", 0⟩, align := 4, bytes := blk0Bytes ++ blk1Bytes ++ blk2Bytes
  relocs := [{ offset := 12, kind := .call26, target := .sym "helper_fn" false, addend := 0 }]
}

private def smokeCfg : FnMachCFG := {
  entry := 0, symSigs := [(.sym "helper_fn" false, 1, 1)]
  blocks := [
    { startOff := 0
      insts := [{ inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (BitVec.ofInt 64 (-16))) },
                { inst := .addSubImm .W64 .SUBS .xzr (.gpr 0#5) 10#12 false }]
      term := some { inst := .bCond .CC 20#64 } },
    { startOff := 12
      insts := [{ inst := .bl 0#64, reloc := .call26 0 (.sym "helper_fn" false) 1 1 },
                { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 1#12 false },
                { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 16#64) }]
      term := some { inst := .ret (.gpr 30#5) } },
    { startOff := 28
      insts := [{ inst := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0 },
                { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 16#64) }]
      term := some { inst := .ret (.gpr 30#5) } }
  ]
}

private def savedLocs : List (Loc × SymVal) := CalleeReg.all.map fun c => (.gpr c.toIdx, .savedCallee c)
private def framedLocs : List (Loc × SymVal) :=
  savedLocs ++ [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30)]

private def smokeHints : FnHints := {
  layout := { frameSize := 16, maxCalleeStack := 32, regions := [.slot 0 0 8, .slot 1 8 8] }
  blockIns := [{ spOff := 0, symLocs := savedLocs, ssaLocs := [(.gpr 0#5, .i64)] },
               { spOff := -16, symLocs := framedLocs, ssaLocs := [(.gpr 0#5, .i64)] },
               { spOff := -16, symLocs := framedLocs, ssaLocs := [] }]
  retRegs := [(.gpr 0#5, .i64)]
}

private def smokeIR : IRFn := {
  name := "", entry := 0, params := [.i64], retTys := [.i64], allocas := []
  blocks := [
    { params := [.i64], ops := [.pure (.const64 10#64) [], .pure .sub64 [1, 0], .pure .subFlags64 [2, 1]]
      term := .condBr (.flags .CC 0) 2 [] 1 [3] },
    { params := [.i64], ops := [.call 0 [0] 1, .pure (.const64 1#64) [], .pure .add64 [1, 0]]
      term := .ret [0] },
    { params := [], ops := [.pure (.const64 0#64) []], term := .ret [0] }
  ]
}

private theorem smoke_decompiled : checkFnDecompiled smokeAtom smokeCfg smokeHints smokeIR = true :=
  checkFnDecompiled_of_perBlock [([], blk0Bytes), ([], blk1Bytes), ([], blk2Bytes)] [] [0, 12, 28]
    (by decide +kernel)
    (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil)))
    (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil)))

@[expose] def helperSpec : AbiSpec :=
  { pre := fun _ => emp, post := fun rb rb' => ⌜rb'.x0 = rb.x0 + 2#64⌝, stackNeed := 32 }

@[expose] def smokeSpec : AbiSpec :=
  { pre := fun _ => emp
    post := fun rb rb' => ⌜rb'.x0 = if rb.x0.toNat < 10 then 0#64 else rb.x0 + 3#64⌝
    stackNeed := 48 }

private def smokeCallees (pl : LinkPlacement) : CalleeEnv :=
  calleeEnvOfList pl smokeCfg.symSigs [fun s => s = abiCallSpec 1 1 helperSpec]

private theorem smoke_ir_ok (pl : LinkPlacement) :
    IRFnOk smokeIR (smokeCallees pl) (abiCallSpec 1 1 smokeSpec) := by
  apply irFnOk_abi1; intro ab a0; apply irReaches_noAllocas rfl
  ir_enter; ir_branch_bv hcc
  · ir_enter; ir_steps; ir_abi_simp; dsimp only [smokeSpec, regsOfRets]
    have hlt : a0.toNat < 10 := by simpa using of_decide_eq_true hcc
    exact pure_intro (by simp [hlt])
  · ir_enter
    apply wpOps_call1 (spec := abiCallSpec 1 1 helperSpec) (R := emp)
      (by simp [smokeCallees, calleeEnvOfList, calleePredAt])
      (by ir_abi_simp; dsimp only [helperSpec]; ir_frame)
    intro r0; ir_steps; ir_abi_simp; dsimp only [helperSpec, smokeSpec, regsOfRets]
    have hge : ¬ a0.toNat < 10 := by simpa using of_decide_eq_false hcc
    exact sepPure_elim fun hr => pure_intro (by simp [hge, hr, BitVec.add_assoc])

theorem smoke_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp)
    [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded smokeAtom pl) (hnoVen : pl.veneerAt smokeAtom.id 12 = none)
    (hhelper : AbiCallOk onExit (pl.symAddr "helper_fn") ctx helperSpec) :
    AbiCallOk onExit (pl.atomAddr smokeAtom.id) ctx smokeSpec :=
  liftFnAtom_abi_sound smokeAtom smokeCfg smokeHints smokeIR (smokeCallees pl) smokeSpec 1 1
    hctx smoke_decompiled (by decide +kernel) rfl rfl rfl rfl {}
    (calleeAbiEnv_ofList fun i P hget => by
      rcases i with _ | i
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        exact calleeEntryOk_abi rfl (fun r hr _ _ => by simp [smokeAtom] at hr; rw [hr]; exact hnoVen)
          (fun _ hs => ⟨helperSpec, hs, {}, Nat.le_refl _, hhelper⟩)
      · simp at hget)
    (smoke_ir_ok pl)

/-- info: 'ProofLib.Testing.VDec.Smoke.smoke_atom_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms smoke_atom_ok

private def badHints : FnHints := { smokeHints with retRegs := [(.gpr 1#5, .i64)] }
private theorem badHints_rejected : checkFnDecompiled smokeAtom smokeCfg badHints smokeIR = false := by
  decide +kernel

/-- error: Tactic `decide` proved that the proposition
  checkFnDecompiled smokeAtom smokeCfg badHints smokeIR = true
is false -/
#guard_msgs in
private theorem badHints_must_fail : checkFnDecompiled smokeAtom smokeCfg badHints smokeIR = true := by
  decide +kernel

end ProofLib.Testing.VDec.Smoke
