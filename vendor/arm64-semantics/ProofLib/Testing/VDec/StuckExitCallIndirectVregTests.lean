/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.VDec
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.SimdLib
import ProofLib.Sep.Tactics

/-!
# VDec Stuck-PC, Exit-Hook, Indirect Call, & VReg Entry-Loc Regression Tests

Focused kernel-checked regression tests exercising:
1. **Non-terminating exit-hook & stuck-PC bridges (`IR/WP`, `IR/Tactics`, `Lift/FnSound`)**:
   - Diverging spin-loop exit hook (`cbz x0, +0x0c; add x0, x0, #1; ret; nop; b -4`) proved as
     `AtomSep.AbiCallOk` via `IRReachesExit`, `liftFnAtom_sound_exit_hook`, and
     `Reaches.stop_diverge_loop_here` under `stopAllowed`.
   - Stuck `isUnreachable = true` trap block (`cbz x0, +0x08; ret; brk #0`) proved via
     `liftFnAtom_sound_or_stuckAt` and lifted via `liftFnAtom_sound_or_stuck_cap`.
2. **Monadic `.callIndirect` & `.tailCallIndirect` (`Extract/MonadicSound`, `Extract/MonadicBridge`)**:
   - `mprog_call` over `MProg.callIndirect` (0, 1, 2 returns), `MProg.doCallIndirect`, and
     `MProg.tailCallIndirect` with `CalleeEnv.hasCallAddr` / `abiCallSpecAddr`, plus a negative
     `#guard_msgs` test when no `hasCallAddr` hypothesis is present.
3. **General `locs : List (Loc × Ty)` / `.vreg` entry-arg bridges (`Lift/AbiBridge`,
   `Extract/MonadicBridge`)**:
   - Positive/negative `validUniqueEntryLocs` and `packEntryLocVals_readEntryLocVals_inv`.
   - Certified AArch64 `CodeAtom` taking mixed `(.gpr 0, .i64)` + `(.vreg 0, .v128)` +
     `(.vreg 1, .v128)` arguments (`eor v0.16b, v0.16b, v1.16b; str q0, [x0]; ret`), proved via
     `liftFnAtom_monadic_locs_sound`.
   - `mprog_call` calling a `CalleeEnv` entry specified with `abiCallSpecLocs` and `.vreg` args.
-/

set_option autoImplicit false

namespace VDec.Testing.StuckExitCallIndirectVreg

open Arm64 Arm64.Process Arm64.Obj AtomSep AtomSep.ObjLink
open VDec.IR VDec.Lift VDec.Extract

private abbrev le32 (w : BitVec 32) : List (BitVec 8) :=
  [w.truncate 8, (w >>> 8).truncate 8, (w >>> 16).truncate 8, (w >>> 24).truncate 8]

private def calleeSavedLocs : List (Loc × SymVal) :=
  CalleeReg.all.map fun c => (.gpr c.toIdx, .savedCallee c)

/-! ## 1. Stuck-PC & Non-Terminating Exit-Hook Bridges -/

section ExitHookAndStuckTests

private def branchEntryBin : FnBlockInHint :=
  { spOff := 0, symLocs := calleeSavedLocs, ssaLocs := abiEntryLocs 1 }

private def branchHints : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
  blockIns := [
    branchEntryBin,
    { spOff := 0, symLocs := calleeSavedLocs, ssaLocs := [(.gpr 0#5, .i64)] },
    { spOff := 0, symLocs := [], ssaLocs := [] }
  ]
  retRegs := abiRetRegs 1
}

private theorem irFnOkExit_abi1_noAllocas
    {exitHook : (AllocaId → BitVec 64) → List Val → BlockId → List Val → SepProp → Prop}
    {fn : IRFn} {callees : CalleeEnv} {s : AbiSpec} {retCount : Nat}
    (halloc : fn.allocas = [])
    (h : ∀ (ab : AllocaId → BitVec 64) (x0 : BitVec 64),
      IRReachesExit fn callees ab
        (fun rv => abiCallPost s [.i64 x0] retCount rv ∗ emp)
        (fun rv => abiCallPost s [.i64 x0] retCount rv ∗ emp)
        (exitHook ab [.i64 x0]) fn.entry [.i64 x0] (s.pre { x0 := x0 } ∗ emp)) :
    IRFnOkExit exitHook fn callees (abiCallSpec 1 retCount s) := by
  intro ab args; rw [halloc]
  cases args with
  | nil =>
    refine IRReachesExit.conseq (P' := ⌜False⌝ ∗ emp)
      (Entails.of_eq (by simp [abiCallSpec, abiCallPre, packArgsAux, allocasUninit])) ?_
    exact IRReachesExit.pure_left False.elim
  | cons v rest =>
    cases rest with
    | cons _ _ =>
      refine IRReachesExit.conseq (P' := ⌜False⌝ ∗ emp)
        (Entails.of_eq (by cases v <;> simp [abiCallSpec, abiCallPre, packArgsAux, allocasUninit])) ?_
      exact IRReachesExit.pure_left False.elim
    | nil =>
      cases v with
      | i32 _ | v128 _ | flags _ =>
        refine IRReachesExit.conseq (P' := ⌜False⌝ ∗ emp)
          (Entails.of_eq (by simp [abiCallSpec, abiCallPre, packArgsAux, allocasUninit])) ?_
        exact IRReachesExit.pure_left False.elim
      | i64 x0 =>
        have hrb : ({} : MachineRegs).writeReg64 (.gpr 0#5) x0 = { x0 := x0 } := rfl
        simpa [abiCallSpec, abiCallPre, packArgsAux, allocasUninit, hrb] using h ab x0

/-- `cbz x0, +0x0c; add x0, x0, #1; ret; nop; b #-4`. -/
private def branchSpinAtom : CodeAtom := {
  id := { unit := "vdec_exit_test", idx := 1 }, debugName := ".text.branch_spin", align := 4
  bytes := le32 0xb4000060#32 ++ le32 0x91000400#32 ++ le32 0xd65f03c0#32 ++
    le32 0xd503201f#32 ++ le32 0x17ffffff#32
  relocs := []
}

private def branchSpinCFG : FnMachCFG := {
  entry := 0, symSigs := []
  blocks := [
    { startOff := 0, insts := [], term := some { inst := .cbz .W64 false (.gpr 0#5) 12#64 } },
    { startOff := 4, insts := [{ inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 1#12 false }]
      term := some { inst := .ret (.gpr 30#5) } },
    { startOff := 12, insts := [{ inst := .nop }]
      term := some { inst := .b (BitVec.ofInt 64 (-4)) } }
  ]
}

private def branchSpinIR : IRFn := {
  name := "", entry := 0, params := [.i64], retTys := [.i64], allocas := []
  blocks := [
    { params := [.i64], ops := [], term := .condBr (.eqZero64 0) 2 [] 1 [0] },
    { params := [.i64], ops := [.pure (.const64 1#64) [], .pure .add64 [1, 0]], term := .ret [0] },
    { params := [], ops := [], term := .jump 2 [] }
  ]
}

private theorem branchSpin_decompiled :
    checkFnDecompiled branchSpinAtom branchSpinCFG branchHints branchSpinIR = true := by
  decide +kernel

private def branchSpinSpec : AbiSpec where
  stackNeed := 0
  pre _ := emp
  post rb rb' := ⌜rb.x0 ≠ 0#64 ∧ rb'.x0 = rb.x0 + 1#64⌝

/-- End-to-end `AtomSep.AbiCallOk` via `IRReachesExit` + `liftFnAtom_sound_exit_hook` +
    `Reaches.stop_diverge_loop_here` under `stopAllowed`. -/
private theorem branchSpin_abiCallOk (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    let onStop : State → Prop := fun u =>
      ∀ sf, Steps Program.pureMem u sf → sf.status = .Running
    AbiCallOk onExit (pl.atomAddr branchSpinAtom.id)
      (CodeAtomLoaded branchSpinAtom pl ∗ stopAllowed onStop)
      branchSpinSpec := by
  intro onStop
  let exitHook : (AllocaId → BitVec 64) → List Val → BlockId → List Val → SepProp → Prop :=
    fun _ _ bid _ _ => bid = 2
  refine liftFnAtom_sound_exit_hook exitHook branchSpinAtom branchSpinCFG branchHints
    branchSpinIR (calleeEnvEmpty pl []) (abiCallSpec 1 1 branchSpinSpec) branchSpinSpec
    branchEntryBin (sepConj_elim_left _ _) branchSpin_decompiled (by decide +kernel) rfl
    calleeAbiEnv_empty (fnAbiBridge_of_only rfl rfl rfl ⟨fun _ => rfl, fun _ _ => rfl⟩) ?_ ?_
  · refine irFnOkExit_abi1_noAllocas rfl fun ab x0 => ?_
    dsimp only [branchSpinIR]; ir_enter; ir_steps
    constructor <;> intro h0
    · exact IRReachesExit.exit_hook rfl
    · have hne : x0 ≠ 0#64 := by simpa using h0
      ir_enter; ir_steps
      dsimp only [abiCallPost, regsOfArgs, branchSpinSpec]
      exact Entails.trans (Entails.of_eq (sepConj_emp _))
        (pure_sepConj_intro_left ⟨hne, rfl⟩ Entails.rfl)
  · intro rb0 _ bid _ _ mb _ _ _ rb _ _ _ hex hmb _ _ _
    have hbid : bid = 2 := hex; subst hbid
    have hoff : mb.startOff = 12 := by
      simp [branchSpinCFG] at hmb; exact congrArg FnMachBlock.startOff hmb.symm
    rw [hoff]
    let pc0 := pl.atomAddr branchSpinAtom.id
    let Inv : Nat → SepProp := fun _ => CodeAtomLoaded branchSpinAtom pl ∗ regsOwn rb
    refine Reaches.mono_pre
      (P' := stopAllowed onStop ∗ (CodeAtomLoaded branchSpinAtom pl ∗ regsOwn rb))
      (Entails.trans (sepConj_mono Entails.rfl (sepConj_elim_left _ _)) (by sep_perm)) ?_
    refine Reaches.stop_diverge_loop_here
      (pc_hdr := pc0 + 12#64) (pc_mid := fun _ => pc0 + 16#64)
      (Inv := Inv) (Mid := Inv) _ (Reaches.refl _ _ _) ?_ ?_ ?_ (fun _ _ _ hdiv => hdiv)
    · intro _; dsimp only [Inv, pc0]; sym_step
      apply Reaches.mono_pre _ (Reaches.refl_post _ _ _)
      have hrb : ({ rb with sp := rb.sp } : MachineRegs) = rb := rfl
      rw [hrb]; sep_frame
    · intro _; dsimp only [Inv, pc0]; sym_branch
      apply Reaches.mono_pre _ (Reaches.refl_post _ _ _)
      have hrb : ({ rb with sp := rb.sp } : MachineRegs) = rb := rfl
      rw [hrb]; sep_frame
    · intro _ hEq; dsimp only [pc0] at hEq
      have h4 : (4#64 : BitVec 64) = 0#64 := by bv_omega
      revert h4; decide

/-- `cbz x0, +0x08; ret; brk #0` (block 2 marked `isUnreachable = true`). -/
private def branchTrapAtom : CodeAtom := {
  id := { unit := "vdec_stuck_test", idx := 2 }, debugName := ".text.branch_trap", align := 4
  bytes := le32 0xb4000040#32 ++ le32 0xd65f03c0#32 ++ le32 0xd4200000#32
  relocs := []
}

private def branchTrapCFG : FnMachCFG := {
  entry := 0, symSigs := []
  blocks := [
    { startOff := 0, insts := [], term := some { inst := .cbz .W64 false (.gpr 0#5) 8#64 } },
    { startOff := 4, insts := [], term := some { inst := .ret (.gpr 30#5) } },
    { startOff := 8, insts := [], term := none, isUnreachable := true }
  ]
}

private def branchTrapIR : IRFn := {
  name := "", entry := 0, params := [.i64], retTys := [.i64], allocas := []
  blocks := [
    { params := [.i64], ops := [], term := .condBr (.eqZero64 0) 2 [] 1 [0] },
    { params := [.i64], ops := [], term := .ret [0] },
    { params := [], ops := [], term := .unreachable }
  ]
}

private theorem branchTrap_decompiled :
    checkFnDecompiled branchTrapAtom branchTrapCFG branchHints branchTrapIR = true := by
  decide +kernel

private def branchTrapSpec : AbiSpec where
  stackNeed := 0
  pre _ := emp
  post rb rb' := ⌜rb.x0 ≠ 0#64 ∧ rb'.x0 = rb.x0⌝

private def branchTrapExitHook :
    (AllocaId → BitVec 64) → List Val → BlockId → List Val → SepProp → Prop :=
  fun _ entryArgs bid _ _ => bid = 2 ∧ entryArgs = [.i64 0#64]

private theorem branchTrap_irOk (pl : LinkPlacement) :
    IRFnOkExit branchTrapExitHook branchTrapIR (calleeEnvEmpty pl [])
      (abiCallSpec 1 1 branchTrapSpec) := by
  refine irFnOkExit_abi1_noAllocas rfl fun ab x0 => ?_
  dsimp only [branchTrapIR]; ir_enter; ir_steps
  constructor <;> intro h0
  · have hzero : x0 = 0#64 := by simpa using h0
    subst hzero; exact IRReachesExit.exit_hook ⟨rfl, rfl⟩
  · have hne : x0 ≠ 0#64 := by simpa using h0
    ir_enter; ir_steps
    dsimp only [abiCallPost, regsOfArgs, branchTrapSpec]
    exact Entails.trans (Entails.of_eq (sepConj_emp _))
      (pure_sepConj_intro_left ⟨hne, rfl⟩ Entails.rfl)

/-- Exact return-or-stuck `Reaches` theorem via `liftFnAtom_sound_or_stuckAt`. -/
private theorem branchTrap_or_stuckAt (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (hctx : ctx ⊢ CodeAtomLoaded branchTrapAtom pl) :
    ∀ (rb0 : MachineRegs), rb0.sp.toNat % 16 = 0 →
      Reaches onExit (pl.atomAddr branchTrapAtom.id)
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 0 ∗ branchTrapSpec.pre rb0)
        (fun pc' =>
          (⌜pc' = rb0.x30⌝ ∗
            ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp 0 ∗ branchTrapSpec.post rb0 rb')
          ∨ₛ (⌜pc' = pl.atomAddr branchTrapAtom.id + 8#64⌝ ∗ ⌜rb0.x0 = 0#64⌝)) :=
  liftFnAtom_sound_or_stuckAt branchTrapExitHook 2 8 (fun rb0 => ⌜rb0.x0 = 0#64⌝)
    branchTrapAtom branchTrapCFG branchHints branchTrapIR (calleeEnvEmpty pl [])
    (abiCallSpec 1 1 branchTrapSpec) branchTrapSpec branchEntryBin
    hctx branchTrap_decompiled (by decide +kernel) rfl rfl (fun _ _ _ _ _ hex => hex.1)
    calleeAbiEnv_empty (fnAbiBridge_of_only rfl rfl rfl ⟨fun _ => rfl, fun _ _ => rfl⟩)
    (branchTrap_irOk pl)
    (fun rb0 _ _ _ _ _ _ _ _ _ hEntry _ hex _ _ _ _ => by
      have hx0 : rb0.x0 = 0#64 := by
        rw [hex.2] at hEntry
        simpa [branchEntryBin, valsMatchEntryLocs, abiEntryLocs, MachineRegs.readReg64,
          MachineRegs.readGpr] using hEntry
      exact Entails.trans (pure_intro hx0) (bupd_intro _))

/-- Arbitrary-stack-capacity return-or-stuck `Reaches` via `liftFnAtom_sound_or_stuck_cap`. -/
private theorem branchTrap_or_stuck_cap (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (hctx : ctx ⊢ CodeAtomLoaded branchTrapAtom pl) :
    ∀ (rb0 : MachineRegs) (cap : Nat), rb0.sp.toNat % 16 = 0 → 0 ≤ cap →
      Reaches onExit (pl.atomAddr branchTrapAtom.id)
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗ branchTrapSpec.pre rb0)
        (fun pc' =>
          (⌜pc' = rb0.x30⌝ ∗
            ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp cap ∗ branchTrapSpec.post rb0 rb')
          ∨ₛ (⌜pc' = pl.atomAddr branchTrapAtom.id + 8#64 ∧ rb0.x0 = 0#64⌝)) :=
  liftFnAtom_sound_or_stuck_cap branchTrapExitHook
    (fun rb0 pc' => ⌜pc' = pl.atomAddr branchTrapAtom.id + 8#64 ∧ rb0.x0 = 0#64⌝)
    branchTrapAtom branchTrapCFG branchHints branchTrapIR (calleeEnvEmpty pl [])
    (abiCallSpec 1 1 branchTrapSpec) branchTrapSpec branchEntryBin
    hctx branchTrap_decompiled (by decide +kernel) rfl
    calleeAbiEnv_empty (fnAbiBridge_of_only rfl rfl rfl ⟨fun _ => rfl, fun _ _ => rfl⟩)
    (branchTrap_irOk pl)
    (fun rb0 _ bid _ _ mb _ _ _ _ _ hEntry _ hex hmb _ _ _ => by
      have hbid : bid = 2 := hex.1; subst hbid
      have hoff : mb.startOff = 8 := by
        simp [branchTrapCFG] at hmb; exact congrArg FnMachBlock.startOff hmb.symm
      have hx0 : rb0.x0 = 0#64 := by
        rw [hex.2] at hEntry
        simpa [branchEntryBin, valsMatchEntryLocs, abiEntryLocs, MachineRegs.readReg64,
          MachineRegs.readGpr] using hEntry
      rw [hoff]; exact Entails.trans (pure_intro ⟨rfl, hx0⟩) (bupd_intro _))

end ExitHookAndStuckTests

/-! ## 2. Monadic `.callIndirect`, `.doCallIndirect`, & `.tailCallIndirect` -/

section CallIndirectTests

private def indVoidSpec (oldV : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre rb := ptsToU64 rb.x0 .full oldV
  post rb _ := ptsToU64 rb.x0 .full (rb.x1 + 1#64)

private def indRet1Spec (v : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre rb := ptsToU64 rb.x0 .full v
  post rb rb' := ⌜rb'.x0 = v + rb.x1⌝ ∗ ptsToU64 rb.x0 .full v

private def indRet2Spec (v : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre rb := ptsToU64 rb.x0 .full v
  post rb rb' := ∃ₛ w : BitVec 64, ⌜rb'.x0 = w ∧ rb'.x1 = v ^^^ w⌝ ∗ ptsToU64 rb.x0 .full w

private def indTailSpec (v : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre rb := ptsToU64 rb.x0 .full v
  post rb rb' := ptsToU64 rb.x0 .full (v + rb'.x0)

private def indCallees (pl : LinkPlacement)
    (fnVoid fnRet1 fnRet2 fnTail : BitVec 64) : CalleeEnv :=
  calleeEnvOfListWithAddr pl [] [] (fun addr s =>
    (addr = fnVoid ∧ ∃ oldV, s = abiCallSpecAddr 2 0 (indVoidSpec oldV)) ∨
    (addr = fnRet1 ∧ ∃ v, s = abiCallSpecAddr 2 1 (indRet1Spec v)) ∨
    (addr = fnRet2 ∧ ∃ v, s = abiCallSpecAddr 1 2 (indRet2Spec v)) ∨
    (addr = fnTail ∧ ∃ v, s = abiCallSpecAddr 1 1 (indTailSpec v)))

/-- `mprog_call` on `MProg.callIndirect` (0, 1, and 2 return values) via local `hasCallAddr`. -/
private theorem mprog_callIndirect_012_test (callees : CalleeEnv)
    (fnVoid fnRet1 fnRet2 p q x0 v0 v1 : BitVec 64)
    (h0 : callees.hasCallAddr fnVoid (abiCallSpecAddr 2 0 (indVoidSpec v0)))
    (h1 : callees.hasCallAddr fnRet1 (abiCallSpecAddr 2 1 (indRet1Spec v1)))
    (h2 : callees.hasCallAddr fnRet2 (abiCallSpecAddr 1 2 (indRet2Spec (x0 + 1#64)))) :
    MProgOk callees [] (fun _ => ⌜False⌝)
      (MProg.callIndirect fnVoid [.i64 p, .i64 x0] 0 fun _ =>
        MProg.callIndirect fnRet1 [.i64 q, .i64 x0] 1 fun rv1 =>
          MProg.callIndirect fnRet2 [.i64 p] 2 fun rv2 => MProg.ret (rv1 ++ rv2))
      [] (ptsToU64 q .full v1 ∗ ptsToU64 p .full v0)
      (fun rv _ => ∃ₛ w : BitVec 64,
        ⌜rv = [.i64 (v1 + x0), .i64 w, .i64 ((x0 + 1#64) ^^^ w)]⌝ ∗
        ptsToU64 p .full w ∗ ptsToU64 q .full v1) none := by
  mprog_call
  mprog_call with r0
  refine mprog_pure_left_sep fun hr0 => ?_
  mprog_call with a b
  refine mprog_exists_left_sep fun w => mprog_pure_left_sep fun ⟨ha, hb⟩ => MProgOk.ret ?_
  refine Entails.trans (Entails.trans ?_ (sepExists_intro _ w)) (bupd_intro _)
  exact pure_sepConj_intro_left (by simp [hr0, ha, hb]) (by sep_perm)

/-- `mprog_call` on `MProg.doCallIndirect` in a `do` chain (0, 1, 2 returns). -/
private theorem mprog_doCallIndirect_chain_test (pl : LinkPlacement)
    (fnVoid fnRet1 fnRet2 fnTail p q x0 v0 v1 : BitVec 64) :
    MProgOk (indCallees pl fnVoid fnRet1 fnRet2 fnTail) [] (fun _ => ⌜False⌝)
      (do
        let _ ← MProg.doCallIndirect fnVoid [.i64 p, .i64 x0] 0
        let rv1 ← MProg.doCallIndirect fnRet1 [.i64 q, .i64 x0] 1
        let rv2 ← MProg.doCallIndirect fnRet2 [.i64 p] 2
        MProg.ret (rv1 ++ rv2))
      [] (ptsToU64 q .full v1 ∗ ptsToU64 p .full v0)
      (fun rv _ => ∃ₛ w : BitVec 64,
        ⌜rv = [.i64 (v1 + x0), .i64 w, .i64 ((x0 + 1#64) ^^^ w)]⌝ ∗
        ptsToU64 p .full w ∗ ptsToU64 q .full v1) none := by
  mprog_call (indVoidSpec v0); · left; exact ⟨rfl, v0, rfl⟩
  mprog_call (indRet1Spec v1) with r0; · right; left; exact ⟨rfl, v1, rfl⟩
  refine mprog_pure_left_sep fun hr0 => ?_
  mprog_call (indRet2Spec (x0 + 1#64)) with a b; · right; right; left; exact ⟨rfl, x0 + 1#64, rfl⟩
  refine mprog_exists_left_sep fun w => mprog_pure_left_sep fun ⟨ha, hb⟩ => MProgOk.ret ?_
  refine Entails.trans (Entails.trans ?_ (sepExists_intro _ w)) (bupd_intro _)
  exact pure_sepConj_intro_left (by simp [hr0, ha, hb]) (by sep_perm)

/-- `mprog_call` on `MProg.tailCallIndirect` against `calleeEnvOfListWithAddr`. -/
private theorem mprog_tailCallIndirect_test (pl : LinkPlacement)
    (fnVoid fnRet1 fnRet2 fnTail p q v w : BitVec 64) :
    MProgOk (indCallees pl fnVoid fnRet1 fnRet2 fnTail) []
      (fun rv => abiCallPostAddr (indTailSpec v) 1 1 [.i64 p] rv ∗ ptsToU64 q .full w)
      (MProg.tailCallIndirect fnTail [.i64 p] : MProg (List Val))
      [] (ptsToU64 q .full w ∗ ptsToU64 p .full v) (fun _ _ => ⌜False⌝) none := by
  mprog_call (abiCallSpecAddr 1 1 (indTailSpec v))
  right; right; right; exact ⟨rfl, v, rfl⟩

/-- `mprog_call` on `MProg.tailCallIndirect` with non-empty `ro`/`rw` and local `hasCallAddr`. -/
private theorem mprog_tailCallIndirect_ro_rw_test (callees : CalleeEnv)
    (fnTail roBase rwBase p q v w : BitVec 64) (roBs rwBuf : List (BitVec 8))
    (htail : callees.hasCallAddr fnTail (abiCallSpecAddr 1 1 (indTailSpec v))) :
    MProgOk callees [(roBase, .discarded, roBs)]
      (fun rv => abiCallPostAddr (indTailSpec v) 1 1 [.i64 p] rv ∗
        rwRegionsOwn [RWRegion.init rwBase rwBuf] ∗
        regionsOwn [(roBase, .discarded, roBs)] ∗ ptsToU64 q .full w)
      (MProg.tailCallIndirect fnTail [.i64 p] : MProg (List Val))
      [RWRegion.init rwBase rwBuf] (ptsToU64 q .full w ∗ ptsToU64 p .full v)
      (fun _ _ => ⌜False⌝) none := by
  mprog_call

/-- Callee using `x8` as hidden `sret` out-pointer: writes `rb.x0 + 7` to `[rb.x8]`. -/
private def indSretSpec (oldV : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre rb := ptsToU64 rb.x8 .full oldV
  post rb _ := ptsToU64 rb.x8 .full (rb.x0 + 7#64)

/-- `mprog_call` on `MProg.callIndirectSret` via local `hasCallAddr` (`abiCallSpecAddrSret`). -/
private theorem mprog_callIndirectSret_test (callees : CalleeEnv)
    (fnSret outPtr x0 oldV : BitVec 64)
    (hsret : callees.hasCallAddr fnSret (abiCallSpecAddrSret 1 0 (indSretSpec oldV))) :
    MProgOk callees [] (fun _ => ⌜False⌝)
      (MProg.callIndirectSret fnSret [.i64 outPtr, .i64 x0] 0 fun _ => MProg.ret [Val.i64 x0])
      [] (ptsToU64 outPtr .full oldV)
      (fun rv _ => ⌜rv = [Val.i64 x0]⌝ ∗ ptsToU64 outPtr .full (x0 + 7#64)) none := by
  mprog_call
  exact MProgOk.ret (Entails.trans (pure_sepConj_intro_left rfl (by simp only [rwRegionsOwn, regionsOwn]; sep_perm)) (bupd_intro _))

/-- Mixed standard + `sret` indirect calls via `MProg.doCallIndirectSret`, `MProg.doCallIndirect`,
    and `calleeAddrOk_abi_by`. -/
private def mixedIndCallees (pl : LinkPlacement)
    (fnSret fnRet1 : BitVec 64) : CalleeEnv :=
  calleeEnvOfListWithAddr pl [] [] (fun addr s =>
    (addr = fnSret ∧ ∃ oldV, s = abiCallSpecAddrSret 1 0 (indSretSpec oldV)) ∨
    (addr = fnRet1 ∧ ∃ v, s = abiCallSpecAddr 2 1 (indRet1Spec v)))

private theorem mixedIndCallees_addrOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (fnSret fnRet1 : BitVec 64)
    (hsret : ∀ oldV, AbiCallOk onExit fnSret ctx (indSretSpec oldV))
    (hret1 : ∀ v, AbiCallOk onExit fnRet1 ctx (indRet1Spec v)) :
    CalleeAddrOk onExit ctx 0 (mixedIndCallees pl fnSret fnRet1).hasCallAddr := by
  refine calleeAddrOk_abi_by fun tgt irSpec h => ?_
  rcases h with ⟨htgt, oldV, hsp⟩ | ⟨htgt, v, hsp⟩
  · exact Or.inr ⟨1, 0, indSretSpec oldV, by decide, by decide, hsp, {}, Nat.le_refl 0, htgt ▸ hsret oldV⟩
  · exact Or.inl ⟨2, 1, indRet1Spec v, by decide, by decide, hsp, {}, Nat.le_refl 0, htgt ▸ hret1 v⟩

private theorem mprog_doCallIndirectSret_chain_test (pl : LinkPlacement)
    (fnSret fnRet1 outPtr q x0 oldV v1 : BitVec 64) :
    MProgOk (mixedIndCallees pl fnSret fnRet1) [] (fun _ => ⌜False⌝)
      (do
        let _ ← MProg.doCallIndirectSret fnSret [.i64 outPtr, .i64 x0] 0
        let rv1 ← MProg.doCallIndirect fnRet1 [.i64 q, .i64 x0] 1
        MProg.ret rv1)
      [] (ptsToU64 q .full v1 ∗ ptsToU64 outPtr .full oldV)
      (fun rv _ => ⌜rv = [.i64 (v1 + x0)]⌝ ∗
        ptsToU64 outPtr .full (x0 + 7#64) ∗ ptsToU64 q .full v1) none := by
  mprog_call (indSretSpec oldV); · left; exact ⟨rfl, oldV, rfl⟩
  mprog_call (indRet1Spec v1) with r0; · right; exact ⟨rfl, v1, rfl⟩
  refine mprog_pure_left_sep fun hr0 => MProgOk.ret ?_
  exact Entails.trans (pure_sepConj_intro_left (by simp [hr0]) (by sep_perm)) (bupd_intro _)

/-- `mprog_step` reduces `MProg.bind (MProg.doCallIndirectSret ...) k` into `MProg.callIndirectSret`. -/
private theorem mprog_step_doCallIndirectSret_test (callees : CalleeEnv)
    (fnSret outPtr x0 oldV : BitVec 64)
    (hsret : callees.hasCallAddr fnSret (abiCallSpecAddrSret 1 0 (indSretSpec oldV))) :
    MProgOk callees [] (fun _ => ⌜False⌝)
      (do
        let _ ← MProg.doCallIndirectSret fnSret [.i64 outPtr, .i64 x0] 0
        MProg.ret [Val.i64 x0])
      [] (ptsToU64 outPtr .full oldV)
      (fun rv _ => ⌜rv = [Val.i64 x0]⌝ ∗ ptsToU64 outPtr .full (x0 + 7#64)) none := by
  mprog_step
  mprog_call
  exact MProgOk.ret
    (Entails.trans (pure_sepConj_intro_left rfl (by simp only [rwRegionsOwn, regionsOwn]; sep_perm))
      (bupd_intro _))

/--
error: mprog_call: could not auto-infer callee spec for target
-/
#guard_msgs (substring := true) in
example (callees : CalleeEnv) (target outPtr p : BitVec 64) :
    MProgOk callees [] (fun _ => ⌜False⌝)
      (MProg.doCallIndirectSret target [.i64 outPtr, .i64 p] 0) [] emp (fun _ _ => emp) none := by
  mprog_call

/--
error: mprog_call: could not auto-infer callee spec for target
-/
#guard_msgs (substring := true) in
example (callees : CalleeEnv) (target p : BitVec 64) :
    MProgOk callees [] (fun _ => ⌜False⌝)
      (MProg.doCallIndirect target [.i64 p] 0) [] emp (fun _ _ => emp) none := by
  mprog_call

end CallIndirectTests

/-! ## 3. General `locs : List (Loc × Ty)` & `.vreg` Entry-Arg Bridges -/

section VregEntryLocsTests

private abbrev mixedVregLocs : List (Loc × Ty) :=
  [(.gpr 0#5, .i64), (.vreg 0#5, .v128), (.vreg 1#5, .v128)]

private theorem validUniqueEntryLocs_mixed_ok :
    validUniqueEntryLocs mixedVregLocs = true := by decide +kernel

private theorem validUniqueEntryLocs_dup_rejected :
    validUniqueEntryLocs [(.vreg 0#5, .v128), (.vreg 0#5, .v128)] = false := by decide +kernel

private theorem validUniqueEntryLocs_xzr_rejected :
    validUniqueEntryLocs [(.gpr 31#5, .i64)] = false := by decide +kernel

/-- `packEntryLocVals_readEntryLocVals_inv` recovers mixed GPR + `.vreg` arguments. -/
private theorem pack_read_mixedVregLocs_roundtrip (p : BitVec 64) (a b : BitVec 128) :
    readEntryLocVals
      (regsOfEntryLocVals mixedVregLocs [.i64 p, .v128 a, .v128 b]) mixedVregLocs =
      [.i64 p, .v128 a, .v128 b] := by
  have hpack : packEntryLocVals {} mixedVregLocs [.i64 p, .v128 a, .v128 b] =
      some (regsOfEntryLocVals mixedVregLocs [.i64 p, .v128 a, .v128 b]) := rfl
  exact (packEntryLocVals_readEntryLocVals_inv validUniqueEntryLocs_mixed_ok hpack).symm

/-- `eor v0.16b, v0.16b, v1.16b; str q0, [x0]; ret`. -/
private def vregXorStoreAtom : CodeAtom := {
  id := { unit := "vdec_vreg_test", idx := 3 }, debugName := ".text.vreg_xor_store", align := 4
  bytes := le32 0x6e211c00#32 ++ le32 0x3d800000#32 ++ le32 0xd65f03c0#32
  relocs := []
}

private def vregXorStoreCFG : FnMachCFG := {
  entry := 0, symSigs := []
  blocks := [{
    startOff := 0
    insts := [
      { inst := .simdThreeSame true true 0#2 1#5 3#5 0#5 0#5 },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 0#5) 0#64) }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def vregXorStoreHints : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
  blockIns := [{ spOff := 0, symLocs := calleeSavedLocs, ssaLocs := mixedVregLocs }]
  retRegs := abiRetRegs 1
}

private def vregXorStoreIR : IRFn := {
  name := "", entry := 0, params := [.i64, .v128, .v128], retTys := [.i64], allocas := []
  blocks := [{
    params := [.i64, .v128, .v128]
    ops := [.pure (.simdThreeSame true true 0#2 3#5) [1, 0], .storeQ 3 0]
    term := .ret [3]
  }]
}

private theorem vregXorStore_decompiled :
    checkFnDecompiled vregXorStoreAtom vregXorStoreCFG vregXorStoreHints vregXorStoreIR = true := by
  decide +kernel

private def vregXorStoreSpec (oldV : BitVec 128) : AbiSpec where
  stackNeed := 0
  pre rb := ptsToU128 rb.x0 .full oldV
  post rb rb' := ⌜rb'.x0 = rb.x0⌝ ∗ ptsToU128 rb.x0 .full (rb.simd.v0 ^^^ rb.simd.v1)

/-- End-to-end `CodeAtom` → `AtomSep.AbiCallOk` via `liftFnAtom_monadic_locs_sound`. -/
private theorem vregXorStore_abiCallOk (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (hctx : ctx ⊢ CodeAtomLoaded vregXorStoreAtom pl)
    (oldV : BitVec 128) :
    AbiCallOk onExit (pl.atomAddr vregXorStoreAtom.id) ctx (vregXorStoreSpec oldV) := by
  refine liftFnAtom_monadic_locs_sound vregXorStoreAtom vregXorStoreCFG vregXorStoreHints
    vregXorStoreIR (calleeEnvEmpty pl []) (vregXorStoreSpec oldV) mixedVregLocs 1
    (fun _ => []) (fun _ => []) (fun rb => ptsToU128 rb.x0 .full oldV) (fun _ => 2)
    hctx vregXorStore_decompiled (by decide +kernel) rfl rfl rfl rfl
    ⟨fun _ => rfl, fun _ _ => rfl⟩ calleeAbiEnv_empty
    (fun rb => by
      dsimp only [vregXorStoreSpec, rwRegionsOwn, regionsOwn]
      exact Entails.trans (Entails.of_eq (by rw [emp_sepConj, emp_sepConj])) (bupd_intro _))
    (fun rb ab => ?_)
  simp only [evalMonadicFuel, vregXorStoreIR, evalMonadicOps, evalPureOp, evalSimdThreeSameVal_eor_q,
    envGetList, envGet, readEntryLocVals, MachineRegs.readReg64, MachineRegs.readVReg128,
    Val.as64, Val.as128, List.getElem?_cons_zero, allocasToRWRegions, List.nil_append]
  refine mprog_store_u128 (v := rb.simd.v0 ^^^ rb.simd.v1) (oldV := oldV) (R := emp)
    (Entails.of_eq (sepConj_emp _).symm) ?_
  refine mprog_ret_noalloca ?_
  simp only [abiCallPostLocs, regsOfEntryLocVals, packEntryLocVals,
    MachineRegs.writeReg64, MachineRegs.writeVReg128, vregXorStoreSpec]
  exact pure_sepConj_intro_left rfl (Entails.of_eq (sepConj_emp _))

/-- `mprog_call` calling a `CalleeEnv` entry using `abiCallSpecLocs` with `.vreg` arguments. -/
private theorem mprog_call_vreg_locs_test (pl : LinkPlacement)
    (p : BitVec 64) (oldV a b : BitVec 128) :
    let callees : CalleeEnv := calleeEnvOfList pl [] [
      fun s => ∃ ov, s = abiCallSpecLocs mixedVregLocs 1 (vregXorStoreSpec ov)
    ]
    MProgOk callees [] (fun _ => ⌜False⌝)
      (do
        let rv ← MProg.doCall 0 [.i64 p, .v128 a, .v128 b] 1
        MProg.ret rv)
      [] (ptsToU128 p .full oldV)
      (fun rv _ => ⌜rv = [.i64 p]⌝ ∗ ptsToU128 p .full (a ^^^ b)) none := by
  intro callees
  mprog_call (abiCallSpecLocs mixedVregLocs 1 (vregXorStoreSpec oldV)) with r0
  · exact ⟨oldV, rfl⟩
  refine MProgOk.pure_left fun hr0 => MProgOk.ret ?_
  have hr0' : r0 = p := hr0
  subst hr0'
  refine Entails.trans (pure_sepConj_intro_left rfl ?_) (bupd_intro _)
  dsimp only [rwRegionsOwn, regionsOwn]
  exact Entails.of_eq (by rw [emp_sepConj, emp_sepConj]; rfl)

end VregEntryLocsTests

/-! ## 4. Soundness Axiom Audit -/

/--
info: '_private.ProofLib.Testing.VDec.StuckExitCallIndirectVregTests.0.VDec.Testing.StuckExitCallIndirectVreg.branchSpin_abiCallOk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms branchSpin_abiCallOk

/--
info: '_private.ProofLib.Testing.VDec.StuckExitCallIndirectVregTests.0.VDec.Testing.StuckExitCallIndirectVreg.branchTrap_or_stuckAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms branchTrap_or_stuckAt

/--
info: '_private.ProofLib.Testing.VDec.StuckExitCallIndirectVregTests.0.VDec.Testing.StuckExitCallIndirectVreg.vregXorStore_abiCallOk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms vregXorStore_abiCallOk

end VDec.Testing.StuckExitCallIndirectVreg
