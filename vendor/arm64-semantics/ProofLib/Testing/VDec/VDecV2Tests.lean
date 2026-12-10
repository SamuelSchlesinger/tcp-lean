/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.VDec.V2
import ProofLib.VDec.Lift.FnCert
import ProofLib.SymExec.InvFrame

/-!
# VDec V2 End-to-End & Automation Regression Tests (`ProofLib.Testing.VDec.VDecV2Tests`)

Covers:
1. Pure `wpBlock`, `condBr` (`wp_branch`), `switch` (`wp_switch`), and `wp_nat_loop` loop automation.
2. Stack `alloca` auto-splitting & byte carving (`store`, `storePair64`, `load`) inside IPM.
3. Direct (`Op.call`) & indirect (`Op.callIndirect` / `Term.tailCallIndirect`) calls with `FnSpecAt`
   and auto-synthesized `wp_call`.
4. Real decompiled AArch64 `CodeAtom` lifting via `liftFn_sound_direct` and V1 export via
   `liftFn_abiCallOk`.
5. Negative `#guard_msgs` tests verifying clean error diagnostics.
-/

set_option autoImplicit false

namespace VDec.Testing.VDecV2Tests

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink
open VDec.IR VDec.Lift VDec.V2

/-! ## 1. Pure, Branch, Switch, & Loop Automation -/

private def countLoopIR : IRFn := {
  name := "count_loop"
  entry := 0
  params := [.i64]
  retTys := [.i64]
  allocas := []
  blocks := [
    -- b0(n): jump b1(n, 0)  (env: [i=0, n=1])
    { params := [.i64]
      ops := [.pure (.const64 0#64) []]
      term := .jump 1 [1, 0] },
    -- b1(n, i): condBr (n - i == 0) -> b2(i) else b3(n, i)
    --   entry env = [i, n]; after sub64 [1, 0]: env' = [n - i, i, n]
    { params := [.i64, .i64]
      ops := [.pure .sub64 [1, 0]]
      term := .condBr (.eqZero64 0) 2 [1] 3 [2, 1] },
    -- b2(res): ret res
    { params := [.i64]
      ops := []
      term := .ret [0] },
    -- b3(n, i): i' = i + 1; jump b1(n, i')  (env: [i, n]; add64 [0, 1] -> env': [1, i, n] -> add64 [1, 0])
    { params := [.i64, .i64]
      ops := [
        .pure (.const64 1#64) [],
        .pure .add64 [1, 0]
      ]
      term := .jump 1 [3, 0] }
  ]
}

private theorem countLoop_ok (onExit : ProcessOutcome → Prop) (cfg : CallCfg)
    (ab : AllocaId → BitVec 64) (n : BitVec 64) :
    emp ⊢ wpBlock onExit cfg countLoopIR ab (fun rv => ⌜rv = [.i64 n]⌝) 0 [.i64 n] := by
  let Inv : Nat → BlockId → List Val → SepProp := fun k bid args =>
    if bid = 1 then
      ∃ₛ i : BitVec 64,
        ⌜args = [.i64 n, .i64 i] ∧ k = n.toNat - i.toNat ∧ i.toNat ≤ n.toNat⌝
    else ⌜False⌝
  iStart
  wp_steps
  wp_jump
  iStop
  refine Entails.trans ?_ (VDec.V2.wpBlock_nat_loop Inv ?_ n.toNat 1 [.i64 n, .i64 0#64])
  · simp only [Inv, ↓reduceIte]
    iStart
    iExists 0#64
    iPureIntro
    exact ⟨rfl, by simp, Nat.zero_le _⟩
  · intro k bid bargs ih
    iStart
    dsimp only [Inv]
    split
    · rename_i hbid
      subst hbid
      iDestruct H as ⟨%i, %hi⟩
      rcases hi with ⟨hargs, hk, hle⟩
      subst hargs
      wp_steps
      wp_branch
      · intro heq
        have hi : i = n := by
          have hzero : n - i = 0#64 := by simpa [beq_iff_eq] using heq
          bv_omega
        subst hi
        wp_steps
        wp_ret
      · intro hne
        have hne' : i ≠ n := by
          intro h
          subst h
          simp at hne
        have hlt : i.toNat < n.toNat := by
          have : i.toNat ≠ n.toNat := fun h => hne' (BitVec.eq_of_toNat_eq h)
          omega
        have hk' : (i + 1#64).toNat ≤ n.toNat := by
          have h1 : (i + 1#64).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]
            have : n.toNat < 2 ^ 64 := n.isLt
            simp [Nat.mod_eq_of_lt (by omega : i.toNat + 1 < 2 ^ 64)]
          omega
        have hdec : n.toNat - (i + 1#64).toNat < k := by
          have h1 : (i + 1#64).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]
            have : n.toNat < 2 ^ 64 := n.isLt
            simp [Nat.mod_eq_of_lt (by omega : i.toNat + 1 < 2 ^ 64)]
          omega
        wp_steps
        wp_jump
        iApply (ih (n.toNat - (i + 1#64).toNat) hdec 1 [.i64 n, .i64 (i + 1#64)])
        simp only [Inv, ↓reduceIte]
        iExists (i + 1#64)
        iPureIntro
        exact ⟨rfl, rfl, hk'⟩
    · iDestruct H as %hf
      cases hf

private def switchIR : IRFn := {
  name := "switch_test"
  entry := 0
  params := [.i64]
  retTys := [.i64]
  allocas := []
  blocks := [
    { params := [.i64]
      ops := []
      term := .switch 0 [(0#64, 1, []), (1#64, 2, [])] },
    { params := []
      ops := [.pure (.const64 10#64) []]
      term := .ret [0] },
    { params := []
      ops := [.pure (.const64 20#64) []]
      term := .ret [0] }
  ]
}

private theorem switch_ok (onExit : ProcessOutcome → Prop) (cfg : CallCfg)
    (ab : AllocaId → BitVec 64) (x : BitVec 64) (hx : x = 0#64 ∨ x = 1#64) :
    emp ⊢ wpBlock onExit cfg switchIR ab
      (fun rv => ⌜rv = [.i64 (if x = 0#64 then 10#64 else 20#64)]⌝)
      0 [.i64 x] := by
  iStart
  wp_steps
  wp_switch
  · intro heq0
    wp_steps
    wp_ret
  · intro hne0 heq1
    wp_steps
    wp_ret
  · intro hne0 hne1
    rcases hx with rfl | rfl
    · exact absurd rfl hne0
    · exact absurd rfl hne1

/-! ## 2. Stack `alloca` Carving & Store/Load Automation -/

private def allocaRoundtripIR : IRFn := {
  name := "alloca_roundtrip"
  entry := 0
  params := [.i64, .i64]
  retTys := [.i64]
  allocas := [16]
  blocks := [{
    params := [.i64, .i64]
    -- entry env = [a1, a0] (since args = [a0, a1], reversed = [a1, a0])
    ops := [
      .pure (.allocaAddr 0 0) [],            -- env[0] = a0ptr
      .store .W64 0 2,                       -- store a0 at a0ptr
      .pure (.allocaAddr 0 8) [],            -- env[0] = a0ptr+8
      .store .W64 0 2,                       -- store a1 at a0ptr+8
      .load .W64 false true 1,               -- env[0] = loaded a0
      .load .W64 false true 1,               -- env[0] = loaded a1
      .pure .add64 [1, 0]                    -- env[0] = a0 + a1
    ]
    term := .ret [0]
  }]
}

private theorem allocaRoundtrip_ok (onExit : ProcessOutcome → Prop) (cfg : CallCfg) :
    FnV2Ok onExit cfg emp allocaRoundtripIR
      (.fn2 (pre := fun _ _ => emp) (post := fun x y r => ⌜r = x + y⌝)) := by
  v2_start
  wp_steps
  iMod (ptsTo_uninit_of_full (allocaBase 0) (leBytes64 a0)) as hu0
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 8#64) (leBytes64 a1)) as hu1
  wp_ret
  simp only [leBytes64, List.length_cons, List.length_nil, Nat.reduceAdd]
  iStop
  have hadd := ptsToUninit_add (addr := allocaBase 0) (m := 8) (n := 8) (by decide)
  rw [show (16 : Nat) = 8 + 8 from rfl, hadd]
  iStart
  iFrame

/-! ## 3. Direct Call With Auto-Synthesized `FnSpecAt` & Multi-Return -/

@[reducible] private def pairSpec : CallSpec :=
  .fn1_pair (stackNeed := 16)
    (pre := fun _ => emp)
    (post := fun x r0 r1 => ⌜r0 = x + 1#64 ∧ r1 = x + 2#64⌝)

private def directCallerIR : IRFn := {
  name := "direct_caller"
  entry := 0
  params := [.i64]
  retTys := [.i64]
  allocas := []
  blocks := [{
    params := [.i64]
    ops := [
      .call 0 [0] 2,         -- returns [x+1, x+2] -> env = [x+2, x+1, x]
      .pure .add64 [1, 0]    -- (x + 1) + (x + 2)
    ]
    term := .ret [0]
  }]
}

private theorem directCaller_ok (onExit : ProcessOutcome → Prop) (addr : BitVec 64)
    (x : BitVec 64) :
    FnSpecAt onExit addr pairSpec ⊢
      wpBlock onExit
        { symAddr := fun _ => addr
          maxCalleeStack := 32
          symSig? := fun _ => some (1, 2) }
        directCallerIR (fun _ => 0#64)
        (fun rv => ⌜rv = [.i64 ((x + 1#64) + (x + 2#64))]⌝)
        0 [.i64 x] := by
  iStart
  wp_steps
  wp_call
  wp_steps
  iDestruct hCallPost as %hp
  rcases hp with ⟨rfl, rfl⟩
  wp_ret

/-! ## 4. Real Decompiled AArch64 `CodeAtom` End-to-End Proofs (`liftFn_sound_direct` + `liftFn_abiCallOk`) -/

private def allCalleeSymLocs : List (Loc × SymVal) :=
  CalleeReg.all.map (fun c => (.gpr c.toIdx, .savedCallee c))

private def blrCallAtom : CodeAtom := {
  id := ⟨"test", 20⟩
  debugName := "blr_caller"
  align := 4
  bytes :=
    leBytes32 0xa9bf7bfd#32 ++ -- stp x29, x30, [sp, #-16]!
    leBytes32 0xd63f0020#32 ++ -- blr x1
    leBytes32 0xa8c17bfd#32 ++ -- ldp x29, x30, [sp], #16
    leBytes32 0xd65f03c0#32    -- ret
  relocs := []
}

private def blrCallCfg : FnMachCFG := {
  entry := 0
  blocks := [{
    startOff := 0
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (BitVec.ofInt 64 (-16))) },
      { inst := .blr (.gpr 1#5), reloc := .blr 1 1 },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 16#64) }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def blrCallHints : FnHints := {
  layout := { frameSize := 16, maxCalleeStack := 64, regions := [.slot 0 0 8, .slot 1 8 8] }
  blockIns := [{ spOff := 0, symLocs := allCalleeSymLocs,
                 ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)] }]
  retRegs := [(.gpr 0#5, .i64)]
}

private def blrCallIR : IRFn := {
  name := ""
  entry := 0
  params := [.i64, .i64]
  retTys := [.i64]
  allocas := []
  blocks := [{
    params := [.i64, .i64]
    ops := [.callIndirect 0 [1] 1]
    term := .ret [0]
  }]
}

private def blrCallerSpec (onExit : ProcessOutcome → Prop) (fnPtr : BitVec 64)
    (calleeSpec : CallSpec) : CallSpec :=
  .fn2 (stackNeed := 80)
    (pre := fun _x fp => ⌜fp = fnPtr⌝ ∗ FnSpecAt onExit fnPtr calleeSpec ∗ calleeSpec.pre [.gpr _x])
    (post := fun x _fp r => calleeSpec.post [.gpr x] [.gpr r])

private theorem blrCall_decompiled :
    checkFnDecompiledGotAt blrCallAtom blrCallCfg blrCallHints blrCallIR .sysv = true := by
  decide +kernel

/-- Full V2 machine-code proof for `blr_caller` + export back to V1 `AbiCallOk`. -/
private theorem blrCall_v2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (fnPtr : BitVec 64) (calleeSpec : CallSpec)
    (hnoVen : ∀ off, pl.veneerAt blrCallAtom.id off = none)
    (hcalleeSig : calleeSpec.sig = { argLocs := [.x 0], retLocs := [.x 0], stackNeed := 64 }) :
    CodeAtomLoaded blrCallAtom pl ⊢
      FnSpecAt onExit (pl.atomAddr blrCallAtom.id) (blrCallerSpec onExit fnPtr calleeSpec) := by
  have hchkSig : CallSig.fitsCall calleeSpec.sig false 1 1 64 .sysv = true := by
    rw [hcalleeSig]; decide
  have hok : FnV2Ok onExit
      (CallCfg.ofFn pl blrCallCfg blrCallHints
        ((blrCallerSpec onExit fnPtr calleeSpec).sig.stackNeed - blrCallHints.layout.frameSize)
        (blrCallerSpec onExit fnPtr calleeSpec).sig.flavor)
      (CodeAtomLoaded blrCallAtom pl ∗ emp) blrCallIR (blrCallerSpec onExit fnPtr calleeSpec) := by
    dsimp only [blrCallerSpec]
    v2_start
    iDestruct H1 as %hfp
    rw [← hfp] at *
    wp_steps
    wp_call calleeSpec
    wp_steps
    wp_ret
  rw [← BitVec.add_zero (pl.atomAddr blrCallAtom.id)]
  exact Entails.trans (by rw [sepConj_emp]; exact Entails.rfl)
    (liftFn_sound_direct (onExit := onExit) (pl := pl) (extraCtx := emp)
      blrCallAtom blrCallCfg blrCallHints blrCallIR
      (blrCallerSpec onExit fnPtr calleeSpec) blrCall_decompiled hnoVen (hnoGot := rfl)
      (hchkSpec := by simp only [blrCallerSpec, CallSpec.fn2]; decide) hok)

private theorem blrCall_v1_abiCallOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (fnPtr : BitVec 64) (calleeSpec : CallSpec)
    (hnoVen : ∀ off, pl.veneerAt blrCallAtom.id off = none)
    (hcalleeSig : calleeSpec.sig = { argLocs := [.x 0], retLocs := [.x 0], stackNeed := 64 }) :
    AbiCallOk onExit (pl.atomAddr blrCallAtom.id) (CodeAtomLoaded blrCallAtom pl)
      (blrCallerSpec onExit fnPtr calleeSpec).toAbiSpec :=
  abiCallOk_of_fnSpecAt (blrCall_v2_ok fnPtr calleeSpec hnoVen hcalleeSig)

private def tailBrAtom : CodeAtom := {
  id := ⟨"test", 21⟩
  debugName := "tail_br_dispatch"
  align := 4
  bytes := leBytes32 0xd61f0040#32
  relocs := []
}

private def tailBrCfg : FnMachCFG := {
  entry := 0
  blocks := [{
    startOff := 0
    insts := []
    term := some { inst := .br (.gpr 2#5), reloc := .tailBr 2 }
  }]
}

private def tailBrHints : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 64, regions := [] }
  blockIns := [{ spOff := 0, symLocs := allCalleeSymLocs,
                 ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)] }]
  retRegs := [(.gpr 0#5, .i64)]
}

private def tailBrIR : IRFn := {
  name := ""
  entry := 0
  params := [.i64, .i64, .i64]
  retTys := [.i64]
  allocas := []
  blocks := [{
    params := [.i64, .i64, .i64]
    ops := []
    term := .tailCallIndirect 0 [2, 1]
  }]
}

private def tailBrCallerSpec (onExit : ProcessOutcome → Prop) (fnPtr : BitVec 64)
    (calleeSpec : CallSpec) : CallSpec :=
  .fn3 (stackNeed := 64)
    (pre := fun x y fp =>
      ⌜fp = fnPtr⌝ ∗ FnSpecAt onExit fnPtr calleeSpec ∗ calleeSpec.pre [.gpr x, .gpr y])
    (post := fun x y _fp r => calleeSpec.post [.gpr x, .gpr y] [.gpr r])

private theorem tailBr_decompiled :
    checkFnDecompiledGotAt tailBrAtom tailBrCfg tailBrHints tailBrIR .sysv = true := by
  decide +kernel

/-- Full V2 proof for `br x2` indirect tail call (`Term.tailCallIndirect`). -/
private theorem tailBr_v2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (fnPtr : BitVec 64) (calleeSpec : CallSpec)
    (hnoVen : ∀ off, pl.veneerAt tailBrAtom.id off = none)
    (hcalleeSig : calleeSpec.sig = { argLocs := [.x 0, .x 1], retLocs := [.x 0], stackNeed := 64 }) :
    CodeAtomLoaded tailBrAtom pl ⊢
      FnSpecAt onExit (pl.atomAddr tailBrAtom.id) (tailBrCallerSpec onExit fnPtr calleeSpec) := by
  have hchkCall : (CallCfg.ofFn pl tailBrCfg tailBrHints 64 .sysv).checkCall none 2 1
      calleeSpec.sig = true := by
    rw [hcalleeSig]
    dsimp only [CallCfg.checkCall, CallCfg.ofFn, symSigMatches]
    decide
  have hok : FnV2Ok onExit
      (CallCfg.ofFn pl tailBrCfg tailBrHints
        ((tailBrCallerSpec onExit fnPtr calleeSpec).sig.stackNeed - tailBrHints.layout.frameSize)
        (tailBrCallerSpec onExit fnPtr calleeSpec).sig.flavor)
      (CodeAtomLoaded tailBrAtom pl ∗ emp) tailBrIR (tailBrCallerSpec onExit fnPtr calleeSpec) := by
    dsimp only [tailBrCallerSpec, tailBrIR]
    v2_start
    iDestruct H1 as %hfp
    rw [← hfp] at *
    wp_steps
    refine AtomSep.IPM.EnvsEntails.conseq_goal (VDec.V2.wpTerm_tailCallIndirect calleeSpec hchkCall) ?_
    dsimp only [VDec.IR.IRFn.allocas, tailBrIR, CallCfg.ofFn, CallCfg.retCount, tailBrHints,
      VDec.IR.envGetList, VDec.IR.envGet, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal,
      VDec.IR.Val.as64, List.map]
    iFrame!
    iIntros retVals %hshape hpost
    iModIntro
    rcases hshape with ⟨hlen, h64⟩
    rcases retVals with _ | ⟨v0, _ | _⟩
    · simp at hlen
    · rcases h64 v0 (by simp) with ⟨r0, rfl⟩
      dsimp only [CallSpec.listGetD, AbiVal.as64, abiValsOfVals, abiValOfVal, List.map]
      iFrame!
    · simp at hlen
  have hent := liftFn_sound_direct (onExit := onExit) (pl := pl) (extraCtx := emp)
    tailBrAtom tailBrCfg tailBrHints tailBrIR
    (tailBrCallerSpec onExit fnPtr calleeSpec) tailBr_decompiled hnoVen (hnoGot := rfl)
    (hchkSpec := by simp only [tailBrCallerSpec, CallSpec.fn3]; decide) hok
  dsimp only [tailBrCfg] at hent
  rw [BitVec.add_zero] at hent
  refine Entails.trans ?_ hent
  rw [sepConj_emp]
  exact Entails.rfl

/-! ## 5. Negative `#guard_msgs` Tests -/

/-- error: wp_step: could not step operation `Op.load MemWidth.W64 false true 0` (check ownership in context) -/
#guard_msgs in
example (onExit : ProcessOutcome → Prop) (cfg : CallCfg) (ab : AllocaId → BitVec 64)
    (addr : BitVec 64) :
    emp ⊢ wpBlock onExit cfg
      { entry := 0, params := [.i64], retTys := [.i64], allocas := [],
        blocks := [{ params := [.i64], ops := [.load .W64 false true 0], term := .ret [0] }] }
      ab (fun _ => emp) 0 [.i64 addr] := by
  iStart
  wp_block
  wp_step

/-! ## 6. Wave 3.1 Regression Tests (`wp_branch hbr`, slice-length `solvePureSideGoal`, symbolic `stackNeed`, safe `addrMatches`) -/

private theorem test_wp_branch_ident (onExit : ProcessOutcome → Prop) (cfg : CallCfg)
    (ab : AllocaId → BitVec 64) (x : BitVec 64) :
    emp ⊢ wpBlock onExit cfg
      { entry := 0, params := [.i64], retTys := [.i64], allocas := [],
        blocks := [
          { params := [.i64], ops := [], term := .condBr (.eqZero64 0) 1 [0] 2 [0] },
          { params := [.i64], ops := [], term := .ret [0] },
          { params := [.i64], ops := [], term := .ret [0] }
        ] }
      ab (fun rv => ⌜rv = [.i64 x]⌝) 0 [.i64 x] := by
  iStart
  wp_steps
  wp_branch hbr
  · wp_steps; wp_ret
  · wp_steps; wp_ret

private theorem test_slice_load_auto_length (onExit : ProcessOutcome → Prop) (cfg : CallCfg)
    (ab : AllocaId → BitVec 64) (base : BitVec 64) (bs : List (BitVec 8))
    (off : Nat) (hbound : off + 8 ≤ bs.length) :
    ptsTo (base + BitVec.ofNat 64 off) .discarded ((bs.drop off).take 8) ⊢
      wpBlock onExit cfg
        { entry := 0, params := [.i64], retTys := [.i64], allocas := [],
          blocks := [{ params := [.i64], ops := [.load .W64 false true 0], term := .ret [0] }] }
        ab (fun _ => emp) 0 [.i64 (base + BitVec.ofNat 64 off)] := by
  iStart as hsub
  wp_steps
  wp_ret

private theorem test_symbolic_stack_tail_call (onExit : ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (extraStack : Nat) (target : BitVec 64) (x : BitVec 64) :
    let cfg : CallCfg := {
      symAddr := fun _ => target
      symSig? := fun _ => some (1, 1)
      maxCalleeStack := 64 + extraStack
      retCount := 1
    }
    let spec : CallSpec := CallSpec.fn1 (stackNeed := extraStack) (flavor := .sysv) (fun _ => emp) (fun _ _ => emp)
    FnSpecAt onExit target spec ⊢
      wpBlock onExit cfg
        { entry := 0, params := [.i64], retTys := [.i64], allocas := [],
          blocks := [{ params := [.i64], ops := [], term := .tailCall 0 [0] }] }
        ab (fun _ => emp) 0 [.i64 x] := by
  intro cfg spec
  iStart as #hfn
  wp_steps
  wp_tail_call spec
  dsimp only [spec, CallSpec.fn1]
  iFrame
  iIntros _ _
  iModIntro
  iPureIntro

/-- Wave 3.2: `wp_branch hbr` reduces `envGetList` on target block args, and `v2_start` unfolds
    `@[reducible]` `CallSpec`s + strips trailing `∗ emp` on 0-alloca functions. -/
private abbrev idSpec : CallSpec :=
  CallSpec.fn1 (pre := fun _ => emp) (post := fun a r => ⌜r = a⌝)

private theorem test_v2_start_unfolds_abbrev_and_branch_reduces (onExit : ProcessOutcome → Prop)
    (cfg : CallCfg) :
    FnV2Ok onExit cfg emp
      { entry := 0, params := [.i64], retTys := [.i64], allocas := [],
        blocks := [
          { params := [.i64], ops := [], term := .condBr (.eqZero64 0) 1 [0] 2 [0] },
          { params := [.i64], ops := [], term := .ret [0] },
          { params := [.i64], ops := [], term := .ret [0] }
        ] }
      idSpec := by
  v2_start
  wp_steps
  wp_branch hbr
  · wp_steps; wp_ret
  · wp_steps; wp_ret

/-- Direct tail-call stack relaxation: `wp_tail_call` uses `cfg.maxTailStack` (`frameSize + maxCalleeStack`)
    so a frame-allocating caller can tail-call a callee requiring up to `maxTailStack` bytes. -/
private theorem test_wp_tail_call_uses_maxTailStack (onExit : ProcessOutcome → Prop)
    (target x : BitVec 64) (ab : AllocaId → BitVec 64) (frameSize extraStack : Nat) :
    let cfg : CallCfg := {
      symAddr := fun _ => target
      symSig? := fun _ => some (1, 1)
      maxCalleeStack := extraStack
      maxTailStack := frameSize + extraStack
      retCount := 1
    }
    let spec : CallSpec := CallSpec.fn1 (stackNeed := frameSize + extraStack) (flavor := .sysv)
      (fun _ => emp) (fun _ _ => emp)
    FnSpecAt onExit target spec ⊢
      wpBlock onExit cfg
        { entry := 0, params := [.i64], retTys := [.i64], allocas := [],
          blocks := [{ params := [.i64], ops := [], term := .tailCall 0 [0] }] }
        ab (fun _ => emp) 0 [.i64 x] := by
  intro cfg spec
  iStart as #hfn
  wp_steps
  wp_tail_call spec
  dsimp only [spec, CallSpec.fn1]
  iFrame
  iIntros _ _
  iModIntro
  iPureIntro

-- Negative test: `wp_tail_call` rejects a callee exceeding `cfg.maxTailStack`.
/--
error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  b ≥ 0
  a ≥ 0
where
 a := ↑frameSize
 b := ↑extraStack
-/
#guard_msgs in
private theorem test_wp_tail_call_rejects_over_maxTailStack (onExit : ProcessOutcome → Prop)
    (target x : BitVec 64) (ab : AllocaId → BitVec 64) (frameSize extraStack : Nat) :
    let cfg : CallCfg := {
      symAddr := fun _ => target
      symSig? := fun _ => some (1, 1)
      maxCalleeStack := extraStack
      maxTailStack := frameSize + extraStack
      retCount := 1
    }
    let spec : CallSpec := CallSpec.fn1 (stackNeed := frameSize + extraStack + 1) (flavor := .sysv)
      (fun _ => emp) (fun _ _ => emp)
    FnSpecAt onExit target spec ⊢
      wpBlock onExit cfg
        { entry := 0, params := [.i64], retTys := [.i64], allocas := [],
          blocks := [{ params := [.i64], ops := [], term := .tailCall 0 [0] }] }
        ab (fun _ => emp) 0 [.i64 x] := by
  intro cfg spec
  iStart as #hfn
  wp_steps
  wp_tail_call spec
  · omega
  · dsimp only [spec, CallSpec.fn1]
    iFrame
    iIntros _ _
    iModIntro
    iPureIntro

/-- Regression: direct instantiation of `FnV2Ok` produces concrete `AtomSep.Entails` (`⊢`) and
    `AtomSep.sepConj` (`∗`) so `rw [emp_sepConj, sepConj_emp]` and `wpBlock_sound` work directly. -/
private theorem test_fnV2Ok_direct_instantiation_rw (onExit : ProcessOutcome → Prop) (cfg : CallCfg)
    (ab : AllocaId → BitVec 64) (x : BitVec 64)
    (hok : FnV2Ok onExit cfg emp
      { entry := 0, params := [.i64], retTys := [.i64], allocas := [],
        blocks := [{ params := [.i64], ops := [], term := .ret [0] }] }
      idSpec) :
    emp ⊢
      wpBlock onExit cfg
        { entry := 0, params := [.i64], retTys := [.i64], allocas := [],
          blocks := [{ params := [.i64], ops := [], term := .ret [0] }] }
        ab
        (fun rv => idSpec.post (abiValsOfVals [.i64 x]) (abiValsOfVals rv) ∗ emp)
        0 [.i64 x]
        (fun rv => idSpec.post (abiValsOfVals [.i64 x]) (abiValsOfVals rv)) := by
  have hwp := hok ab [.i64 x] (fun _ _ h => by cases h) ⟨trivial, trivial⟩
  dsimp only [VDec.IR.allocasUninit] at hwp
  rw [emp_sepConj, sepConj_emp] at hwp
  have _ := wpBlock_sound hwp
  exact hwp

/-- Regression: `v2_start` + `iCombine` + `iDestruct` + `iExact` on `ptsTo` slices. -/
private theorem test_v2_start_icombine_idestruct_iexact (onExit : ProcessOutcome → Prop)
    (cfg : CallCfg) (b1 b2 : BitVec 8) :
    FnV2Ok onExit cfg emp
      { entry := 0, params := [.i64], retTys := [.i64], allocas := [],
        blocks := [{ params := [.i64], ops := [], term := .ret [0] }] }
      (CallSpec.fn1
        (pre := fun p => ptsTo p .full [b1] ∗ ptsTo (p + 1#64) .full [b2])
        (post := fun p r => ptsTo p .full [b1, b2] ∗ ⌜r = p⌝)) := by
  v2_start
  wp_steps
  wp_ret_raw
  iSplitR []
  · iCombine H H1 as h12
    have hmerge : (ptsTo a0 .full [b1] ∗ ptsTo (a0 + 1#64) .full [b2]) ⊢
        ptsTo a0 .full [b1, b2] :=
      Entails.of_eq (ptsTo_append (addr := a0) (dq := .full) (bs1 := [b1]) (bs2 := [b2]) (by simp)).symm
    iDestruct (hmerge) as hfull
    iSplitL [hfull]
    · iExact hfull
    · iPureIntro; trivial
  · iPureIntro

/-! ## 7. FP/SIMD `v0..v7` Callee Calls & Returns (End-to-End Decompiled Atoms) -/

/-- Realistic `fn_x1_v1` wrapper calling a `fn_x1_v1` callee (`bl callee_x1_v1`). -/
private def fpWrapAtom : CodeAtom := {
  id := ⟨"test", 30⟩
  debugName := "fp_wrap_x1_v1"
  align := 4
  bytes :=
    leBytes32 0xa9bf7bfd#32 ++ -- stp x29, x30, [sp, #-16]!
    leBytes32 0x94000000#32 ++ -- bl callee_x1_v1
    leBytes32 0xa8c17bfd#32 ++ -- ldp x29, x30, [sp], #16
    leBytes32 0xd65f03c0#32    -- ret
  relocs := [{ offset := 4, kind := .call26, target := .sym "callee_x1_v1" false, addend := 0 }]
}

private def fpWrapCfg : FnMachCFG := {
  entry := 0
  symSigs := [(.sym "callee_x1_v1" false, 1, 1)]
  symSimdSigs := [(0, 1, 0)]
  blocks := [{
    startOff := 0
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (BitVec.ofInt 64 (-16))) },
      { inst := .bl 0#64, reloc := .call26 0 (.sym "callee_x1_v1" false) 1 1 0#8 0 1 0 },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 16#64) }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def fpWrapHints : FnHints := {
  layout := { frameSize := 16, maxCalleeStack := 32, regions := [.slot 0 0 8, .slot 1 8 8] }
  blockIns := [{ spOff := 0, symLocs := allCalleeSymLocs,
                 ssaLocs := [(.gpr 0#5, .i64), (.vreg 0#5, .v128)] }]
  retRegs := [(.gpr 0#5, .i64)]
}

private def fpWrapIR : IRFn := {
  name := ""
  entry := 0
  params := [.i64, .v128]
  retTys := [.i64]
  allocas := []
  blocks := [{
    params := [.i64, .v128]
    ops := [.call 0 [1, 0] 1 0]
    term := .ret [0]
  }]
}

private theorem fpWrap_decompiled :
    checkFnDecompiled fpWrapAtom fpWrapCfg fpWrapHints fpWrapIR .sysv = true := by
  decide +kernel

private def fpCalleeSpec : CallSpec :=
  .fn_x1_v1 (stackNeed := 32)
    (pre := fun p _v => ptsTo p .full (leBytes64 0#64))
    (post := fun p v r => ⌜r = v.truncate 64⌝ ∗ ptsTo p .full (leBytes64 r))

private def fpWrapSpec : CallSpec :=
  .fn_x1_v1 (stackNeed := 48)
    (pre := fun p _v => ptsTo p .full (leBytes64 0#64))
    (post := fun p v r => ⌜r = v.truncate 64⌝ ∗ ptsTo p .full (leBytes64 r))

private theorem fpWrap_v2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} :
    AbiCallOk onExit (pl.atomAddr fpWrapAtom.id)
      (CodeAtomLoaded fpWrapAtom pl ∗ AtomVeneersLoaded fpWrapAtom pl ∗
        FnSpecAt onExit (pl.symAddr "callee_x1_v1") fpCalleeSpec)
      fpWrapSpec.toAbiSpec := by
  refine liftFn_abiCallOk_decompiled fpWrapAtom fpWrapCfg fpWrapHints fpWrapIR fpWrapSpec
    (sepConj_elim_left _ _)
    (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
    fpWrap_decompiled ?_
    (hchkSpec := by dsimp only [fpWrapSpec, CallSpec.fn_x1_v1]; decide)
  dsimp only [fpWrapSpec]
  v2_start as [[#hcode [#hven #hcallee]] hbuf]
  wp_steps
  wp_call fpCalleeSpec
  dsimp only [fpCalleeSpec, CallSpec.fn_x1_v1, CallSpec.a64, CallSpec.a128, CallSpec.listGetD,
    AbiVal.as64, AbiVal.as128]
  iFrame!
  iIntros r0 hpost
  wp_steps
  wp_ret

/-- End-to-end FP/SIMD wrapper taking `(x0, v0)` and returning `v0` (`fn_x1_v1_ret_v1`). -/
private def fpRetVAtom : CodeAtom := {
  id := ⟨"test", 31⟩
  debugName := "fp_ret_v0"
  align := 4
  bytes :=
    leBytes32 0xa9bf7bfd#32 ++ -- stp x29, x30, [sp, #-16]!
    leBytes32 0x94000000#32 ++ -- bl callee_ret_v0
    leBytes32 0xa8c17bfd#32 ++ -- ldp x29, x30, [sp], #16
    leBytes32 0xd65f03c0#32    -- ret
  relocs := [{ offset := 4, kind := .call26, target := .sym "callee_ret_v0" false, addend := 0 }]
}

private def fpRetVCfg : FnMachCFG := {
  entry := 0
  symSigs := [(.sym "callee_ret_v0" false, 1, 0)]
  symSimdSigs := [(0, 1, 1)]
  blocks := [{
    startOff := 0
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (BitVec.ofInt 64 (-16))) },
      { inst := .bl 0#64, reloc := .call26 0 (.sym "callee_ret_v0" false) 1 0 0#8 0 1 1 },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 16#64) }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def fpRetVHints : FnHints := {
  layout := { frameSize := 16, maxCalleeStack := 16, regions := [.slot 0 0 8, .slot 1 8 8] }
  blockIns := [{ spOff := 0, symLocs := allCalleeSymLocs,
                 ssaLocs := [(.gpr 0#5, .i64), (.vreg 0#5, .v128)] }]
  retRegs := []
  retVRegs := [0#5]
}

private def fpRetVIR : IRFn := {
  name := ""
  entry := 0
  params := [.i64, .v128]
  retTys := [.v128]
  allocas := []
  blocks := [{
    params := [.i64, .v128]
    ops := [.call 0 [1, 0] 0 1]
    term := .ret [0]
  }]
}

private theorem fpRetV_decompiled :
    checkFnDecompiled fpRetVAtom fpRetVCfg fpRetVHints fpRetVIR .sysv = true := by
  decide +kernel

@[reducible] private def fpRetVCalleeSpec : CallSpec :=
  .fn_x1_v1_ret_v1 (stackNeed := 16)
    (pre := fun _x _v => emp)
    (post := fun x v r => ⌜r = v ^^^ x.zeroExtend 128⌝)

private def fpRetVWrapSpec : CallSpec :=
  .fn_x1_v1_ret_v1 (stackNeed := 32)
    (pre := fun _x _v => emp)
    (post := fun x v r => ⌜r = v ^^^ x.zeroExtend 128⌝)

private theorem fpRetV_v2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} :
    (CodeAtomLoaded fpRetVAtom pl ∗ AtomVeneersLoaded fpRetVAtom pl ∗
      FnSpecAt onExit (pl.symAddr "callee_ret_v0") fpRetVCalleeSpec) ⊢
      FnSpecAt onExit (pl.atomAddr fpRetVAtom.id) fpRetVWrapSpec := by
  refine liftFn_sound_decompiled fpRetVAtom fpRetVCfg fpRetVHints fpRetVIR fpRetVWrapSpec
    (sepConj_elim_left _ _)
    (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
    fpRetV_decompiled ?_
    (hchkSpec := by dsimp only [fpRetVWrapSpec, CallSpec.fn_x1_v1_ret_v1]; decide)
  dsimp only [fpRetVWrapSpec]
  v2_start as [#hcode [#hven #hcallee]]
  wp_steps
  wp_call fpRetVCalleeSpec
  wp_steps
  wp_ret

/-! ## 8. Stepping All 8 Newly Covered Memory Operations (`wp_step` / `wp_steps`) -/

private theorem test_mem_storeD_uninit_and_full (onExit : ProcessOutcome → Prop) (cfg : CallCfg)
    (ab : AllocaId → BitVec 64) (addr : BitVec 64) (v1 v2 : BitVec 128) :
    ptsToUninit addr 16 ⊢
      wpBlock onExit cfg
        { entry := 0, params := [.i64, .v128, .v128], retTys := [.v128], allocas := [],
          blocks := [{
            params := [.i64, .v128, .v128]
            -- env = [v2, v1, addr]
            ops := [
              .storeD 2 1,  -- carves 8 bytes from ptsToUninit addr 16, stores v1.truncate 64
              .storeD 2 0,  -- overwrites full 8 bytes with v2.truncate 64
              .loadD 2      -- loads back v2.truncate 64 zero-extended
            ]
            term := .ret [0]
          }] }
        ab
        (fun rv => ⌜rv = [.v128 ((v2.truncate 64).zeroExtend 128)]⌝ ∗
          ptsTo addr .full (leBytes64 (v2.truncate 64)) ∗ ptsToUninit (addr + 8#64) 8)
        0 [.i64 addr, .v128 v1, .v128 v2] := by
  iStart as hu
  wp_steps
  wp_ret

private theorem test_mem_loadVecN_storeVecN (onExit : ProcessOutcome → Prop) (cfg : CallCfg)
    (ab : AllocaId → BitVec 64) (src dst : BitVec 64) (bs : List (BitVec 8))
    (hbs : bs.length = 32) :
    (ptsTo src .discarded bs ∗ ptsToUninit dst 32) ⊢
      wpBlock onExit cfg
        { entry := 0, params := [.i64, .i64], retTys := [], allocas := [],
          blocks := [{
            params := [.i64, .i64]
            -- env = [dst, src]
            ops := [
              .loadVecN true 2 1,     -- pushes v1, v0 -> env = [v1, v0, dst, src]
              .storeVecN true 2 [1, 0], -- writes [v0, v1] into ptsToUninit dst 32
              .storeVecN true 2 [0, 1]  -- overwrites full 32 bytes at dst with [v1, v0]
            ]
            term := .ret []
          }] }
        ab
        (fun rv => ⌜rv = []⌝ ∗
          ptsTo dst .full
            (leBytes128 (Arm64.word128OfBytesLE bs 16) ++ leBytes128 (Arm64.word128OfBytesLE bs 0)))
        0 [.i64 src, .i64 dst] := by
  iStart as [#hsrc hdst]
  wp_steps
  wp_ret

private theorem test_mem_atomics_load_store_rmw_cas (onExit : ProcessOutcome → Prop) (cfg : CallCfg)
    (ab : AllocaId → BitVec 64) (addr : BitVec 64) (halign : (addr &&& 7#64) = 0#64)
    (x y : BitVec 64) :
    ptsToUninit addr 8 ⊢
      wpBlock onExit cfg
        { entry := 0, params := [.i64, .i64, .i64], retTys := [.i64], allocas := [],
          blocks := [{
            params := [.i64, .i64, .i64]
            -- env = [y, x, addr]
            ops := [
              .storeAtomic .X64 2 1,          -- uninit -> full (leBytes64 x)
              .storeAtomic .X64 2 0,          -- full -> full (leBytes64 y)
              .loadAtomic .X64 true 2,        -- env[0] = y
              .atomicRmw .ADD .X64 true 3 2,  -- env[0] = y, mem := y + x
              .cas .X64 true 4 1 3            -- cmp y vs y+x, env[0] = y + x
            ]
            term := .ret [0]
          }] }
        ab
        (fun rv => ⌜rv = [.i64 (y + x)]⌝ ∗
          ptsTo addr .full (if (y + x == y) then leBytes64 x else leBytes64 (y + x)))
        0 [.i64 addr, .i64 x, .i64 y] := by
  iStart as hmem
  wp_steps
  wp_ret_raw
  iSplit
  · simp [Arm64.evalAtomicOp]
  · simp [Arm64.evalAtomicOp]
    iFrame [hmem]

private theorem test_mem_stxr (onExit : ProcessOutcome → Prop) (cfg : CallCfg)
    (ab : AllocaId → BitVec 64) (addr : BitVec 64) (halign : (addr &&& 7#64) = 0#64)
    (oldVal newVal : BitVec 64) (fuel : Nat) :
    (ptsTo addr .full (leBytes64 oldVal) ∗ exclFuel fuel) ⊢
      wpBlock onExit cfg
        { entry := 0, params := [.i64, .i64], retTys := [.i32], allocas := [],
          blocks := [{
            params := [.i64, .i64]
            -- env = [newVal, addr]
            ops := [.stxr .X64 1 0]
            term := .ret [0]
          }] }
        ab
        (fun rv =>
          (⌜rv = [.i32 0#32]⌝ ∗ ptsTo addr .full (leBytes64 newVal) ∗ exclFuel fuel) ∨ₛ
          (⌜rv = [.i32 1#32] ∧ 0 < fuel⌝ ∗ ptsTo addr .full (leBytes64 oldVal) ∗ exclFuel (fuel - 1)))
        0 [.i64 addr, .i64 newVal] := by
  iStart as [hmem hfuel]
  wp_step
  wp_step
  · wp_steps
    wp_ret_raw
    iLeft
    iFrame!
  · intro hpos
    wp_steps
    wp_ret_raw
    iRight
    iFrame!

/-! ## 9. `wp_loop` Inside IPM Mode & `v2_start as [...]` -/

private theorem test_wp_loop_in_ipm (onExit : ProcessOutcome → Prop) (cfg : CallCfg)
    (ab : AllocaId → BitVec 64) (n : BitVec 64) (p : BitVec 64) (v : BitVec 64) :
    ptsTo p .full (leBytes64 v) ⊢
      wpBlock onExit cfg countLoopIR ab
        (fun rv => ⌜rv = [.i64 n]⌝ ∗ ptsTo p .full (leBytes64 v))
        0 [.i64 n] := by
  let Inv : Nat → BlockId → List Val → SepProp := fun k bid args =>
    if bid = 1 then
      ptsTo p .full (leBytes64 v) ∗
      ∃ₛ i : BitVec 64,
        ⌜args = [.i64 n, .i64 i] ∧ k = n.toNat - i.toNat ∧ i.toNat ≤ n.toNat⌝
    else ⌜False⌝
  iStart as hcell
  wp_steps
  wp_jump
  wp_loop Nat.lt Nat.lt_wfRel.wf Inv with n.toNat
  · intro k bid bargs ih
    iStart
    dsimp only [Inv]
    split
    · rename_i hbid
      subst hbid
      iDestruct H as [hcell' ⟨%i, %hi⟩]
      rcases hi with ⟨hargs, hk, hle⟩
      subst hargs
      wp_steps
      wp_branch hbr
      · have hiEq : i = n := by
          have hzero : n - i = 0#64 := by simpa [beq_iff_eq] using hbr
          bv_omega
        subst hiEq
        wp_steps
        wp_ret
      · have hne' : i ≠ n := by
          intro h; subst h; simp at hbr
        have hlt : i.toNat < n.toNat := by
          have : i.toNat ≠ n.toNat := fun h => hne' (BitVec.eq_of_toNat_eq h)
          omega
        have h1 : (i + 1#64).toNat = i.toNat + 1 := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]
          have : n.toNat < 2 ^ 64 := n.isLt
          simp [Nat.mod_eq_of_lt (by omega : i.toNat + 1 < 2 ^ 64)]
        have hdec : n.toNat - (i + 1#64).toNat < k := by omega
        wp_steps
        wp_jump
        iApply (ih (n.toNat - (i + 1#64).toNat) hdec 1 [.i64 n, .i64 (i + 1#64)])
        simp only [Inv, ↓reduceIte]
        iFrame
        iExists (i + 1#64)
        iPureIntro
        exact ⟨rfl, rfl, by omega⟩
    · iDestruct H as %hf
      cases hf
  · simp only [Inv, ↓reduceIte]
    iFrame
    iExists 0#64
    iPureIntro
    exact ⟨rfl, by simp, Nat.zero_le _⟩

private theorem test_v2_start_custom_names (onExit : ProcessOutcome → Prop) (cfg : CallCfg)
    (P : BitVec 64 → SepProp) :
    FnV2Ok onExit cfg emp
      { entry := 0, params := [.i64, .i64], retTys := [.i64], allocas := [],
        blocks := [{ params := [.i64, .i64], ops := [.pure .add64 [1, 0]], term := .ret [0] }] }
      (.fn2
        (pre := fun x y => P x ∗ P y)
        (post := fun x y r => ⌜r = x + y⌝ ∗ P x ∗ P y)) := by
  v2_start as [hx hy]
  wp_steps
  wp_ret_raw
  iFrame [hx hy]
  iPureIntro
  trivial

/-! ## 10. Soundness Bridge Wrappers (`_deadBlocks`, `_withMaxCalleeStack`, `_got`) -/

private def deadBlkAtom : CodeAtom := {
  id := ⟨"test", 32⟩
  debugName := "dead_block_fn"
  align := 4
  bytes :=
    leBytes32 0xb4000040#32 ++ -- cbz x0, +8 (block 2)
    leBytes32 0xd65f03c0#32 ++ -- ret
    leBytes32 0xd4200000#32    -- brk #0 (dead block 2)
  relocs := []
}

private def deadBlkCfg : FnMachCFG := {
  entry := 0
  blocks := [
    { startOff := 0, insts := [], term := some { inst := .cbz .W64 false (.gpr 0#5) 8#64 } },
    { startOff := 4, insts := [], term := some { inst := .ret (.gpr 30#5) } },
    { startOff := 8, insts := [], term := none, isUnreachable := true }
  ]
}

private def deadBlkHints : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
  blockIns := [
    { spOff := 0, symLocs := allCalleeSymLocs, ssaLocs := [(.gpr 0#5, .i64)] },
    { spOff := 0, symLocs := allCalleeSymLocs, ssaLocs := [(.gpr 0#5, .i64)] },
    { spOff := 0, symLocs := allCalleeSymLocs, ssaLocs := [(.gpr 0#5, .i64)] }
  ]
  retRegs := [(.gpr 0#5, .i64)]
}

private def deadBlkIR : IRFn := {
  name := ""
  entry := 0
  params := [.i64]
  retTys := [.i64]
  allocas := []
  blocks := [
    { params := [.i64], ops := [], term := .condBr (.eqZero64 0) 2 [0] 1 [0] },
    { params := [.i64], ops := [], term := .ret [0] },
    { params := [.i64], ops := [], term := .unreachable }
  ]
}

private theorem deadBlk_decompiled :
    checkFnDecompiled deadBlkAtom deadBlkCfg deadBlkHints deadBlkIR .sysv = true := by
  decide +kernel

private def deadBlkSpec : CallSpec :=
  .fn1 (pre := fun x => ⌜x ≠ 0#64⌝) (post := fun x r => ⌜r = x⌝)

private theorem test_deadBlocks_wrapper {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} :
    AbiCallOk onExit (pl.atomAddr deadBlkAtom.id)
      (CodeAtomLoaded deadBlkAtom pl ∗ AtomVeneersLoaded deadBlkAtom pl)
      deadBlkSpec.toAbiSpec := by
  refine liftFn_abiCallOk_decompiled_deadBlocks deadBlkAtom deadBlkCfg deadBlkHints deadBlkIR
    deadBlkSpec [2]
    (sepConj_elim_left _ _) (sepConj_elim_right _ _) deadBlk_decompiled ?_
    (hchkSpec := by dsimp only [deadBlkSpec, CallSpec.fn1]; decide)
  dsimp only [deadBlkSpec]
  v2_start as [[#hc #hv] %hne]
  wp_steps
  wp_branch hbr
  · wp_steps
    wp_unreachable
    exact hne (by simpa [beq_iff_eq] using hbr)
  · wp_steps
    wp_ret

private def symStackSpec (extraStack : Nat) : CallSpec :=
  .fn1 (stackNeed := 0 + extraStack) (pre := fun x => ⌜x ≠ 0#64⌝) (post := fun x r => ⌜r = x⌝)

private theorem test_withMaxCalleeStack_wrapper {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (extraStack : Nat) :
    AbiCallOk onExit (pl.atomAddr deadBlkAtom.id)
      (CodeAtomLoaded deadBlkAtom pl ∗ AtomVeneersLoaded deadBlkAtom pl)
      (symStackSpec extraStack).toAbiSpec := by
  refine liftFn_abiCallOk_decompiled_withMaxCalleeStack deadBlkAtom deadBlkCfg deadBlkHints deadBlkIR
    (symStackSpec extraStack) extraStack
    (sepConj_elim_left _ _) (sepConj_elim_right _ _) deadBlk_decompiled ?_
    (hstack := by dsimp only [symStackSpec, CallSpec.fn1, CallSig.c, deadBlkHints])
    (hchkShape := by dsimp only [symStackSpec, CallSpec.fn1, CallSig.c]; decide)
  dsimp only [symStackSpec]
  v2_start as [[#hc #hv] %hne]
  wp_steps
  wp_branch hbr
  · wp_steps
    wp_unreachable
    exact hne (by simpa [beq_iff_eq] using hbr)
  · wp_steps
    wp_ret

private def gotAtom : CodeAtom := {
  id := ⟨"test", 33⟩
  debugName := "got_addr_fn"
  align := 4
  bytes :=
    leBytes32 0x90000000#32 ++ -- adrp x0, #0 (.adrGotPage)
    leBytes32 0xf9400000#32 ++ -- ldr x0, [x0, #0] (.ld64GotLo12)
    leBytes32 0xd65f03c0#32    -- ret
  relocs := [
    { offset := 0, kind := .adrGotPage, target := .sym "g_sym" false, addend := 0 },
    { offset := 4, kind := .ld64GotLo12Nc, target := .sym "g_sym" false, addend := 0 }
  ]
}

private def gotCfg : FnMachCFG := {
  entry := 0
  symSigs := [(.sym "g_sym" false, 0, 0)]
  blocks := [{
    startOff := 0
    insts := [
      { inst := .adr true (.gpr 0#5) 0#64, reloc := .gotPair 0 (.sym "g_sym" false) (.gpr 0#5) }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def gotHints : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
  blockIns := [{ spOff := 0, symLocs := allCalleeSymLocs, ssaLocs := [] }]
  retRegs := [(.gpr 0#5, .i64)]
}

private def gotIR : IRFn := {
  name := ""
  entry := 0
  params := []
  retTys := [.i64]
  allocas := []
  blocks := [{
    params := []
    ops := [.pure (.symAddr 0 0) []]
    term := .ret [0]
  }]
}

private theorem got_decompiled :
    checkFnDecompiledGot gotAtom gotCfg gotHints gotIR .sysv = true := by
  decide +kernel

private def gotSpec (pl : LinkPlacement) : CallSpec :=
  .fn0 (pre := emp) (post := fun r => ⌜r = pl.symAddr "g_sym"⌝)

private theorem test_got_wrapper {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} :
    AbiCallOk onExit (pl.atomAddr gotAtom.id)
      (CodeAtomLoaded gotAtom pl ∗ AtomVeneersLoaded gotAtom pl ∗ GotSlotsLoaded gotCfg.gotTargets pl)
      (gotSpec pl).toAbiSpec := by
  refine liftFn_abiCallOk_decompiled_got gotAtom gotCfg gotHints gotIR (gotSpec pl)
    (sepConj_elim_left _ _)
    (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
    (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _))
    got_decompiled ?_
    (hchkSpec := by dsimp only [gotSpec, CallSpec.fn0]; decide)
  dsimp only [gotSpec]
  v2_start as [#hc [#hv #hg]]
  wp_steps
  wp_ret

/-! ## 11. `CallSpec.ofAbiSpec` / `fnSpecAt_of_abiCallOk_c` Inside V2 `wp_call` & `sym_open_inv` Interop -/

private def v1AddOneAbi : AbiSpec := {
  stackNeed := 16
  pre  := fun rb => ⌜rb.x0 < 100#64⌝
  post := fun rb rb' => ⌜rb'.x0 = rb.x0 + 1#64⌝
}

private theorem test_ofAbiSpec_in_wp_call {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] (calleeAddr : BitVec 64)
    (hV1 : AbiCallOk onExit calleeAddr ctx v1AddOneAbi .sysv)
    (ab : AllocaId → BitVec 64) (x : BitVec 64) (hx : x < 100#64) :
    ctx ⊢ wpBlock onExit
      { symAddr := fun _ => calleeAddr
        symSig? := fun _ => some (1, 1)
        maxCalleeStack := 32
        retCount := 1 }
      { entry := 0, params := [.i64], retTys := [.i64], allocas := [],
        blocks := [{ params := [.i64], ops := [.call 0 [0] 1], term := .ret [0] }] }
      ab (fun rv => ⌜rv = [.i64 (x + 1#64)]⌝) 0 [.i64 x] := by
  have hFn : ctx ⊢ FnSpecAt onExit calleeAddr
      (CallSpec.ofAbiSpec (.c 1 1 v1AddOneAbi.stackNeed .sysv) v1AddOneAbi) :=
    fnSpecAt_of_abiCallOk_c 1 1 hV1
  iStart as #hctx
  iDestruct (hFn) with [#hctx] as #hcallee
  wp_steps
  wp_call (CallSpec.ofAbiSpec (.c 1 1 v1AddOneAbi.stackNeed .sysv) v1AddOneAbi)
  dsimp only [v1AddOneAbi]
  iSplit
  · exact hx
  · iIntros r0 %hret
    subst hret
    wp_steps
    wp_ret

private def symOpenCallSpec : CallSpec :=
  .fn2 (stackNeed := 0)
    (pre := fun x y => ⌜x < 100#64 ∧ y < 100#64⌝)
    (post := fun x y r => ⌜r = x + y⌝)

private theorem test_sym_open_inv_on_callSpec_toAbiSpec {onExit : ProcessOutcome → Prop}
    (entry : BitVec 64)
    (hbody : ∀ (rb0 : MachineRegs),
      rb0.sp.toNat % 16 = 0 →
      rb0.x0 < 100#64 →
      rb0.x1 < 100#64 →
      Reaches onExit entry (regsOwn rb0 ∗ StackBelow rb0.sp 0)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreservedFor .sysv rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp 0 ∗ ⌜rb'.x0 = rb0.x0 + rb0.x1⌝)) :
    AbiCallOk onExit entry emp symOpenCallSpec.toAbiSpec .sysv := by
  sym_open_inv as ⟨hx, hy⟩
  exact hbody rb0 hsp hx hy

/-! ## 12. Additional Negative `#guard_msgs` Tests -/

/-- error: wp_step: could not step operation `Op.loadAtomic MemWidth.X64 true 0` (check ownership in context) -/
#guard_msgs in
example (onExit : ProcessOutcome → Prop) (cfg : CallCfg) (ab : AllocaId → BitVec 64)
    (addr : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 8) :
    ptsTo addr .full bs ⊢ wpBlock onExit cfg
      { entry := 0, params := [.i64], retTys := [.i64], allocas := [],
        blocks := [{ params := [.i64], ops := [.loadAtomic .X64 true 0], term := .ret [0] }] }
      ab (fun _ => emp) 0 [.i64 addr] := by
  iStart
  wp_block
  wp_step

/-- error: wp_step: could not step operation `Op.stxr MemWidth.X64 1 0` (check ownership in context) -/
#guard_msgs in
example (onExit : ProcessOutcome → Prop) (cfg : CallCfg) (ab : AllocaId → BitVec 64)
    (addr : BitVec 64) (halign : (addr &&& 7#64) = 0#64) (v : BitVec 64) :
    ptsTo addr .full (leBytes64 v) ⊢ wpBlock onExit cfg
      { entry := 0, params := [.i64, .i64], retTys := [.i32], allocas := [],
        blocks := [{ params := [.i64, .i64], ops := [.stxr .X64 1 0], term := .ret [0] }] }
      ab (fun _ => emp) 0 [.i64 addr, .i64 v] := by
  iStart
  wp_block
  wp_step

private theorem test_wp_branch_iApply_wpBlock_wand (onExit : ProcessOutcome → Prop) (cfg : CallCfg)
    (ab : AllocaId → BitVec 64) (P : SepProp) (x : BitVec 64) :
    let fn : IRFn :=
      { entry := 0, params := [.i64], retTys := [.i64], allocas := [],
        blocks := [
          { params := [.i64], ops := [], term := .condBr (.eqZero64 0) 1 [0] 2 [0] },
          { params := [.i64], ops := [], term := .jump 2 [0] },
          { params := [.i64], ops := [], term := .ret [0] }
        ] }
    (P ∗ (P -∗ VDec.V2.wpBlock onExit cfg fn ab (fun rv => ⌜rv = [.i64 x]⌝) 2 [.i64 x])) ⊢
      VDec.V2.wpBlock onExit cfg fn ab (fun rv => ⌜rv = [.i64 x]⌝) 0 [.i64 x] := by
  intro fn
  iStart as [hP hCont]
  wp_steps
  wp_branch hbr
  · wp_steps
    wp_jump
    iApply hCont
    iExact hP
  · iApply hCont
    iExact hP

private theorem test_iApply_wpBlock_abbrev_vs_wpBlockG (onExit : ProcessOutcome → Prop) (cfg : CallCfg)
    (ab : AllocaId → BitVec 64) (fn : IRFn) (P : SepProp) (post tailPost : List Val → SepProp)
    (bid : BlockId) (args : List Val) :
    (P ∗ (P -∗ VDec.V2.wpBlock onExit cfg fn ab post bid args tailPost)) ⊢
      VDec.V2.wpBlockG VDec.V2.arm64V2Arch onExit cfg fn ab post bid args tailPost := by
  iStart as [hP hCont]
  iApply hCont
  iExact hP

end VDec.Testing.VDecV2Tests
