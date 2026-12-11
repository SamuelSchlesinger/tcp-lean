/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.VDec.Extract.MonadicBridge
import ProofLib.VDec.Extract.Bridge
import ProofLib.VDec.Lift.FnCert
import ProofLib.VDec.High.Fuse
import ProofLib.VDec.IR.Tactics
import ProofLib.Pure.Bytes
import ProofLib.Sep.Tactics

/-!
# VDec Regression Tests (`ProofLib.Testing.VDec.Wave1RetroTests`)

End-to-end and unit regression suite covering:
1. `x8` (`sret`) direct calls (`call26Sret`), tail calls (`jump26Sret`), `sretSyms`,
   `calleeEntryOk_abi_sret` / `calleeEntryOk_abi_sret_atom`, and `abiCall{Pre,Post}Locs_*`.
2. Stack-alloca invariants (`AllocaBaseOk`, `CallerRWDisjointAlloca`, `IRFnOkAlloca`) via
   `liftFnAtom_monadic_sound_ctx_alloca` and `liftFnAtom_abi_sound_alloca` + `irFnOkAlloca_abi2` +
   `IRReaches.alloca_disjoint_ptsTo`.
3. Monadic extractor elaboration patterns (`Term.unreachable` with empty ops, parenthesized 0-param
   non-SCC continuation calls) with zero warnings.
4. Lifter & high-IR regressions: cross-alloca `x29` addressing, `jump26` tail call with non-empty
   allocas (`MProgOk.tailCall_reclaim`), and warning-free high-emitter patterns (`_ro`, single-bind
   `readStateMem16`, multi-exit `match (generalizing := false)`).
5. Ergonomic bridge lemmas & tactics: `abiCallOk_conseq_ctx`, `liftFnAtom_monadic_sound_ctx`,
   7- and 8-arg `liftFnAtom_pure_sound`, 8-arg `calleeEntryOk_abi_atom`, `packArgsAux_1..8`,
   `regsOfArgs_8`, `evalPureOnlyOps` / `wpOps_pureOnly_all`, `writeSlice_length_of_le`,
   byte/Q/32-bit WP lemmas, `ir_conseq`, `vdec_step_bind`, `mprog_step`, `vdec_fuse`,
   `vdec_bv_solve_fast` on 2-variable `.BFM`, and unambiguous `open VDec.IR VDec.High`.
-/

namespace VDec.Testing.Retro

open Arm64 Arm64.Process Arm64.Obj AtomSep AtomSep.ObjLink
open VDec.IR VDec.Lift VDec.Extract

private abbrev leBytes32 (w : BitVec 32) : List (BitVec 8) :=
  [w.truncate 8, (w >>> 8).truncate 8, (w >>> 16).truncate 8, (w >>> 24).truncate 8]

private def calleeSavedSymLocs : List (Loc × SymVal) :=
  [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20),
   (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22),
   (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24),
   (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26),
   (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28),
   (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)]

/-! ## 1. `x8` (`sret`) Direct Calls, Tail Calls, and Location Projections -/

section SretTests

private def sretWriteSpec : AbiSpec := {
  stackNeed := 16
  pre := fun rb => ptsToUninit rb.x8 8
  post := fun rb _ => ptsToU64 rb.x8 .full rb.x0
}

private def sretWrapperSpec (need : Nat) : AbiSpec := {
  stackNeed := need
  pre := fun rb => ptsToUninit rb.x0 8
  post := fun rb _ => ptsToU64 rb.x0 .full rb.x1
}

private def sretDirectAtom : CodeAtom := {
  id := { unit := "retro", idx := 1 }, debugName := ".text.sret_direct_caller"
  bytes :=
    leBytes32 0xa9bf7bfd#32 ++ leBytes32 0xaa0003e8#32 ++ leBytes32 0xaa0103e0#32 ++
    leBytes32 0x94000000#32 ++ leBytes32 0xa8c17bfd#32 ++ leBytes32 0xd65f03c0#32
  relocs := [{ offset := 12, kind := .call26, target := .sym "sret_callee" false, addend := 0 }]
}

private def sretDirectCFG : FnMachCFG := {
  entry := 0, symSigs := [(.sym "sret_callee" false, 1, 0)], sretSyms := [0]
  blocks := [{
    startOff := 0
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (BitVec.ofInt 64 (-16))) },
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) .xzr (.gpr 0#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 1#5) .LSL 0 },
      { inst := .bl 0#64, reloc := .call26Sret 0 (.sym "sret_callee" false) 1 0 },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 16#64) }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def sretDirectHints : FnHints := {
  layout := { frameSize := 16, maxCalleeStack := 32, regions := [.slot 0 0 8, .slot 1 8 8] }
  blockIns := [{ spOff := 0, symLocs := calleeSavedSymLocs, ssaLocs := abiEntryLocs 2 }]
  retRegs := abiRetRegs 0
}

private def sretDirectIR : IRFn := {
  name := "", entry := 0, params := [.i64, .i64], retTys := [], allocas := []
  blocks := [{
    params := [.i64, .i64]
    ops := [.pure (.const64 0#64) [], .pure .or64 [0, 2],
            .pure (.const64 0#64) [], .pure .or64 [0, 3],
            .call 0 [2, 0] 0]
    term := .ret []
  }]
}

private theorem sretDirect_decompiled :
    checkFnDecompiled sretDirectAtom sretDirectCFG sretDirectHints sretDirectIR = true := by
  decide +kernel

private theorem sretDirect_abi_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded sretDirectAtom pl)
    (hnoVen : ∀ r ∈ sretDirectAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = .sym "sret_callee" false → pl.veneerAt sretDirectAtom.id r.offset = none)
    (hcallee : AbiCallOk onExit (pl.symAddr "sret_callee") ctx sretWriteSpec) :
    AbiCallOk onExit (pl.atomAddr sretDirectAtom.id) ctx (sretWrapperSpec 48) := by
  let callees : CalleeEnv :=
    calleeEnvOfList pl sretDirectCFG.symSigs [fun s => s = abiCallSpecSret 1 0 sretWriteSpec]
  have hcallees : CalleeAbiEnv onExit sretDirectAtom pl ctx 32 sretDirectCFG.symSigs
      callees sretDirectCFG.sretSyms :=
    calleeAbiEnv_1 (calleeEntryOk_abi_sret rfl hnoVen (fun _ hs =>
      ⟨sretWriteSpec, hs, {}, by decide, hcallee⟩))
  refine liftFnAtom_abi_sound sretDirectAtom sretDirectCFG sretDirectHints sretDirectIR
    callees (sretWrapperSpec 48) 2 0 hctx sretDirect_decompiled (by decide) rfl rfl rfl rfl
    {} hcallees ?_
  refine irFnOk_abi2 fun ab a0 a1 => ?_
  apply IRReaches.step_block rfl
  · refine wpOps_pure_intro (wpOps_pure_intro (wpOps_pure_intro (wpOps_pure_intro ?_)))
    refine wpOps_call0 (spec := abiCallSpecSret 1 0 sretWriteSpec) (R := emp) rfl ?_ ?_
    · simp only [evalPureOp, envGetList, envGet, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, Val.as64, BitVec.zero_or,
        abiCallSpecSret, abiCallPreSret, packArgsSret_1, sretWriteSpec, sretWrapperSpec,
        sretDirectIR, allocasUninit, Option.elim, sepConj_emp]
      exact Entails.rfl
    · refine wpOps.nil ?_
      simp only [wpTerm, evalPureOp, envGetList, envGet, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.cons_append, Val.as64, BitVec.zero_or,
        abiCallSpecSret, abiCallPostSret, regsOfArgsSret, sretWriteSpec,
        sretWrapperSpec, sretDirectIR, abiCallPost, regsOfArgs, allocasUninit,
        Option.getD, sepConj_emp]
      exact Entails.rfl
  · intro _ _ _ h; exact h

/--
info: '_private.ProofLib.Testing.VDec.Wave1RetroTests.0.VDec.Testing.Retro.sretDirect_abi_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sretDirect_abi_ok

private def sretCalleeAtomId : AtomId := { unit := "retro", idx := 3 }

private def sretTailAtom : CodeAtom := {
  id := { unit := "retro", idx := 2 }, debugName := ".text.sret_tail_caller"
  bytes := leBytes32 0xaa0003e8#32 ++ leBytes32 0xaa0103e0#32 ++ leBytes32 0x14000000#32
  relocs := [{ offset := 8, kind := .jump26, target := .atom sretCalleeAtomId 0, addend := 0 }]
}

private def sretTailCFG : FnMachCFG := {
  entry := 0, symSigs := [(.atom sretCalleeAtomId 0, 1, 0)], sretSyms := [0]
  blocks := [{
    startOff := 0
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) .xzr (.gpr 0#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 1#5) .LSL 0 }
    ]
    term := some { inst := .b 0#64, reloc := .jump26Sret 0 (.atom sretCalleeAtomId 0) 1 }
  }]
}

private def sretTailHints : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 32, regions := [] }
  blockIns := [{ spOff := 0, symLocs := calleeSavedSymLocs, ssaLocs := abiEntryLocs 2 }]
  retRegs := abiRetRegs 0
}

private def sretTailIR : IRFn := {
  name := "", entry := 0, params := [.i64, .i64], retTys := [], allocas := []
  blocks := [{
    params := [.i64, .i64]
    ops := [.pure (.const64 0#64) [], .pure .or64 [0, 2],
            .pure (.const64 0#64) [], .pure .or64 [0, 3]]
    term := .tailCall 0 [2, 0]
  }]
}

private theorem sretTail_decompiled :
    checkFnDecompiled sretTailAtom sretTailCFG sretTailHints sretTailIR = true := by
  decide +kernel

private theorem sretTail_abi_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded sretTailAtom pl)
    (hnoVen : ∀ r ∈ sretTailAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = .atom sretCalleeAtomId 0 → pl.veneerAt sretTailAtom.id r.offset = none)
    (hcallee : AbiCallOk onExit (pl.atomAddr sretCalleeAtomId) ctx sretWriteSpec) :
    AbiCallOk onExit (pl.atomAddr sretTailAtom.id) ctx (sretWrapperSpec 32) := by
  let callees : CalleeEnv :=
    calleeEnvOfList pl sretTailCFG.symSigs [fun s => s = abiCallSpecSret 1 0 sretWriteSpec]
  have hcallees : CalleeAbiEnv onExit sretTailAtom pl ctx 32 sretTailCFG.symSigs
      callees sretTailCFG.sretSyms :=
    calleeAbiEnv_1 (calleeEntryOk_abi_sret_atom rfl hnoVen (fun _ hs =>
      ⟨sretWriteSpec, hs, {}, by decide, hcallee⟩))
  refine liftFnAtom_abi_sound sretTailAtom sretTailCFG sretTailHints sretTailIR
    callees (sretWrapperSpec 32) 2 0 hctx sretTail_decompiled (by decide) rfl rfl rfl rfl
    {} hcallees ?_
  refine irFnOk_abi2 fun ab a0 a1 => ?_
  apply IRReaches.step_block rfl
  · refine wpOps_pure_intro (wpOps_pure_intro (wpOps_pure_intro (wpOps_pure_intro (wpOps.nil ?_))))
    refine ⟨abiCallSpecSret 1 0 sretWriteSpec, emp, rfl, ?_, ?_⟩
    · simp only [evalPureOp, envGetList, envGet, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, Val.as64, BitVec.zero_or,
        abiCallSpecSret, abiCallPreSret, packArgsSret_1, sretWriteSpec, sretWrapperSpec,
        sretTailIR, allocasUninit, Option.elim, sepConj_emp]
      exact Entails.rfl
    · intro rv
      cases rv with
      | nil =>
        simp only [evalPureOp, envGetList, envGet, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.cons_append, Val.as64, BitVec.zero_or,
          abiCallSpecSret, abiCallPostSret, regsOfArgsSret, sretWriteSpec,
          sretWrapperSpec, sretTailIR, abiCallPost, regsOfArgs, allocasUninit,
          Option.getD, sepConj_emp]
        exact Entails.rfl
      | cons _ _ =>
        simp only [abiCallSpecSret, abiCallPostSret, sepConj_emp]
        exact pure_elim False.elim
  · intro _ _ _ h; exact h

/--
info: '_private.ProofLib.Testing.VDec.Wave1RetroTests.0.VDec.Testing.Retro.sretTail_abi_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sretTail_abi_ok

private theorem abiCallLocs_sret_projections (sret a0 : BitVec 64) :
    abiCallPreLocs sretWriteSpec (abiEntryLocsSret 1) [.i64 sret, .i64 a0] =
      abiCallPreSret sretWriteSpec 1 [.i64 sret, .i64 a0] ∧
    abiCallPreLocs sretWriteSpec ((.gpr 8#5, .i64) :: [(.gpr 0#5, .i64)]) [.i64 sret, .i64 a0] =
      Option.elim (packEntryLocVals (({} : MachineRegs).writeReg64 (.gpr 8#5) sret)
        [(.gpr 0#5, .i64)] [.i64 a0]) ⌜False⌝ sretWriteSpec.pre ∧
    abiCallPostLocs sretWriteSpec (abiEntryLocsSret 1) [.i64 sret, .i64 a0] 0 [] =
      abiCallPostSret sretWriteSpec [.i64 sret, .i64 a0] 0 [] :=
  ⟨abiCallPreLocs_sret sretWriteSpec 1 [.i64 sret, .i64 a0],
   abiCallPreLocs_cons_gpr sretWriteSpec 8#5 [(.gpr 0#5, .i64)] sret [.i64 a0],
   abiCallPostLocs_sret sretWriteSpec 0 [] (by rfl)⟩

end SretTests

/-! ## 2. Stack-Alloca Invariants (`AllocaBaseOk`, `CallerRWDisjointAlloca`, `IRFnOkAlloca`) -/

section AllocaInvariantTests

private def allocaCalleeSpec (bs : List (BitVec 8)) : AbiSpec := {
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 ≠ 0#64 ∧ rb.x0.toNat % 8 = 0 ∧ rb.x0.toNat + 16 ≤ USER_VA_LIMIT ∧
      (rb.x0.toNat + 16 ≤ rb.x1.toNat ∨ rb.x1.toNat + 8 ≤ rb.x0.toNat)⌝ ∗
    ptsToUninit rb.x0 16 ∗ ptsTo rb.x1 .full bs
  post := fun rb rb' => ⌜rb'.x0 = 1#64⌝ ∗ ptsToUninit rb.x0 16 ∗ ptsTo rb.x1 .full bs
}

private def allocaCallerAtom : CodeAtom := {
  id := { unit := "retro", idx := 4 }, debugName := ".text.widget_alloca_check"
  bytes :=
    leBytes32 0xd10083ff#32 ++ leBytes32 0xa9007bfd#32 ++ leBytes32 0xaa0003e1#32 ++
    leBytes32 0x910043e0#32 ++ leBytes32 0x94000000#32 ++ leBytes32 0xa9407bfd#32 ++
    leBytes32 0x910083ff#32 ++ leBytes32 0xd65f03c0#32
  relocs := [{ offset := 16, kind := .call26, target := .sym "alloca_callee" false, addend := 0 }]
}

private def allocaCallerCFG : FnMachCFG := {
  entry := 0, symSigs := [(.sym "alloca_callee" false, 2, 1)]
  blocks := [{
    startOff := 0
    insts := [
      { inst := .addSubImm .W64 .SUB .sp .sp 32#12 false },
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.Offset .sp 0#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 0#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) .sp 16#12 false },
      { inst := .bl 0#64, reloc := .call26 0 (.sym "alloca_callee" false) 2 1 },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.Offset .sp 0#64) },
      { inst := .addSubImm .W64 .ADD .sp .sp 32#12 false }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def allocaCallerHints (argCount : Nat) : FnHints := {
  layout := { frameSize := 32, maxCalleeStack := 32,
              regions := [.slot 0 0 8, .slot 1 8 8, .alloca 0 16 16] }
  blockIns := [{ spOff := 0, symLocs := calleeSavedSymLocs, ssaLocs := abiEntryLocs argCount }]
  retRegs := abiRetRegs 1
}

private def allocaCallerIR1 : IRFn := {
  name := "", entry := 0, params := [.i64], retTys := [.i64], allocas := [16]
  blocks := [{
    params := [.i64]
    ops := [.pure (.const64 0#64) [], .pure .or64 [0, 1],
            .pure (.allocaAddr 0 0) [], .call 0 [0, 1] 1]
    term := .ret [0]
  }]
}

private theorem allocaCaller1_decompiled :
    checkFnDecompiled allocaCallerAtom allocaCallerCFG (allocaCallerHints 1) allocaCallerIR1 = true := by
  decide +kernel

private def allocaOuterSpec1 (bs : List (BitVec 8)) (tag : Bool) : AbiSpec := {
  stackNeed := 64
  pre := fun rb => ptsTo rb.x0 .full bs
  post := fun rb rb' => ⌜rb'.x0 = 1#64 ∧ tag = true⌝ ∗ ptsTo rb.x0 .full bs
}

private theorem allocaCaller_monadic_ctx_alloca_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (bs : List (BitVec 8)) (hlen : bs.length = 8) (tag : Bool)
    (hctxAtom : ctx ⊢ CodeAtomLoaded allocaCallerAtom pl)
    (hctxTag : ctx ⊢ ⌜tag = true⌝)
    (hnoVen : ∀ r ∈ allocaCallerAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = .sym "alloca_callee" false → pl.veneerAt allocaCallerAtom.id r.offset = none)
    (hcallee : AbiCallOk onExit (pl.symAddr "alloca_callee") ctx (allocaCalleeSpec bs)) :
    AbiCallOk onExit (pl.atomAddr allocaCallerAtom.id) ctx (allocaOuterSpec1 bs tag) := by
  let callees : CalleeEnv :=
    calleeEnvOfList pl allocaCallerCFG.symSigs [fun s => s = abiCallSpec 2 1 (allocaCalleeSpec bs)]
  have hcallees : CalleeAbiEnv onExit allocaCallerAtom pl ctx 32 allocaCallerCFG.symSigs
      callees allocaCallerCFG.sretSyms :=
    calleeAbiEnv_1 (calleeEntryOk_abi rfl hnoVen (fun _ hs =>
      ⟨allocaCalleeSpec bs, hs, {}, by simp [allocaCalleeSpec], hcallee⟩))
  refine liftFnAtom_monadic_sound_ctx_alloca allocaCallerAtom allocaCallerCFG
    (allocaCallerHints 1) allocaCallerIR1 callees (allocaOuterSpec1 bs tag) 1 1
    (fun _ => []) (fun rb => [RWRegion.init rb.x0 bs]) (fun _ => ⌜tag = true⌝) (fun _ => 1)
    hctxAtom allocaCaller1_decompiled (by decide) rfl rfl rfl rfl {} hcallees ?_ ?_
  · intro rb
    refine Entails.trans (sepConj_mono_left _ hctxTag) (Entails.trans ?_ (bupd_intro _))
    simp only [allocaOuterSpec1, rwRegionsOwn, regionsOwn, RWRegion.init, sepConj_emp, emp_sepConj]
    rw [sepConj_comm]
    exact sepConj_mono_left _ (ptsTo_to_rwBytesOwn rb.x0 bs)
  · intro rb ab hab hdisj
    obtain ⟨hne, hmod, hlim⟩ := hab 0 16 rfl
    have hdisj0 : (ab 0).toNat + 16 ≤ rb.x0.toNat ∨ rb.x0.toNat + 8 ≤ (ab 0).toNat := by
      have hd := hdisj (RWRegion.init rb.x0 bs) (List.Mem.head _) (by simp [RWRegion.init, hlen])
        0 16 rfl (by omega)
      simpa [RWRegion.init, hlen] using hd
    have hbase0 : ab 0 + BitVec.ofInt 64 0 = ab 0 := BitVec.add_zero (ab 0)
    have h0or : 0#64 ||| rb.x0 = rb.x0 := BitVec.zero_or
    change MProgOk callees [] _
      (MProg.call 0 [.i64 (ab 0 + BitVec.ofInt 64 0), .i64 (0#64 ||| rb.x0)] 1 (fun rv =>
        MProg.ret [envGet (rv.reverse ++
          [.i64 (ab 0 + BitVec.ofInt 64 0), .i64 (0#64 ||| rb.x0), .i64 0#64, .i64 rb.x0]) 0]))
      [RWRegion.uninit (ab 0) 16, RWRegion.init rb.x0 bs] ⌜tag = true⌝ _ _
    rw [hbase0, h0or]
    refine MProgOk.call (spec := abiCallSpec 2 1 (allocaCalleeSpec bs))
      (R := ⌜tag = true⌝) (rwOf := fun _ => [RWRegion.uninit (ab 0) 16, RWRegion.init rb.x0 bs])
      (pOf := fun rv => ⌜(match rv with | [.i64 r0] => r0 | _ => 0#64) = 1#64 ∧ tag = true⌝)
      rfl ?_ ?_ ?_
    · refine Entails.trans ?_ (bupd_intro _)
      simp only [abiCallSpec, abiCallPre, packArgsAux_2, allocaCalleeSpec, Option.elim,
        rwRegionsOwn, regionsOwn, RWRegion.uninit, RWRegion.init, sepConj_emp, emp_sepConj]
      refine sepConj_mono_left _ (sepConj_mono (rwBytesOwn_to_ptsToUninit_exact (ab 0) 16)
        (rwBytesOwn_to_ptsTo rb.x0 bs)) |>.trans ?_
      refine sepConj_mono_left _ (sepPure_intro ⟨hne, hmod, hlim, hdisj0⟩ Entails.rfl)
    · intro rv hrv h64
      rcases List.length_eq_one_iff.mp hrv with ⟨v, rfl⟩
      obtain ⟨r0, rfl⟩ := h64 v (List.Mem.head _)
      refine Entails.trans ?_ (bupd_intro _)
      simp only [abiCallSpec, abiCallPost, regsOfArgs_2, allocaCalleeSpec,
        rwRegionsOwn, regionsOwn, RWRegion.uninit, RWRegion.init, sepConj_emp, emp_sepConj]
      rw [sepConj_assoc]; refine sepPure_elim fun hr0 => ?_
      rw [sepConj_comm, sepConj_assoc]; refine sepPure_elim fun htag => ?_
      refine Entails.trans (sepConj_mono (ptsToUninit_to_rwBytesOwn (ab 0) 16)
        (ptsTo_to_rwBytesOwn rb.x0 bs)) ?_
      refine Entails.trans (sepPure_intro (φ := r0 = 1#64 ∧ tag = true) ⟨hr0, htag⟩ Entails.rfl) ?_
      rw [sepConj_comm, sepConj_assoc]; exact Entails.rfl
    · intro rv hrv h64
      rcases List.length_eq_one_iff.mp hrv with ⟨v, rfl⟩
      obtain ⟨r0, rfl⟩ := h64 v (List.Mem.head _)
      refine MProgOk.ret (Entails.trans ?_ (bupd_intro _))
      simp only [envGet, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        abiCallPost, readCallArgVals_1, regsOfArgs_1, allocaOuterSpec1,
        allocaCallerIR1, rwRegionsOwn, regionsOwn, RWRegion.uninit, RWRegion.init,
        allocasUninit, sepConj_emp, emp_sepConj]
      refine Entails.trans (sepConj_mono_left _ (sepConj_mono
        (rwBytesOwn_to_ptsToUninit_exact (ab 0) 16) (rwBytesOwn_to_ptsTo rb.x0 bs))) ?_
      sep_frame

/--
info: '_private.ProofLib.Testing.VDec.Wave1RetroTests.0.VDec.Testing.Retro.allocaCaller_monadic_ctx_alloca_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms allocaCaller_monadic_ctx_alloca_ok

private def allocaCallerIR2 : IRFn := {
  name := "", entry := 0, params := [.i64, .i64], retTys := [.i64], allocas := [16]
  blocks := [{
    params := [.i64, .i64]
    ops := [.pure (.const64 0#64) [], .pure .or64 [0, 2],
            .pure (.allocaAddr 0 0) [], .call 0 [0, 1] 1]
    term := .ret [0]
  }]
}

private theorem allocaCaller2_decompiled :
    checkFnDecompiled allocaCallerAtom allocaCallerCFG (allocaCallerHints 2) allocaCallerIR2 = true := by
  decide +kernel

private def allocaOuterSpec2 (bs : List (BitVec 8)) : AbiSpec := {
  stackNeed := 64
  pre := fun rb => ptsTo rb.x0 .full bs
  post := fun rb rb' => ⌜rb'.x0 = 1#64⌝ ∗ ptsTo rb.x0 .full bs
}

private theorem allocaCaller_abi_sound_alloca_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (bs : List (BitVec 8)) (hlen : bs.length = 8)
    (hctx : ctx ⊢ CodeAtomLoaded allocaCallerAtom pl)
    (hnoVen : ∀ r ∈ allocaCallerAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = .sym "alloca_callee" false → pl.veneerAt allocaCallerAtom.id r.offset = none)
    (hcallee : AbiCallOk onExit (pl.symAddr "alloca_callee") ctx (allocaCalleeSpec bs)) :
    AbiCallOk onExit (pl.atomAddr allocaCallerAtom.id) ctx (allocaOuterSpec2 bs) := by
  let callees : CalleeEnv :=
    calleeEnvOfList pl allocaCallerCFG.symSigs [fun s => s = abiCallSpec 2 1 (allocaCalleeSpec bs)]
  have hcallees : CalleeAbiEnv onExit allocaCallerAtom pl ctx 32 allocaCallerCFG.symSigs
      callees allocaCallerCFG.sretSyms :=
    calleeAbiEnv_1 (calleeEntryOk_abi rfl hnoVen (fun _ hs =>
      ⟨allocaCalleeSpec bs, hs, {}, by simp [allocaCalleeSpec], hcallee⟩))
  refine liftFnAtom_abi_sound_alloca allocaCallerAtom allocaCallerCFG (allocaCallerHints 2)
    allocaCallerIR2 callees (allocaOuterSpec2 bs) 2 1 hctx allocaCaller2_decompiled (by decide)
    rfl rfl rfl rfl {} hcallees ?_
  refine irFnOkAlloca_abi2 fun ab a0 a1 hab => ?_
  obtain ⟨hne, hmod, hlim⟩ := hab 0 16 rfl
  refine IRReaches.conseq (P' := ptsTo a0 .full bs ∗ allocasUninit ab [16] 0 ∗ emp)
    (by simp only [allocaOuterSpec2, sepConj_emp]; exact Entails.rfl) ?_
  refine IRReaches.alloca_disjoint_ptsTo (i := 0) (sz := 16) rfl (by omega) (by omega) fun hdisj => ?_
  have hdisj' : (ab 0).toNat + 16 ≤ a0.toNat ∨ a0.toNat + 8 ≤ (ab 0).toNat := by
    simpa [hlen] using hdisj
  have hbase0 : ab 0 + BitVec.ofInt 64 0 = ab 0 := BitVec.add_zero (ab 0)
  have h0or : 0#64 ||| a0 = a0 := BitVec.zero_or
  apply IRReaches.step_block rfl
  · refine wpOps_pure_intro (wpOps_pure_intro (wpOps_pure_intro ?_))
    refine wpOps_call1 (spec := abiCallSpec 2 1 (allocaCalleeSpec bs)) (R := emp) rfl ?_ ?_
    · simp only [abiCallSpec, abiCallPre, packArgsAux_2, allocaCalleeSpec, Option.elim,
        allocasUninit, evalPureOp, envGetList, envGet, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.cons_append, Val.as64, hbase0, h0or, sepConj_emp]
      exact sepPure_intro ⟨hne, hmod, hlim, hdisj'⟩ (by sep_frame)
    · intro r0
      refine wpOps.nil ?_
      simp only [wpTerm, envGetList, envGet, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, Val.as64, evalPureOp, abiCallSpec, abiCallPost,
        regsOfArgs_2, allocaCalleeSpec, allocaOuterSpec2, allocaCallerIR2, allocasUninit,
        hbase0, h0or, sepConj_emp]
      sep_frame
  · intro _ _ _ h; exact h

/--
info: '_private.ProofLib.Testing.VDec.Wave1RetroTests.0.VDec.Testing.Retro.allocaCaller_abi_sound_alloca_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms allocaCaller_abi_sound_alloca_ok

end AllocaInvariantTests

/-! ## 3. Monadic Emitter Elaboration Patterns (Zero Warnings) -/

section MonadicEmitElabTests

set_option warningAsError true in
private def unreachSccIR : IRFn := {
  name := "", entry := 0, params := [.i64], retTys := [], allocas := []
  blocks := [
    { params := [.i64], ops := [], term := .condBr (.neZero64 0) 0 [0] 1 [] },
    { params := [], ops := [], term := .unreachable }
  ]
}

set_option warningAsError true in
private def unreachSccBlk1 (_symAddr : SymId → BitVec 64) (_allocaBase : AllocaId → BitVec 64) :
    Nat → MProg (List Val)
  | 0 => .fail
  | _ + 1 => .fail

set_option warningAsError true in
private theorem unreachSccBlk1_eq (symAddr : SymId → BitVec 64) (allocaBase : AllocaId → BitVec 64) :
    ∀ (fuel : Nat),
      evalMonadicFuel unreachSccIR symAddr allocaBase fuel 1 [] =
        unreachSccBlk1 symAddr allocaBase fuel
  | 0 => rfl
  | _ + 1 => by
    simp only [evalMonadicFuel, unreachSccIR, unreachSccBlk1, List.getElem?_cons_succ,
      List.getElem?_cons_zero]
    rw [evalMonadicOps_nil, MProg.ret_bind]

set_option warningAsError true in
private def unreachSccBlk0 (symAddr : SymId → BitVec 64) (allocaBase : AllocaId → BitVec 64) :
    Nat → BitVec 64 → MProg (List Val)
  | 0, _ => .fail
  | fuel + 1, x0 =>
    if x0 != 0#64 then unreachSccBlk0 symAddr allocaBase fuel x0
    else unreachSccBlk1 symAddr allocaBase fuel

set_option warningAsError true in
private theorem unreachSccBlk0Step_eq (symAddr : SymId → BitVec 64)
    (allocaBase : AllocaId → BitVec 64) (fuel : Nat) (x0 : BitVec 64)
    (h0 : evalMonadicFuel unreachSccIR symAddr allocaBase fuel 0 [.i64 x0] =
      unreachSccBlk0 symAddr allocaBase fuel x0)
    (h1 : evalMonadicFuel unreachSccIR symAddr allocaBase fuel 1 [] =
      unreachSccBlk1 symAddr allocaBase fuel) :
    evalMonadicFuel unreachSccIR symAddr allocaBase (fuel + 1) 0 [.i64 x0] =
      unreachSccBlk0 symAddr allocaBase (fuel + 1) x0 := by
  simp only [evalMonadicFuel, unreachSccIR, unreachSccBlk0, List.getElem?_cons_zero]
  rw [evalMonadicOps_nil, MProg.ret_bind]
  simp only [evalCond, envGetList, envGet, List.reverse_cons, List.reverse_nil, List.nil_append,
    Val.as64]
  by_cases hc : (x0 != 0#64) = true
  · simp only [hc, ↓reduceIte]; exact h0
  · simp only [hc]; exact h1

set_option warningAsError true in
private theorem unreachSccBlk0_eq (symAddr : SymId → BitVec 64) (allocaBase : AllocaId → BitVec 64) :
    ∀ (fuel : Nat) (x0 : BitVec 64),
      evalMonadicFuel unreachSccIR symAddr allocaBase fuel 0 [.i64 x0] =
        unreachSccBlk0 symAddr allocaBase fuel x0
  | 0, _ => rfl
  | fuel + 1, x0 =>
    unreachSccBlk0Step_eq symAddr allocaBase fuel x0
      (unreachSccBlk0_eq symAddr allocaBase fuel x0)
      (unreachSccBlk1_eq symAddr allocaBase fuel)

end MonadicEmitElabTests

/-! ## 4. Lifter & High-IR Regressions -/

section LifterAndHighEmitTests

private def crossAllocaCFG : FnMachCFG := {
  entry := 0
  blocks := [{
    startOff := 0
    insts := [
      { inst := .addSubImm .W64 .SUB .sp .sp 48#12 false },
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.Offset .sp 32#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false },
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 29#5) 24#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.Offset .sp 32#64) },
      { inst := .addSubImm .W64 .ADD .sp .sp 48#12 false }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def crossAllocaHints : FnHints := {
  layout := { frameSize := 48, maxCalleeStack := 0,
              regions := [.alloca 0 0 16, .alloca 1 16 16, .slot 0 32 8, .slot 1 40 8] }
  blockIns := [{ spOff := 0, symLocs := calleeSavedSymLocs, ssaLocs := [] }]
  retRegs := abiRetRegs 1
}

private theorem crossAlloca_x29_targets_alloca1 :
    (match liftFn crossAllocaCFG crossAllocaHints with
     | some fn =>
       match fn.blocks[0]? with
       | some blk =>
         blk.ops.any (fun op => match op with | .pure (.allocaAddr 1 _) [] => true | _ => false) &&
         !(blk.ops.any (fun op => match op with | .pure (.allocaAddr 0 _) [] => true | _ => false))
       | none => false
     | none => false) = true := by
  decide +kernel

private def allocaTailAtom : CodeAtom := {
  id := { unit := "retro", idx := 5 }, debugName := ".text.widget_alloca_tail"
  bytes :=
    leBytes32 0xd10083ff#32 ++ leBytes32 0xa9017bfd#32 ++ leBytes32 0xf90003e0#32 ++
    leBytes32 0xf94003e0#32 ++ leBytes32 0xa9417bfd#32 ++ leBytes32 0x910083ff#32 ++
    leBytes32 0x14000000#32
  relocs := [{ offset := 24, kind := .jump26, target := .sym "tail_helper" false, addend := 0 }]
}

private def allocaTailCFG : FnMachCFG := {
  entry := 0, symSigs := [(.sym "tail_helper" false, 1, 1)]
  blocks := [{
    startOff := 0
    insts := [
      { inst := .addSubImm .W64 .SUB .sp .sp 32#12 false },
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.Offset .sp 16#64) },
      { inst := .str .X64 (.gpr 0#5) (.Offset .sp 0#64) },
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset .sp 0#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.Offset .sp 16#64) },
      { inst := .addSubImm .W64 .ADD .sp .sp 32#12 false }
    ]
    term := some { inst := .b 0#64, reloc := .jump26 0 (.sym "tail_helper" false) 1 }
  }]
}

private def allocaTailHints : FnHints := {
  layout := { frameSize := 32, maxCalleeStack := 32,
              regions := [.alloca 0 0 16, .slot 0 16 8, .slot 1 24 8] }
  blockIns := [{ spOff := 0, symLocs := calleeSavedSymLocs, ssaLocs := abiEntryLocs 1 }]
  retRegs := abiRetRegs 1
}

private def allocaTailIR : IRFn := {
  name := "", entry := 0, params := [.i64], retTys := [.i64], allocas := [16]
  blocks := [{
    params := [.i64]
    ops := [.pure (.allocaAddr 0 0) [], .store .X64 0 1, .pure (.allocaAddr 0 0) [], .load .X64 false true 0]
    term := .tailCall 0 [0]
  }]
}

private theorem allocaTail_decompiled :
    checkFnDecompiled allocaTailAtom allocaTailCFG allocaTailHints allocaTailIR = true := by
  decide +kernel

private def tailHelperSpec (need : Nat) : AbiSpec := {
  stackNeed := need, pre := fun _ => emp, post := fun rb rb' => ⌜rb'.x0 = rb.x0 + 1#64⌝
}

private theorem allocaTail_abi_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded allocaTailAtom pl)
    (hnoVen : ∀ r ∈ allocaTailAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = .sym "tail_helper" false → pl.veneerAt allocaTailAtom.id r.offset = none)
    (hhelper : AbiCallOk onExit (pl.symAddr "tail_helper") ctx (tailHelperSpec 16)) :
    AbiCallOk onExit (pl.atomAddr allocaTailAtom.id) ctx (tailHelperSpec 64) := by
  let callees : CalleeEnv :=
    calleeEnvOfList pl allocaTailCFG.symSigs [fun s => s = abiCallSpec 1 1 (tailHelperSpec 16)]
  have hcallees : CalleeAbiEnv onExit allocaTailAtom pl ctx 32 allocaTailCFG.symSigs
      callees allocaTailCFG.sretSyms :=
    calleeAbiEnv_1 (calleeEntryOk_abi rfl hnoVen (fun _ hs =>
      ⟨tailHelperSpec 16, hs, {}, by decide, hhelper⟩))
  refine liftFnAtom_monadic_sound allocaTailAtom allocaTailCFG allocaTailHints allocaTailIR
    callees (tailHelperSpec 64) 1 1 (fun _ => []) (fun _ => []) (fun _ => emp) (fun _ => 1)
    hctx allocaTail_decompiled (by decide) rfl rfl rfl rfl {} hcallees
    (fun _ => Entails.trans (by simp [tailHelperSpec, rwRegionsOwn, regionsOwn]; exact Entails.rfl)
      (bupd_intro _)) ?_
  intro rb ab
  let rw0 : List RWRegion := [RWRegion.uninit (ab 0) 16]
  let rw1 : List RWRegion := [(ab 0, (Arm64.leBytes64 rb.x0).map some ++ List.replicate 8 none)]
  have hbase0 : ab 0 + BitVec.ofInt 64 0 = ab 0 := BitVec.add_zero (ab 0)
  have hw : writeRWRegions rw0 (ab 0) (Arm64.leBytes64 rb.x0) = some rw1 := by
    simp only [rw0, rw1, writeRWRegions, RWRegion.uninit, BitVec.sub_self, BitVec.toNat_ofNat,
      Nat.zero_mod, List.length_replicate, AtomSep.Pure.leBytes64_length, Nat.zero_add,
      show (8 ≤ 16) = true by decide, decide_true, ↓reduceIte,
      writeOptSlice, List.take_zero, List.nil_append, List.length_map, List.drop_replicate]
  have hr : readStateMem (sepRegionsToMem []) rw1 (ab 0) .X64 = some (Arm64.leBytes64 rb.x0) := by
    simp only [rw1, readStateMem, readRWRegions, BitVec.sub_self, BitVec.toNat_ofNat, Nat.zero_mod,
      MemWidth.bytes, List.length_append, List.length_map, AtomSep.Pure.leBytes64_length,
      List.length_replicate, show (8 ≤ 8 + 8) = true by decide, decide_true, ↓reduceIte,
      readOptSlice, List.drop_zero]
    rw [List.take_append_of_le_length (by simp [AtomSep.Pure.leBytes64_length]),
      List.take_of_length_le (by simp [AtomSep.Pure.leBytes64_length])]
    have hopt : ∀ bs : List (BitVec 8), readOptBytes (bs.map some) = some bs := by
      intro bs; induction bs with | nil => rfl | cons b rest ih => simp [readOptBytes, ih]
    simp [hopt]
  change MProgOk callees [] _
    (MProg.writeMem (ab 0 + BitVec.ofInt 64 0) (Arm64.leBytes64 rb.x0)
      (MProg.readMem (ab 0 + BitVec.ofInt 64 0) .X64 fun bs =>
        MProg.tailCall 0 [.i64 (Arm64.word64OfBytesLE bs 0)]))
    rw0 emp _ _
  rw [hbase0]
  refine MProgOk.writeMem hw (MProgOk.readMem hr ?_)
  rw [word64OfBytesLE_leBytes64]
  have hmatch : AllocaRegionsMatch ab [16] rw1 :=
    AllocaRegionsMatch_writeRWRegions (AllocaRegionsMatch_allocasToRWRegions ab [16] []) hw
  refine MProgOk.tailCall_reclaim (spec := abiCallSpec 1 1 (tailHelperSpec 16)) (R := emp)
    hmatch rfl ?_ ?_
  · refine Entails.trans ?_ (bupd_intro _)
    simp only [rw1, regionsOwn,
      abiCallSpec, abiCallPre, packArgsAux_1, tailHelperSpec, Option.elim, sepConj_emp]
    exact Entails.rfl
  · intro rv
    match rv with
    | [.i64 r0] =>
      simp only [abiCallSpec, abiCallPost, readCallArgVals_1, regsOfArgs_1,
        tailHelperSpec, sepConj_emp]
      exact bupd_intro _
    | [] | _ :: _ :: _ | .i32 _ :: _ | .v128 _ :: _ | .flags _ :: _ =>
      simp only [abiCallSpec, abiCallPost, sepConj_emp]; exact pure_elim False.elim

/--
info: '_private.ProofLib.Testing.VDec.Wave1RetroTests.0.VDec.Testing.Retro.allocaTail_abi_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms allocaTail_abi_ok

set_option warningAsError true in
private inductive MultiExitRes where
  | exit1 (v : BitVec 64)
  | exit2 (u : Unit)

set_option warningAsError true in
private def loadFreeLoopStep (_ro : List ReadRegion) (x : BitVec 64) :
    Option (Sum (BitVec 64) MultiExitRes) :=
  if x == 0#64 then some (.inr (.exit2 ()))
  else if x == 1#64 then some (.inr (.exit1 42#64))
  else some (.inl (x - 1#64))

set_option warningAsError true in
private def singleBindRead16 (ro : List ReadRegion) (rw : List RWRegion) (addr : BitVec 64) :
    Option (BitVec 64) := do
  let bs ← readStateMem16 ro rw addr
  pure (Arm64.word64OfBytesLE (bs.take 8) 0 + Arm64.word64OfBytesLE (bs.drop 8) 0)

set_option warningAsError true in
private def multiExitDispatch (ro : List ReadRegion) (fuel : Nat) (x : BitVec 64) :
    Option (BitVec 64) :=
  match fuel with
  | 0 => none
  | _ + 1 =>
    match loadFreeLoopStep ro x with
    | none => none
    | some (.inl x') => some x'
    | some (.inr r) =>
      (match (generalizing := false) r with
       | .exit1 v => some v
       | .exit2 _ => some 0#64)

private theorem highEmit_patterns_smoke :
    multiExitDispatch [] 1 0#64 = some 0#64 ∧
    multiExitDispatch [] 1 1#64 = some 42#64 ∧
    singleBindRead16 [] [RWRegion.init 0x1000#64 (Arm64.leBytes64 3#64 ++ Arm64.leBytes64 4#64)]
      0x1000#64 = some 7#64 := by
  decide +kernel

end LifterAndHighEmitTests

/-! ## 5. P2 Ergonomic Bridge Lemmas & Tactics -/

section ErgonomicP2Tests

private theorem conseq_ctx_smoke
    (onExit : ProcessOutcome → Prop) (entry : BitVec 64)
    (ctx : SepProp) [SepPersistent ctx] (flag : Bool)
    (hflag : ctx ⊢ ⌜flag = true⌝)
    (hok : AbiCallOk onExit entry ctx {
      stackNeed := 16, pre := fun _ => ⌜flag = true⌝, post := fun rb rb' => ⌜rb'.x0 = rb.x0⌝
    }) :
    AbiCallOk onExit entry ctx {
      stackNeed := 32, pre := fun _ => emp, post := fun rb rb' => ⌜rb'.x0 = rb.x0⌝
    } :=
  abiCallOk_conseq_ctx
    (spec := { stackNeed := 16, pre := fun _ => ⌜flag = true⌝, post := fun rb rb' => ⌜rb'.x0 = rb.x0⌝ })
    (by dsimp; omega) (fun _ => by simpa [sepConj_emp] using hflag) (fun _ _ => Entails.rfl) hok

private def sum7Atom : CodeAtom := {
  id := { unit := "retro", idx := 6 }, debugName := ".text.widget_sum7", relocs := []
  bytes :=
    leBytes32 0x8b010000#32 ++ leBytes32 0x8b020000#32 ++ leBytes32 0x8b030000#32 ++
    leBytes32 0x8b040000#32 ++ leBytes32 0x8b050000#32 ++ leBytes32 0x8b060000#32 ++
    leBytes32 0xd65f03c0#32
}

private def sum7CFG : FnMachCFG := {
  entry := 0
  blocks := [{
    startOff := 0
    insts := [1, 2, 3, 4, 5, 6].map fun r =>
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr (BitVec.ofNat 5 r)) .LSL 0 }
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def sum7Hints : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
  blockIns := [{ spOff := 0, symLocs := calleeSavedSymLocs, ssaLocs := abiEntryLocs 7 }]
  retRegs := abiRetRegs 1
}

private def sum7IR : IRFn := {
  name := "", entry := 0, params := List.replicate 7 .i64, retTys := [.i64], allocas := []
  blocks := [{
    params := List.replicate 7 .i64
    ops := .pure .add64 [6, 5] :: List.replicate 5 (.pure .add64 [0, 5])
    term := .ret [0]
  }]
}

private theorem sum7_decompiled :
    checkFnDecompiled sum7Atom sum7CFG sum7Hints sum7IR = true := by
  decide +kernel

private def sum7Ret (rb : MachineRegs) : BitVec 64 :=
  rb.x0 + rb.x1 + rb.x2 + rb.x3 + rb.x4 + rb.x5 + rb.x6

private theorem sum7_only :
    OnlyArgsRets 7 1 (pureAbiSpec 0 (fun _ => True) (fun _ => []) sum7Ret) where
  pre_eq := fun _ => rfl
  post_eq := fun rb rb' => by
    simp only [readCallArgVals_7, regsOfArgs_7, readCallRetVals, regsOfRets, pureAbiSpec, sum7Ret]

private theorem sum7_pure_abi_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded sum7Atom pl) :
    AbiCallOk onExit (pl.atomAddr sum7Atom.id) ctx
      (pureAbiSpec 0 (fun _ => True) (fun _ => []) sum7Ret) :=
  liftFnAtom_pure_sound sum7Atom sum7CFG sum7Hints sum7IR 7
    (fun _ => True) (fun _ => []) sum7Ret (fun _ => 1)
    hctx sum7_decompiled (by decide) rfl rfl rfl sum7_only (fun _ _ => rfl)

/--
info: '_private.ProofLib.Testing.VDec.Wave1RetroTests.0.VDec.Testing.Retro.sum7_pure_abi_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum7_pure_abi_ok

private def sum8AtomId : AtomId := { unit := "retro", idx := 7 }

private def sum8Atom : CodeAtom := {
  id := sum8AtomId, debugName := ".text.widget_sum8", relocs := []
  bytes :=
    leBytes32 0x8b010000#32 ++ leBytes32 0x8b020000#32 ++ leBytes32 0x8b030000#32 ++
    leBytes32 0x8b040000#32 ++ leBytes32 0x8b050000#32 ++ leBytes32 0x8b060000#32 ++
    leBytes32 0x8b070000#32 ++ leBytes32 0xd65f03c0#32
}

private def sum8CFG : FnMachCFG := {
  entry := 0
  blocks := [{
    startOff := 0
    insts := [1, 2, 3, 4, 5, 6, 7].map fun r =>
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr (BitVec.ofNat 5 r)) .LSL 0 }
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def sum8Hints : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
  blockIns := [{ spOff := 0, symLocs := calleeSavedSymLocs, ssaLocs := abiEntryLocs 8 }]
  retRegs := abiRetRegs 1
}

private def sum8IR : IRFn := {
  name := "", entry := 0, params := List.replicate 8 .i64, retTys := [.i64], allocas := []
  blocks := [{
    params := List.replicate 8 .i64
    ops := .pure .add64 [7, 6] :: List.replicate 6 (.pure .add64 [0, 6])
    term := .ret [0]
  }]
}

private theorem sum8_decompiled :
    checkFnDecompiled sum8Atom sum8CFG sum8Hints sum8IR = true := by
  decide +kernel

private def sum8Ret (rb : MachineRegs) : BitVec 64 :=
  rb.x0 + rb.x1 + rb.x2 + rb.x3 + rb.x4 + rb.x5 + rb.x6 + rb.x7

private theorem sum8_only :
    OnlyArgsRets 8 1 (pureAbiSpec 0 (fun _ => True) (fun _ => []) sum8Ret) where
  pre_eq := fun _ => rfl
  post_eq := fun rb rb' => by
    simp only [readCallArgVals_8, regsOfArgs_8, readCallRetVals, regsOfRets, pureAbiSpec, sum8Ret]

private theorem sum8_pure_abi_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded sum8Atom pl) :
    AbiCallOk onExit (pl.atomAddr sum8Atom.id) ctx
      (pureAbiSpec 0 (fun _ => True) (fun _ => []) sum8Ret) :=
  liftFnAtom_pure_sound sum8Atom sum8CFG sum8Hints sum8IR 8
    (fun _ => True) (fun _ => []) sum8Ret (fun _ => 1)
    hctx sum8_decompiled (by decide) rfl rfl rfl sum8_only (fun _ _ => rfl)

/--
info: '_private.ProofLib.Testing.VDec.Wave1RetroTests.0.VDec.Testing.Retro.sum8_pure_abi_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum8_pure_abi_ok

private theorem sum8_monadic_ctx_abi_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (tag : Bool)
    (hctx : ctx ⊢ CodeAtomLoaded sum8Atom pl)
    (htag : ctx ⊢ ⌜tag = true⌝) :
    AbiCallOk onExit (pl.atomAddr sum8Atom.id) ctx {
      stackNeed := 0, pre := fun _ => emp, post := fun rb rb' => ⌜rb'.x0 = sum8Ret rb ∧ tag = true⌝
    } := by
  refine liftFnAtom_monadic_sound_ctx sum8Atom sum8CFG sum8Hints sum8IR
    (calleeEnvEmpty pl [])
    { stackNeed := 0, pre := fun _ => emp, post := fun rb rb' => ⌜rb'.x0 = sum8Ret rb ∧ tag = true⌝ }
    8 1 (fun _ => []) (fun _ => []) (fun _ => ⌜tag = true⌝) (fun _ => 1)
    hctx sum8_decompiled (by decide) rfl rfl rfl rfl
    { pre_eq := fun _ => rfl
      post_eq := fun rb rb' => by
        simp only [readCallArgVals_8, regsOfArgs_8, readCallRetVals, regsOfRets, sum8Ret] }
    calleeAbiEnv_empty ?_ ?_
  · intro _
    refine Entails.trans ?_ (bupd_intro _)
    simp only [rwRegionsOwn, regionsOwn, sepConj_emp, emp_sepConj]; exact htag
  · intro rb _
    change MProgOk _ _ _ (MProg.ret [Val.i64 (sum8Ret rb)]) _ _ _ _
    refine MProgOk.ret (Entails.trans ?_ (bupd_intro _))
    simp only [sum8IR, allocasToRWRegions, List.nil_append, rwRegionsOwn, regionsOwn,
      allocasUninit, abiCallPost, readCallArgVals_8, regsOfArgs_8, sum8Ret, sepConj_emp, emp_sepConj]
    exact pure_elim fun h => pure_intro ⟨trivial, h⟩

/--
info: '_private.ProofLib.Testing.VDec.Wave1RetroTests.0.VDec.Testing.Retro.sum8_monadic_ctx_abi_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum8_monadic_ctx_abi_ok

private theorem sum8_calleeEntryOk_abi_atom_smoke
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (callerAtom : CodeAtom)
    (hnoVen : ∀ r ∈ callerAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = .atom sum8AtomId 0 → pl.veneerAt callerAtom.id r.offset = none)
    (hsum8 : AbiCallOk onExit (pl.atomAddr sum8AtomId) ctx
      (pureAbiSpec 0 (fun _ => True) (fun _ => []) sum8Ret)) :
    CalleeEntryOk onExit callerAtom pl ctx 16 [(.atom sum8AtomId 0, 8, 1)] 0
      (fun s => s = abiCallSpec 8 1 (pureAbiSpec 0 (fun _ => True) (fun _ => []) sum8Ret)) [] :=
  calleeEntryOk_abi_atom rfl hnoVen (fun _ hs =>
    ⟨pureAbiSpec 0 (fun _ => True) (fun _ => []) sum8Ret, hs, sum8_only, by decide, hsum8⟩)

private theorem packArgsAux_and_regsOfArgs8_smoke
    (rb : MachineRegs) (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 64) :
    packArgsAux rb 0 1 [.i64 a0] = some { rb with x0 := a0 } ∧
    packArgsAux rb 0 2 [.i64 a0, .i64 a1] = some { rb with x0 := a0, x1 := a1 } ∧
    packArgsAux rb 0 3 [.i64 a0, .i64 a1, .i64 a2] = some { rb with x0 := a0, x1 := a1, x2 := a2 } ∧
    packArgsAux rb 0 4 [.i64 a0, .i64 a1, .i64 a2, .i64 a3] =
      some { rb with x0 := a0, x1 := a1, x2 := a2, x3 := a3 } ∧
    packArgsAux rb 0 5 [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] =
      some { rb with x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4 } ∧
    packArgsAux rb 0 6 [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] =
      some { rb with x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5 } ∧
    packArgsAux rb 0 7 [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] =
      some { rb with x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6 } ∧
    packArgsAux rb 0 8 [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] =
      some { rb with x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6, x7 := a7 } ∧
    regsOfArgs [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] =
      { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6, x7 := a7 } :=
  ⟨packArgsAux_1 rb a0, packArgsAux_2 rb a0 a1, packArgsAux_3 rb a0 a1 a2,
   packArgsAux_4 rb a0 a1 a2 a3, packArgsAux_5 rb a0 a1 a2 a3 a4,
   packArgsAux_6 rb a0 a1 a2 a3 a4 a5, packArgsAux_7 rb a0 a1 a2 a3 a4 a5 a6,
   packArgsAux_8 rb a0 a1 a2 a3 a4 a5 a6 a7, regsOfArgs_8 a0 a1 a2 a3 a4 a5 a6 a7⟩

private theorem wpOps_pureOnly_and_writeSlice_smoke
    (callees : CalleeEnv) (ab : AllocaId → BitVec 64)
    (a b : BitVec 64) (P : SepProp) (bs patch : List (BitVec 8)) (off : Nat)
    (hle : off + patch.length ≤ bs.length) :
    (AtomSep.Pure.writeSlice bs off patch).length = bs.length ∧
    wpOps callees ab [.pure .add64 [0, 1], .pure .xor64 [0, 1]] [.i64 a, .i64 b] P
      (fun env' _ => env' = evalPureOnlyOps callees.symAddr ab
        [.pure .add64 [0, 1], .pure .xor64 [0, 1]] [.i64 a, .i64 b]) :=
  ⟨writeSlice_length_of_le hle, wpOps_pureOnly_all rfl rfl⟩

private theorem wpOps_mem_helpers_smoke
    (callees : CalleeEnv) (ab : AllocaId → BitVec 64)
    (base qAddr u32Addr : BitVec 64) (dq : Dfrac)
    (bs qbs : List (BitVec 8)) (hqbs : qbs.length = 16)
    (v1 v2 : BitVec 128) (w32 : BitVec 32) (off : Nat) (hoff : off < bs.length)
    (R : SepProp) :
    wpOps callees ab
      [.load .B8 true true 0, .load .B8 true false 1, .load .B8 true false 2,
       .loadQ 4, .storeQ 6 0, .storePairQ 7 9 10, .store .W32 8 11]
      [.i64 (base + BitVec.ofNat 64 off), .i64 qAddr, .i64 (qAddr + 16#64),
       .i64 (qAddr + 32#64), .i64 u32Addr, .v128 v1, .v128 v2, .i32 w32]
      (ptsTo base dq bs ∗ ptsTo qAddr dq qbs ∗ ptsToUninit (qAddr + 16#64) 16 ∗
        ptsToUninit (qAddr + 32#64) 32 ∗ ptsToUninit u32Addr 4 ∗ R)
      (fun _ _ => True) := by
  refine wpOps_load8_s64_byte (base := base) (dq := dq) (fullBs := bs) (off := off)
    (by sep_frame; exact Entails.rfl) rfl hoff ?_
  refine wpOps_load8_s32_byte_dq (base := base) (dq := dq) (fullBs := bs) (off := off)
    (by sep_frame; exact Entails.rfl) rfl hoff ?_
  ir_load8_s32_byte_dq dq, base, off, bs, rfl, hoff
  refine wpOps_loadQ (dq := dq) (bs := qbs) hqbs (by sep_frame; exact Entails.rfl) ?_
  refine wpOps_storeQ_uninit (by sep_frame; exact Entails.rfl) ?_
  refine wpOps_storePairQ_uninit (by sep_frame; exact Entails.rfl) ?_
  refine wpOps_store32_uninit (by sep_frame; exact Entails.rfl) ?_
  exact wpOps.nil trivial

private theorem ir_conseq_modes_smoke
    (fn : IRFn) (callees : CalleeEnv) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp) (bid : BlockId) (args : List Val)
    (P Q : SepProp) (hPQ : P ⊢ Q)
    (hw : wpOps callees ab [] args Q (fun _ _ => True))
    (hr : IRReaches fn callees ab post bid args Q tailPost) :
    wpOps callees ab [] args P (fun _ _ => True) ∧
    wpOps callees ab [] args P (fun _ _ => True) ∧
    IRReaches fn callees ab post bid args P tailPost ∧
    IRReaches fn callees ab post bid args P tailPost := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ir_conseq
    · exact hPQ
    · exact hw
  · ir_conseq Q
    · exact hPQ
    · exact hw
  · ir_conseq
    · exact hPQ
    · exact hr
  · ir_conseq Q
    · exact hPQ
    · exact hr

private theorem vdec_step_bind_and_mprog_step_smoke
    (callees : CalleeEnv) (f : BitVec 64 → Option (BitVec 64))
    (x y : BitVec 64) (hf : f x = some y) :
    ((do let a ← f x; let b := a + 1#64; let c := b + 2#64; pure c) = some (y + 1#64 + 2#64)) ∧
    MProgOk callees [] (fun _ => ⌜False⌝)
      (do let v ← MProg.ret x; let w := v + 1#64; let z := w + 2#64; MProg.ret z)
      [] emp (fun r _ => ⌜r = x + 1#64 + 2#64⌝) := by
  constructor
  · vdec_step_bind hf; rfl
  · mprog_step; mprog_step; mprog_step; mprog_step
    simp only [rwRegionsOwn, regionsOwn, sepConj_emp]
    exact Entails.trans (pure_intro rfl) (bupd_intro _)

private theorem vdec_fuse_and_bfm_smoke (x y : BitVec 64) (w : BitVec 32) (n : Nat) :
    (w.zeroExtend 64).truncate 32 = w ∧
    ((x ++ x) >>> (13 % 64)).truncate 64 = BitVec.rotateRight x 13 ∧
    BitVec.rotateRight x (n % 64) = BitVec.rotateRight x n ∧
    Arm64.evalBitfield .W64 .BFM x y 0 7 =
      (x &&& 0xffffffffffffff00#64) ||| (y &&& 0xff#64) := by
  refine ⟨by vdec_fuse, by vdec_fuse, by vdec_fuse, by vdec_bv_solve_fast⟩

section OpenBothSmoke
open VDec.IR VDec.High

private theorem truncate8_zeroExtend32_unambiguous (b : BitVec 8) :
    (b.zeroExtend 32).truncate 8 = b :=
  truncate8_zeroExtend32 b

end OpenBothSmoke

end ErgonomicP2Tests

end VDec.Testing.Retro
