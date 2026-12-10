/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.VDec.Lift.FnSound
import ProofLib.VDec.Lift.FnCert
import ProofLib.VDec.Lift.AbiBridge
import ProofLib.VDec.IR.Tactics
import ProofLib.Sep.Tactics
import ProofLib.Pure.Bytes

/-!
# VDec Lifter Ceiling Regression Tests (`ProofLib.Testing.VDec.LiftCeilingU1U3U6Tests`)

End-to-end `checkFnDecompiled` (`by decide +kernel`), `checkFnDecompiled_of_perBlock`, and
`liftFnAtom_abi_sound` tests covering:
1. Noreturn `BL` terminators (`Term.callNoRet`) via `.call26` and `.call26Sret`.
2. Callee-saved SIMD `d8`–`d15` save/restore (`stpSimd`/`ldpSimd`, `strSimd`/`ldrSimd`, `dSaved`).
3. Self-recursive direct calls (`RelocExpect.selfCall`, zero ELF relocs) proved by induction.
4. 128-bit `Q128` register-offset loads/stores with `lsl #4` (`shiftAmt = 4`).
5. Downstream manual `CalleeEntryOk` proof compatibility for `.sym` targets and strict axiom checks.
-/

set_option autoImplicit false

namespace VDec.Testing.LiftCeiling

open Arm64 Arm64.Process Arm64.Obj AtomSep AtomSep.ObjLink AtomSep.Pure
open VDec.IR VDec.Lift

private abbrev leBytes32 (w : BitVec 32) : List (BitVec 8) :=
  [w.truncate 8, (w >>> 8).truncate 8, (w >>> 16).truncate 8, (w >>> 24).truncate 8]

private def calleeSavedSymLocs : List (Loc × SymVal) :=
  [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20),
   (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22),
   (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24),
   (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26),
   (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28),
   (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)]

private def frameSavedX29X30Locs : List (Loc × SymVal) :=
  [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20),
   (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22),
   (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24),
   (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26),
   (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28),
   (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30)]

/-! ## 1. Noreturn `BL` Terminator (`Term.callNoRet`) -/

section NoreturnCallTests

private def u1CalleeSpec : AbiSpec := {
  stackNeed := 16
  pre := fun rb => ⌜rb.x0 = 42#64⌝
  post := fun _ _ => ⌜False⌝
}

private def u1CallerSpec (need : Nat) : AbiSpec := {
  stackNeed := need
  pre := fun rb => ⌜rb.x0 = 42#64⌝
  post := fun _ _ => ⌜False⌝
}

private def u1Atom : CodeAtom := {
  id := { unit := "lift_ceiling_test", idx := 1 }
  debugName := ".text.u1_noreturn_bl"
  bytes :=
    leBytes32 0xa9bf7bfd#32 ++ -- off 0: stp x29, x30, [sp, #-16]!
    leBytes32 0x94000000#32    -- off 4: bl abort_stub (noreturn, no epilogue)
  relocs := [
    { offset := 4, kind := .call26, target := .sym "abort_stub" false, addend := 0 }
  ]
}

private def u1CFG : FnMachCFG := {
  entry := 0
  symSigs := [(.sym "abort_stub" false, 1, 0)]
  blocks := [{
    startOff := 0
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (BitVec.ofInt 64 (-16))) }
    ]
    term := some { inst := .bl 0#64, reloc := .call26 0 (.sym "abort_stub" false) 1 0 }
  }]
}

private def u1Hints : FnHints := {
  layout := { frameSize := 16, maxCalleeStack := 32, regions := [.slot 0 0 8, .slot 1 8 8] }
  blockIns := [{ spOff := 0, symLocs := calleeSavedSymLocs, ssaLocs := abiEntryLocs 1 }]
  retRegs := abiRetRegs 0
}

private def u1IR : IRFn := {
  name := "", entry := 0, params := [.i64], retTys := [], allocas := []
  blocks := [{
    params := [.i64]
    ops := []
    term := .callNoRet 0 [0]
  }]
}

private theorem u1_decompiled :
    checkFnDecompiled u1Atom u1CFG u1Hints u1IR = true := by
  decide +kernel

private theorem u1_cert_decompiled :
    checkFnDecompiled u1Atom u1CFG u1Hints u1IR = true :=
  checkFnDecompiled_of_perBlock [([], u1Atom.bytes)] [] [0]
    (by decide +kernel)
    (.cons (by decide +kernel) .nil)
    (.cons (by decide +kernel) .nil)

private theorem u1_abi_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded u1Atom pl)
    (hnoVen : ∀ r ∈ u1Atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = .sym "abort_stub" false → pl.veneerAt u1Atom.id r.offset = none)
    (hcallee : AbiCallOk onExit (pl.symAddr "abort_stub") ctx u1CalleeSpec) :
    AbiCallOk onExit (pl.atomAddr u1Atom.id) ctx (u1CallerSpec 48) := by
  let callees : CalleeEnv :=
    calleeEnvOfList pl u1CFG.symSigs [fun s => s = abiCallSpec 1 0 u1CalleeSpec]
  have hcallees : CalleeAbiEnv onExit u1Atom pl ctx 32 u1CFG.symSigs callees u1CFG.sretSyms :=
    calleeAbiEnv_1 (calleeEntryOk_abi rfl hnoVen (fun _ hs =>
      ⟨u1CalleeSpec, hs, {}, by decide, hcallee⟩))
  refine liftFnAtom_abi_sound u1Atom u1CFG u1Hints u1IR callees (u1CallerSpec 48) 1 0
    hctx u1_decompiled (by decide) rfl rfl rfl rfl {} hcallees ?_
  refine irFnOk_abi1 fun ab a0 => ?_
  apply IRReaches.step_block rfl
  · refine wpOps.nil ?_
    refine ⟨abiCallSpec 1 0 u1CalleeSpec, emp, rfl, ?_, ?_⟩
    · simp only [envGetList, envGet, List.reverse_cons, List.reverse_nil, List.nil_append,
        abiCallSpec, abiCallPre, packArgsAux, Option.elim, u1CalleeSpec, u1CallerSpec,
        u1IR, allocasUninit, sepConj_emp]
      exact Entails.rfl
    · intro rv
      simp only [abiCallSpec, abiCallPost, u1CalleeSpec]
      cases rv with
      | nil => exact Entails.rfl
      | cons _ _ => exact Entails.rfl
  · intro _ _ _ h; exact False.elim h

/-- Negative test: noreturn `BL` without frame allocation (`spOff ≠ -frameSize`) is rejected. -/
private def u1BadSpCFG : FnMachCFG := {
  entry := 0
  symSigs := [(.sym "abort_stub" false, 1, 0)]
  blocks := [{
    startOff := 0
    insts := []
    term := some { inst := .bl 0#64, reloc := .call26 0 (.sym "abort_stub" false) 1 0 }
  }]
}

private theorem u1_badSp_rejected :
    (liftFn u1BadSpCFG u1Hints).isNone = true := by
  decide +kernel

/-- Noreturn `BL` with `.call26Sret` lifts to `Term.callNoRet` with `x8` prepended. -/
private def u1SretCFG : FnMachCFG := {
  entry := 0
  symSigs := [(.sym "abort_sret" false, 1, 0)]
  sretSyms := [0]
  blocks := [{
    startOff := 0
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (BitVec.ofInt 64 (-16))) },
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) .xzr (.gpr 0#5) .LSL 0 }
    ]
    term := some { inst := .bl 0#64, reloc := .call26Sret 0 (.sym "abort_sret" false) 1 0 }
  }]
}

private theorem u1_sret_lifts :
    (liftFn u1SretCFG u1Hints).isSome = true := by
  decide +kernel

end NoreturnCallTests

/-! ## 2. Callee-Saved SIMD `d8`–`d15` (`stpSimd`/`ldpSimd`, `strSimd`/`ldrSimd`, `dSaved`) -/

section SimdCalleeSavedTests

private def u3bSpec : AbiSpec := {
  stackNeed := 16
  pre := fun _ => emp
  post := fun rb rb' => ⌜rb'.x0 = rb.x0⌝
}

private def u3bAtom : CodeAtom := {
  id := { unit := "lift_ceiling_test", idx := 2 }
  debugName := ".text.u3b_simd_d8_d9"
  bytes :=
    leBytes32 0x6dbf27e8#32 ++ -- off 0:  stp d8, d9, [sp, #-16]!
    leBytes32 0x9e670008#32 ++ -- off 4:  fmov d8, x0
    leBytes32 0x9e660100#32 ++ -- off 8:  fmov x0, d8
    leBytes32 0x6cc127e8#32 ++ -- off 12: ldp d8, d9, [sp], #16
    leBytes32 0xd65f03c0#32    -- off 16: ret
  relocs := []
}

private def u3bCFG : FnMachCFG := {
  entry := 0
  symSigs := []
  blocks := [{
    startOff := 0
    insts := [
      { inst := .stpSimd .D64 8#5 9#5 (.PreIndex .sp (BitVec.ofInt 64 (-16))) },
      { inst := .fmovGprVec true 0b01#2 0b00#2 0b111#3 0#5 8#5 },
      { inst := .fmovGprVec true 0b01#2 0b00#2 0b110#3 8#5 0#5 },
      { inst := .ldpSimd .D64 8#5 9#5 (.PostIndex .sp 16#64) }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def u3bHints : FnHints := {
  layout := { frameSize := 16, maxCalleeStack := 0, regions := [.slot 0 0 8, .slot 1 8 8] }
  blockIns := [{ spOff := 0, symLocs := calleeSavedSymLocs, ssaLocs := abiEntryLocs 1 }]
  retRegs := abiRetRegs 1
}

private def u3bIR : IRFn := {
  name := "", entry := 0, params := [.i64], retTys := [.i64], allocas := []
  blocks := [{
    params := [.i64]
    ops := [
      .pure .fmovDFrom64 [0],
      .pure .fmov64FromD [0]
    ]
    term := .ret [0]
  }]
}

private theorem u3b_decompiled :
    checkFnDecompiled u3bAtom u3bCFG u3bHints u3bIR = true := by
  decide +kernel

private theorem u3b_abi_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded u3bAtom pl) :
    AbiCallOk onExit (pl.atomAddr u3bAtom.id) ctx u3bSpec := by
  refine liftFnAtom_abi_sound u3bAtom u3bCFG u3bHints u3bIR (calleeEnvEmpty pl u3bCFG.symSigs)
    u3bSpec 1 1 hctx u3b_decompiled (by decide) rfl rfl rfl rfl {} calleeAbiEnv_empty ?_
  refine irFnOk_abi1 fun ab a0 => ?_
  apply IRReaches.step_block rfl
  · refine wpOps_pure_intro (wpOps_pure_intro (wpOps.nil ?_))
    simp only [wpTerm, evalPureOp, envGetList, envGet, List.reverse_cons, List.reverse_nil,
      List.nil_append, Val.as64, Val.as128, abiCallPost, regsOfArgs_1,
      u3bSpec, u3bIR, allocasUninit, sepConj_emp]
    have htr : (a0.zeroExtend 128).truncate 64 = a0 := by bv_omega
    rw [htr]
    sep_cancel
  · intro _ _ _ h; exact False.elim h

/-- Negative test: writing `d8` without restoring it before `ret` MUST fail lifting. -/
private def u3bUnrestoredCFG : FnMachCFG := {
  entry := 0
  symSigs := []
  blocks := [{
    startOff := 0
    insts := [
      { inst := .stpSimd .D64 8#5 9#5 (.PreIndex .sp (BitVec.ofInt 64 (-16))) },
      { inst := .fmovGprVec true 0b01#2 0b00#2 0b111#3 0#5 8#5 },
      { inst := .addSubImm .W64 .ADD .sp .sp 16#12 false }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private theorem u3b_unrestored_d8_rejected :
    (liftFn u3bUnrestoredCFG u3bHints).isNone = true := by
  decide +kernel

/-- Single-register `.strSimd .D64` / `.ldrSimd .D64` save/restore of `d8` lifts cleanly. -/
private def u3bStrLdrCFG : FnMachCFG := {
  entry := 0
  symSigs := []
  blocks := [{
    startOff := 0
    insts := [
      { inst := .addSubImm .W64 .SUB .sp .sp 16#12 false },
      { inst := .strSimd .D64 8#5 (.Offset .sp 0#64) },
      { inst := .fmovGprVec true 0b01#2 0b00#2 0b111#3 0#5 8#5 },
      { inst := .fmovGprVec true 0b01#2 0b00#2 0b110#3 8#5 0#5 },
      { inst := .ldrSimd .D64 8#5 (.Offset .sp 0#64) },
      { inst := .addSubImm .W64 .ADD .sp .sp 16#12 false }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private theorem u3b_strLdr_lifts :
    liftFn u3bStrLdrCFG u3bHints = some u3bIR := by
  decide +kernel

end SimdCalleeSavedTests

/-! ## 3. Self-Recursive Direct Call (`RelocExpect.selfCall`, zero ELF relocs) -/

section SelfCallTests

private def u6Spec (n : Nat) : AbiSpec := {
  stackNeed := 16 * (n + 1)
  pre := fun rb => ⌜rb.x0 = BitVec.ofNat 64 n⌝
  post := fun rb rb' => ⌜rb'.x0 = rb.x0⌝
}

private def u6Blk0Bytes : List (BitVec 8) :=
  leBytes32 0xa9bf7bfd#32 ++ -- off 0:  stp x29, x30, [sp, #-16]!
  leBytes32 0xb4000080#32    -- off 4:  cbz x0, #16 (-> off 20)

private def u6Blk1Bytes : List (BitVec 8) :=
  leBytes32 0xd1000400#32 ++ -- off 8:  sub x0, x0, #1
  leBytes32 0x97fffffd#32 ++ -- off 12: bl #-12 (-> off 0, self-call!)
  leBytes32 0x91000400#32    -- off 16: add x0, x0, #1

private def u6Blk2Bytes : List (BitVec 8) :=
  leBytes32 0xa8c17bfd#32 ++ -- off 20: ldp x29, x30, [sp], #16
  leBytes32 0xd65f03c0#32    -- off 24: ret

private def u6Atom : CodeAtom := {
  id := { unit := "lift_ceiling_test", idx := 3 }
  debugName := ".text.u6_self_rec_id"
  bytes := u6Blk0Bytes ++ u6Blk1Bytes ++ u6Blk2Bytes
  relocs := []
}

private def u6CFG : FnMachCFG := {
  entry := 0
  symSigs := [(.atom u6Atom.id 0, 1, 1)]
  blocks := [
    { startOff := 0
      insts := [
        { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (BitVec.ofInt 64 (-16))) }
      ]
      term := some { inst := .cbz .W64 false (.gpr 0#5) 16#64 } },
    { startOff := 8
      insts := [
        { inst := .addSubImm .W64 .SUB (.gpr 0#5) (.gpr 0#5) 1#12 false },
        { inst := .bl (BitVec.ofInt 64 (-12)), reloc := .selfCall 0 1 1 false },
        { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 1#12 false }
      ]
      term := none },
    { startOff := 20
      insts := [
        { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 16#64) }
      ]
      term := some { inst := .ret (.gpr 30#5) } }
  ]
}

private def u6Hints (mcs : Nat) : FnHints := {
  layout := { frameSize := 16, maxCalleeStack := mcs, regions := [.slot 0 0 8, .slot 1 8 8] }
  blockIns := [
    { spOff := 0, symLocs := calleeSavedSymLocs, ssaLocs := abiEntryLocs 1 },
    { spOff := -16, symLocs := frameSavedX29X30Locs, ssaLocs := abiEntryLocs 1 },
    { spOff := -16, symLocs := frameSavedX29X30Locs, ssaLocs := abiEntryLocs 1 }
  ]
  retRegs := abiRetRegs 1
}

private def u6IR : IRFn := {
  name := "", entry := 0, params := [.i64], retTys := [.i64], allocas := []
  blocks := [
    { params := [.i64]
      ops := []
      term := .condBr (.eqZero64 0) 2 [0] 1 [0] },
    { params := [.i64]
      ops := [
        .pure (.const64 1#64) [],
        .pure .sub64 [1, 0],
        .call 0 [0] 1,
        .pure (.const64 1#64) [],
        .pure .add64 [1, 0]
      ]
      term := .jump 2 [0] },
    { params := [.i64]
      ops := []
      term := .ret [0] }
  ]
}

private theorem u6_decompiled :
    checkFnDecompiled u6Atom u6CFG (u6Hints 0) u6IR = true := by
  decide +kernel

private theorem u6_cert_decompiled :
    checkFnDecompiled u6Atom u6CFG (u6Hints 0) u6IR = true :=
  checkFnDecompiled_of_perBlock [([], u6Blk0Bytes), ([], u6Blk1Bytes), ([], u6Blk2Bytes)] [] [0, 8, 20]
    (by decide +kernel)
    (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil)))
    (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil)))

/-- Negative test: wrong PC-relative `bl` offset (`off + imm ≠ 0`) is rejected by `checkFnDecompiled`. -/
private def u6BadImmAtom : CodeAtom := {
  u6Atom with
  bytes :=
    u6Blk0Bytes ++
    leBytes32 0xd1000400#32 ++
    leBytes32 0x97fffffe#32 ++ -- off 12: bl #-8 (-> off 4 ≠ 0!)
    leBytes32 0x91000400#32 ++
    u6Blk2Bytes
}

private theorem u6_wrongImm_rejected :
    checkFnDecompiled u6BadImmAtom u6CFG (u6Hints 0) u6IR = false := by
  decide +kernel

private theorem u6_abi_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded u6Atom pl) :
    ∀ n : Nat, n < 2^64 → AbiCallOk onExit (pl.atomAddr u6Atom.id) ctx (u6Spec n)
  | 0, _ => by
      let callees : CalleeEnv :=
        calleeEnvOfList pl u6CFG.symSigs [fun _ => False]
      have hcallees : CalleeAbiEnv onExit u6Atom pl ctx 0 u6CFG.symSigs callees u6CFG.sretSyms :=
        calleeAbiEnv_1 (calleeEntryOk_abi_self rfl (fun _ h => False.elim h)
          (by intro r hr; simp [u6Atom] at hr))
      refine liftFnAtom_abi_sound u6Atom u6CFG (u6Hints 0) u6IR callees (u6Spec 0) 1 1
        hctx u6_decompiled (by decide) rfl rfl rfl rfl {} hcallees ?_
      refine irFnOk_abi1 fun ab a0 => ?_
      apply IRReaches.pure_left; intro ha0
      change a0 = 0#64 at ha0
      refine IRReaches.step_block rfl ?_ (fun _ _ _ h => h)
      refine wpOps.nil ?_
      have hcond : evalCond [Val.i64 a0] (.eqZero64 0) = true := by
        simp [evalCond, Val.as64, ha0]
      simp only [wpTerm, envGetList, envGet, List.reverse_cons, List.reverse_nil,
        List.nil_append]
      refine ⟨fun _ => ?_, fun hc => absurd (hcond.symm.trans hc) (by decide)⟩
      refine IRReaches.step_block rfl ?_ (fun _ _ _ h => h)
      refine wpOps.nil ?_
      simp only [wpTerm, envGetList, envGet, List.reverse_cons, List.reverse_nil,
        List.nil_append, abiCallPost, regsOfArgs_1, u6Spec, u6IR, allocasUninit, sepConj_emp]
      sep_cancel
  | n + 1, hlt => by
      have ih := u6_abi_ok onExit pl ctx hctx n (by omega)
      let callees : CalleeEnv :=
        calleeEnvOfList pl u6CFG.symSigs [fun s => s = abiCallSpec 1 1 (u6Spec n)]
      have hcallees : CalleeAbiEnv onExit u6Atom pl ctx (16 * (n + 1)) u6CFG.symSigs callees u6CFG.sretSyms :=
        calleeAbiEnv_1 (calleeEntryOk_abi_self rfl (fun _ hs =>
          ⟨u6Spec n, hs, {}, Nat.le_refl _, ih⟩)
          (by intro r hr; simp [u6Atom] at hr))
      refine liftFnAtom_abi_sound_withMaxCalleeStack u6Atom u6CFG (u6Hints 0) u6IR callees
        (u6Spec (n + 1)) 1 1 (16 * (n + 1)) hctx u6_decompiled (by decide) rfl rfl rfl
        (by dsimp [u6Hints, u6Spec]; omega) {} hcallees ?_
      refine irFnOk_abi1 fun ab a0 => ?_
      apply IRReaches.pure_left; intro ha0
      change a0 = BitVec.ofNat 64 (n + 1) at ha0
      refine IRReaches.step_block rfl ?_ (fun _ _ _ h => h)
      refine wpOps.nil ?_
      have hnz : a0 ≠ 0#64 := by
        rw [ha0]; intro h0
        have hval := congrArg BitVec.toNat h0
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hval
        omega
      have hcond : evalCond [Val.i64 a0] (.eqZero64 0) = false := by
        simp [evalCond, Val.as64, hnz]
      simp only [wpTerm, envGetList, envGet, List.reverse_cons, List.reverse_nil,
        List.nil_append]
      refine ⟨fun hc => absurd (hcond.symm.trans hc) (by decide), fun _ => ?_⟩
      refine IRReaches.step_block rfl ?_ (fun _ _ _ h => h)
      refine wpOps_pure_intro (wpOps_pure_intro ?_)
      refine wpOps_call1 (spec := abiCallSpec 1 1 (u6Spec n)) (R := emp) rfl ?_ ?_
      · simp only [evalPureOp, envGetList, envGet, List.reverse_cons, List.reverse_nil,
          List.nil_append, Val.as64, abiCallSpec, abiCallPre, packArgsAux, Option.elim,
          MachineRegs.writeReg64, u6Spec, u6IR, allocasUninit, sepConj_emp, ha0]
        have hsub : BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
          rw [Nat.add_comm, BitVec.ofNat_add]; bv_omega
        rw [hsub]
        sep_cancel; rfl
      · intro r0
        simp only [abiCallSpec, abiCallPost, u6Spec, evalPureOp, envGetList, envGet,
          List.reverse_cons, List.reverse_nil, List.nil_append, Val.as64, regsOfArgs_1,
          sepConj_emp]
        refine wpOps_pure_intro (wpOps_pure_intro (wpOps.nil ?_))
        simp only [wpTerm, evalPureOp, envGetList, envGet, Val.as64]
        apply IRReaches.conseq (Entails.of_eq (sepConj_emp _).symm)
        apply IRReaches.pure_left; intro hr0
        refine IRReaches.step_block rfl ?_ (fun _ _ _ h => h)
        refine wpOps.nil ?_
        simp only [wpTerm, envGetList, envGet, List.reverse_cons, List.reverse_nil,
          List.nil_append, u6IR, allocasUninit, sepConj_emp]
        have hadd : r0 + 1#64 = a0 := by rw [hr0]; bv_omega
        rw [hadd]
        sep_cancel

end SelfCallTests

/-! ## 4. `Q128` Register-Offset `lsl #4` (`shiftAmt = 4`) -/

section Q128Shift4Tests

private def q128CopySpec (dq : Dfrac) (bs : List (BitVec 8)) : AbiSpec := {
  stackNeed := 0
  pre := fun rb =>
    ptsTo (rb.x0 + (rb.x1 <<< 4)) dq bs ∗ ptsToUninit (rb.x2 + (rb.x1 <<< 4)) 16
  post := fun rb _ =>
    ptsTo (rb.x0 + (rb.x1 <<< 4)) dq bs ∗ ptsTo (rb.x2 + (rb.x1 <<< 4)) .full bs
}

private def q128Atom : CodeAtom := {
  id := { unit := "lift_ceiling_test", idx := 4 }
  debugName := ".text.q128_lsl4_copy"
  bytes :=
    leBytes32 0x3ce17800#32 ++ -- off 0: ldr q0, [x0, x1, lsl #4]
    leBytes32 0x3ca17840#32 ++ -- off 4: str q0, [x2, x1, lsl #4]
    leBytes32 0xd65f03c0#32    -- off 8: ret
  relocs := []
}

private def q128CFG : FnMachCFG := {
  entry := 0
  symSigs := []
  blocks := [{
    startOff := 0
    insts := [
      { inst := .ldrSimd .Q128 0#5 (.RegOffset (.gpr 0#5) (.gpr 1#5) .UXTX 4) },
      { inst := .strSimd .Q128 0#5 (.RegOffset (.gpr 2#5) (.gpr 1#5) .UXTX 4) }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def q128Hints : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
  blockIns := [{ spOff := 0, symLocs := calleeSavedSymLocs, ssaLocs := abiEntryLocs 3 }]
  retRegs := abiRetRegs 0
}

private def q128IR : IRFn := {
  name := "", entry := 0, params := [.i64, .i64, .i64], retTys := [], allocas := []
  blocks := [{
    params := [.i64, .i64, .i64]
    ops := [
      .pure (.shl64Imm 4) [1],
      .pure .add64 [3, 0],
      .loadQ 0,
      .pure (.shl64Imm 4) [4],
      .pure .add64 [4, 0],
      .storeQ 0 2
    ]
    term := .ret []
  }]
}

private theorem q128_decompiled :
    checkFnDecompiled q128Atom q128CFG q128Hints q128IR = true := by
  decide +kernel

private theorem q128_abi_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded q128Atom pl)
    (dq : Dfrac) (bs : List (BitVec 8)) (hlen : bs.length = 16) :
    AbiCallOk onExit (pl.atomAddr q128Atom.id) ctx (q128CopySpec dq bs) := by
  refine liftFnAtom_abi_sound q128Atom q128CFG q128Hints q128IR (calleeEnvEmpty pl q128CFG.symSigs)
    (q128CopySpec dq bs) 3 0 hctx q128_decompiled (by decide) rfl rfl rfl rfl {}
    calleeAbiEnv_empty ?_
  refine irFnOk_abi3 fun ab a0 a1 a2 => ?_
  apply IRReaches.step_block rfl
  · refine wpOps_pure_intro (wpOps_pure_intro ?_)
    refine wpOps_loadQ (dq := dq) (bs := bs) (R := ptsToUninit (a2 + (a1 <<< 4)) 16) hlen ?_ ?_
    · simp only [envGet, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        Val.as64, q128CopySpec, q128IR, allocasUninit, sepConj_emp]
      exact Entails.rfl
    · refine wpOps_pure_intro (wpOps_pure_intro ?_)
      refine wpOps_storeQ_uninit (R := ptsTo (a0 + (a1 <<< 4)) dq bs) ?_ ?_
      · simp only [envGet, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
          Val.as64]
        sep_perm
      · refine wpOps.nil ?_
        have hrt : leBytes128 (word128OfBytesLE bs 0) = bs := by
          rw [leBytes128_word128OfBytesLE (by omega)]
          simp only [List.drop_zero]
          exact List.take_of_length_le (by omega)
        simp only [wpTerm, envGetList, envGet, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, Val.as64, Val.as128, abiCallPost, regsOfArgs_3,
          q128CopySpec, q128IR, allocasUninit, sepConj_emp, hrt]
        sep_perm
  · intro _ _ _ h; exact False.elim h

end Q128Shift4Tests

/-! ## 5. Downstream Manual `CalleeEntryOk` Compatibility (`.sym` Target) -/

private theorem manualSymCalleeEntryOk_compat
    {onExit : ProcessOutcome → Prop} {atom : CodeAtom} {pl : LinkPlacement}
    {ctx : SepProp} {mcs : Nat} {symSigs : List (TargetRef × Nat × Nat)}
    {symId : SymId} {symName : String} {P : IRCallSpec → Prop}
    (hsig : symSigs[symId]? = some (.sym symName false, 8, 0))
    (hnoVen : ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = .sym symName false → pl.veneerAt atom.id r.offset = none)
    (hok : ∀ irSpec, P irSpec → ∃ abiSpec : AbiSpec,
      irSpec = abiCallSpec 8 0 abiSpec ∧ OnlyArgsRets 8 0 abiSpec ∧ abiSpec.FrameX30 ∧
      abiSpec.stackNeed ≤ mcs ∧ AbiCallOk onExit (pl.symAddr symName) ctx abiSpec) :
    CalleeEntryOk onExit atom pl ctx mcs symSigs symId P := by
  intro off tgt ac rc irSpec hP hsig' hreloc _ _
  rw [hsig] at hsig'; simp only [Option.some.injEq, Prod.mk.injEq] at hsig'
  rcases hsig' with ⟨rfl, rfl, rfl⟩
  obtain ⟨abiSpec, rfl, honly, hfx30, hstack, habi⟩ := hok irSpec hP
  refine ⟨rfl, abiSpec, hfx30, hstack, ?_, fun _ _ h => abiCallPre_entails_of_only honly h,
    fun _ _ _ h _ => abiCallPost_entails_of_only (by decide) honly h⟩
  rw [callTarget_eq_symAddr_of_noVeneers hnoVen hreloc]; exact habi

/-! ## 6. Strict Axiom Checks -/

/--
info: '_private.ProofLib.Testing.VDec.LiftCeilingU1U3U6Tests.0.VDec.Testing.LiftCeiling.u1_abi_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms u1_abi_ok

/--
info: '_private.ProofLib.Testing.VDec.LiftCeilingU1U3U6Tests.0.VDec.Testing.LiftCeiling.u3b_abi_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms u3b_abi_ok

/--
info: '_private.ProofLib.Testing.VDec.LiftCeilingU1U3U6Tests.0.VDec.Testing.LiftCeiling.u6_abi_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms u6_abi_ok

/--
info: '_private.ProofLib.Testing.VDec.LiftCeilingU1U3U6Tests.0.VDec.Testing.LiftCeiling.q128_abi_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms q128_abi_ok

end VDec.Testing.LiftCeiling
