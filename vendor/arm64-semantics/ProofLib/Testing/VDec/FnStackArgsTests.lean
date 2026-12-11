/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Lift.FnSound
public import ProofLib.VDec.Lift.FnCert
public import ProofLib.VDec.Lift.AbiBridge
import ProofLib.VDec.IR.Tactics
import ProofLib.Sep.Tactics

/-!
# Incoming Caller Stack-Argument (`>8` GPRs) VDec Soundness Tests (`ProofLib.Testing.VDec.FnStackArgsTests`)

Kernel-checked `checkFnDecompiled` (`by decide +kernel` and `checkFnDecompiled_of_perBlock`),
`liftFnAtom_abi_stack_sound`, sub-width/SIMD stack-arg load lifting, negative-rejection, and
strict-axiom tests covering:
1. 9-argument AArch64 framed function (`x0..x7` + 9th `u64` at `[entry_sp + 0]`, 32-byte frame
   with callee-saved `x29/x30/x19/x20` spills) proved end-to-end to `AtomSep.AbiCallOk`.
2. 10-argument multi-block AArch64 function (`x0..x7` + 9th & 10th `u64`s at `[entry_sp + 0..16)`,
   propagating `Loc.stackArg` across `cbz` / fallthrough edges and reading via `ldp` via `x29`
   plus `ldr` via `sp`) proved end-to-end via `FnCert` + `liftFnAtom_abi_stack_sound` to `AtomSep.AbiCallOk`.
3. Sub-width scalar (`ldrb`, `ldrsb`, `ldrh`, `ldrsh`, `ldr w`, `ldrsw`), 32-bit/signed pair
   (`ldp w`, `ldpsw`), and SIMD (`ldr d`, `ldr q`) reads from incoming caller stack slots.
4. Negative rejection of unaligned/oversize `stackArgsBytes`, out-of-bounds `Loc.stackArg`,
   cross-slot unaligned loads, and stores into caller-owned stack argument slots.
5. Strict standard-axiom hygiene (`[propext, Classical.choice, Quot.sound]`).
-/

public section

set_option autoImplicit false

namespace VDec.Testing.FnStackArgs

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VDec.IR VDec.Lift

private abbrev leBytes32 (w : BitVec 32) : List (BitVec 8) :=
  [w.truncate 8, (w >>> 8).truncate 8, (w >>> 16).truncate 8, (w >>> 24).truncate 8]

private def encodeWords (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap leBytes32

private def entryCalleeSymLocs : List (Loc × SymVal) :=
  CalleeReg.all.map fun c => (.gpr c.toIdx, .savedCallee c)

/-! ## 1. 9-Argument Framed Function (`sum9`) -/

private def sum9Atom : CodeAtom := {
  id := { unit := "fn_stack_args_test", idx := 1 }
  debugName := ".text.sum9"
  bytes := encodeWords [
    0xa9be7bfd#32, -- stp x29, x30, [sp, #-32]!
    0x910003fd#32, -- mov x29, sp
    0xa90153f3#32, -- stp x19, x20, [sp, #16]
    0xf94013e8#32, -- ldr x8, [sp, #32]        (9th arg at entry_sp + 0)
    0x8b010000#32, -- add x0, x0, x1
    0x8b030042#32, -- add x2, x2, x3
    0x8b050084#32, -- add x4, x4, x5
    0x8b0700c6#32, -- add x6, x6, x7
    0x8b020000#32, -- add x0, x0, x2
    0x8b060084#32, -- add x4, x4, x6
    0x8b040000#32, -- add x0, x0, x4
    0x8b080000#32, -- add x0, x0, x8
    0xa94153f3#32, -- ldp x19, x20, [sp, #16]
    0xa8c27bfd#32, -- ldp x29, x30, [sp], #32
    0xd65f03c0#32  -- ret
  ]
  relocs := []
}

private def sum9CFG : FnMachCFG := {
  entry := 0
  blocks := [{
    startOff := 0
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (BitVec.ofInt 64 (-32))) },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false },
      { inst := .stp .W64 (.gpr 19#5) (.gpr 20#5) (.Offset .sp 16#64) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset .sp 32#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 2#5) (.gpr 2#5) (.gpr 3#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 4#5) (.gpr 4#5) (.gpr 5#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 6#5) (.gpr 6#5) (.gpr 7#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 2#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 4#5) (.gpr 4#5) (.gpr 6#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 4#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 8#5) .LSL 0 },
      { inst := .ldp .W64 false (.gpr 19#5) (.gpr 20#5) (.Offset .sp 16#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 32#64) }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def sum9Hints : FnHints := {
  layout := {
    frameSize := 32
    maxCalleeStack := 0
    regions := [.slot 0 0 8, .slot 1 8 8, .slot 2 16 8, .slot 3 24 8]
    stackArgsBytes := 8
  }
  blockIns := [{
    spOff := 0
    symLocs := entryCalleeSymLocs
    ssaLocs := abiEntryLocsStack 8 1
    hasFlags := false
    dSaved := 0xff#8
  }]
  retRegs := abiRetRegs 1
}

private def sum9IR : IRFn := {
  name := ""
  entry := 0
  params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64]
  retTys := [.i64]
  allocas := []
  blocks := [{
    params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64]
    ops := [
      .pure .add64 [8, 7],
      .pure .add64 [7, 6],
      .pure .add64 [6, 5],
      .pure .add64 [5, 4],
      .pure .add64 [3, 2],
      .pure .add64 [2, 1],
      .pure .add64 [1, 0],
      .pure .add64 [0, 7]
    ]
    term := .ret [0]
  }]
}

private theorem sum9_decompiled :
    checkFnDecompiled sum9Atom sum9CFG sum9Hints sum9IR = true := by
  decide +kernel

private def sum9Spec (a8 : BitVec 64) (dq : Dfrac) : AbiSpec := {
  stackNeed := 32
  pre := fun rb => ptsToU64 rb.sp dq a8
  post := fun rb0 rb' =>
    ptsToU64 rb0.sp dq a8 ∗
    ⌜rb'.x0 =
      (((rb0.x0 + rb0.x1) + (rb0.x2 + rb0.x3)) +
       ((rb0.x4 + rb0.x5) + (rb0.x6 + rb0.x7))) + a8⌝
}

private def sum9IrSpec : IRCallSpec :=
  irCallSpecI64 9 1 (fun _ => emp) fun xs rs =>
    match xs, rs with
    | [a0, a1, a2, a3, a4, a5, a6, a7, a8], [r0] =>
        ⌜r0 = (((a0 + a1) + (a2 + a3)) + ((a4 + a5) + (a6 + a7))) + a8⌝
    | _, _ => ⌜False⌝

private theorem sum9_abi_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (a8 : BitVec 64) (dq : Dfrac)
    (hctx : ctx ⊢ CodeAtomLoaded sum9Atom pl) :
    AbiCallOk onExit (pl.atomAddr sum9Atom.id) ctx (sum9Spec a8 dq) := by
  refine liftFnAtom_abi_stack_sound sum9Atom sum9CFG sum9Hints sum9IR
    (calleeEnvEmpty pl) sum9IrSpec (sum9Spec a8 dq)
    (abiEntryLocsStack 8 1) 1 dq [a8]
    hctx sum9_decompiled (by decide) rfl rfl rfl rfl rfl
    (fun rb0 => by
      have hu : unpackI64Args 9 (readEntryLocValsStack rb0 [a8] (abiEntryLocsStack 8 1)) =
          some [rb0.x0, rb0.x1, rb0.x2, rb0.x3, rb0.x4, rb0.x5, rb0.x6, rb0.x7, a8] :=
        unpackI64Args_readEntryLocValsStack_abi8 rb0 [a8]
      dsimp only [sum9Spec, sum9IrSpec, irCallSpecI64]
      rw [hu, stackArgsOwn_singleton]
      simp only [Option.elim, sepConj_emp]
      exact Entails.rfl)
    (fun rb0 rb' _ => by
      have hu : unpackI64Args 9 (readEntryLocValsStack rb0 [a8] (abiEntryLocsStack 8 1)) =
          some [rb0.x0, rb0.x1, rb0.x2, rb0.x3, rb0.x4, rb0.x5, rb0.x6, rb0.x7, a8] :=
        unpackI64Args_readEntryLocValsStack_abi8 rb0 [a8]
      dsimp only [sum9Spec, sum9IrSpec, irCallSpecI64]
      rw [hu, unpackI64Args_readCallRetVals_1, stackArgsOwn_singleton]
      exact Entails.rfl)
    calleeAbiEnv_empty ?_
  refine irFnOk_i64Args fun _ xs hlen => ?_
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8', _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try simp at hlen
  ir_enter
  simp only [irCallSpecI64, List.map, unpackI64Args, Option.map, sum9IR]
  exact sepPure_intro rfl (Entails.of_eq (emp_sepConj _))

/-! ## 2. 10-Argument Multi-Block Function (`branch10`: `FnCert`, `cbz`, `ldp [x29, #16]`, `ldr [sp, #24]`) -/

private def branch10_blkBytes_0 : List (BitVec 8) := encodeWords [
  0xa9bf7bfd#32, -- stp x29, x30, [sp, #-16]!
  0x910003fd#32, -- mov x29, sp
  0xb4000080#32  -- cbz x0, +16 (-> off 24)
]

private def branch10_blkBytes_1 : List (BitVec 8) := encodeWords [
  0xa94127a8#32, -- ldp x8, x9, [x29, #16]
  0x8b090100#32, -- add x0, x8, x9
  0x14000003#32  -- b +12 (-> off 32)
]

private def branch10_blkBytes_2 : List (BitVec 8) := encodeWords [
  0xf9400fe8#32, -- ldr x8, [sp, #24]
  0x8b0800e0#32  -- add x0, x7, x8
]

private def branch10_blkBytes_3 : List (BitVec 8) := encodeWords [
  0xa8c17bfd#32, -- ldp x29, x30, [sp], #16
  0xd65f03c0#32  -- ret
]

private def branch10Atom : CodeAtom := {
  id := { unit := "fn_stack_args_test", idx := 2 }
  debugName := ".text.branch10"
  bytes := branch10_blkBytes_0 ++ branch10_blkBytes_1 ++ branch10_blkBytes_2 ++ branch10_blkBytes_3
  relocs := []
}

private def branch10_blk_0 : FnMachBlock := {
  startOff := 0
  insts := [
    { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (BitVec.ofInt 64 (-16))) },
    { inst := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false }
  ]
  term := some { inst := .cbz .W64 false (.gpr 0#5) 16#64 }
}

private def branch10_blk_1 : FnMachBlock := {
  startOff := 12
  insts := [
    { inst := .ldp .W64 false (.gpr 8#5) (.gpr 9#5) (.Offset (.gpr 29#5) 16#64) },
    { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 8#5) (.gpr 9#5) .LSL 0 }
  ]
  term := some { inst := .b 12#64 }
}

private def branch10_blk_2 : FnMachBlock := {
  startOff := 24
  insts := [
    { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset .sp 24#64) },
    { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 7#5) (.gpr 8#5) .LSL 0 }
  ]
  term := none
}

private def branch10_blk_3 : FnMachBlock := {
  startOff := 32
  insts := [
    { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 16#64) }
  ]
  term := some { inst := .ret (.gpr 30#5) }
}

private def branch10CFG : FnMachCFG := {
  entry := 0
  blocks := [branch10_blk_0, branch10_blk_1, branch10_blk_2, branch10_blk_3]
}

private def bodySavedNoFpLr : List (Loc × SymVal) :=
  (CalleeReg.all.filter fun c => c.toIdx != 29#5 && c.toIdx != 30#5).map
    (fun c => (.gpr c.toIdx, .savedCallee c)) ++
  [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30)]

private def branch10Hints : FnHints := {
  layout := {
    frameSize := 16
    maxCalleeStack := 0
    regions := [.slot 0 0 8, .slot 1 8 8]
    stackArgsBytes := 16
  }
  blockIns := [
    { spOff := 0
      symLocs := entryCalleeSymLocs
      ssaLocs := abiEntryLocsStack 8 2
      hasFlags := false },
    { spOff := -16
      symLocs := bodySavedNoFpLr ++ [(.gpr 29#5, .entrySp (-16))]
      ssaLocs := [(.stackArg 0, .i64), (.stackArg 1, .i64)]
      hasFlags := false },
    { spOff := -16
      symLocs := bodySavedNoFpLr
      ssaLocs := [(.stackArg 1, .i64), (.gpr 7#5, .i64)]
      hasFlags := false },
    { spOff := -16
      symLocs := bodySavedNoFpLr
      ssaLocs := [(.gpr 0#5, .i64)]
      hasFlags := false }
  ]
  retRegs := abiRetRegs 1
}

private def branch10_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64]
    ops := []
    term := .condBr (.eqZero64 9) 2 [0, 2] 1 [1, 0] }

private def branch10_ir_1 : BasicBlock :=
  { params := [.i64, .i64]
    ops := [.pure .add64 [1, 0]]
    term := .jump 3 [0] }

private def branch10_ir_2 : BasicBlock :=
  { params := [.i64, .i64]
    ops := [.pure .add64 [0, 1]]
    term := .jump 3 [0] }

private def branch10_ir_3 : BasicBlock :=
  { params := [.i64]
    ops := []
    term := .ret [0] }

private def branch10IR : IRFn := {
  name := ""
  entry := 0
  params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64]
  retTys := [.i64]
  allocas := []
  blocks := [branch10_ir_0, branch10_ir_1, branch10_ir_2, branch10_ir_3]
}

private def branch10BlockOffs : List Nat := [0, 12, 24, 32]
private def branch10Chunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], branch10_blkBytes_0), ([], branch10_blkBytes_1), ([], branch10_blkBytes_2), ([], branch10_blkBytes_3)]

private theorem branch10_meta_ok :
    checkFnCertMeta branch10Atom branch10CFG branch10Hints branch10IR branch10Chunks [] branch10BlockOffs = true := by
  decide +kernel

private theorem branch10_blk0_mach :
    checkFnMachBlockBytes branch10Atom.relocs branch10_blkBytes_0 branch10_blk_0 = true := by decide +kernel
private theorem branch10_blk0_lift :
    (liftFnBlockFast branch10BlockOffs branch10Hints 0 branch10_blk_0 == some branch10_ir_0) = true := by decide +kernel
private theorem branch10_blk1_mach :
    checkFnMachBlockBytes branch10Atom.relocs branch10_blkBytes_1 branch10_blk_1 = true := by decide +kernel
private theorem branch10_blk1_lift :
    (liftFnBlockFast branch10BlockOffs branch10Hints 1 branch10_blk_1 == some branch10_ir_1) = true := by decide +kernel
private theorem branch10_blk2_mach :
    checkFnMachBlockBytes branch10Atom.relocs branch10_blkBytes_2 branch10_blk_2 = true := by decide +kernel
private theorem branch10_blk2_lift :
    (liftFnBlockFast branch10BlockOffs branch10Hints 2 branch10_blk_2 == some branch10_ir_2) = true := by decide +kernel
private theorem branch10_blk3_mach :
    checkFnMachBlockBytes branch10Atom.relocs branch10_blkBytes_3 branch10_blk_3 = true := by decide +kernel
private theorem branch10_blk3_lift :
    (liftFnBlockFast branch10BlockOffs branch10Hints 3 branch10_blk_3 == some branch10_ir_3) = true := by decide +kernel

private theorem branch10_decompiled :
    checkFnDecompiled branch10Atom branch10CFG branch10Hints branch10IR = true :=
  checkFnDecompiled_of_perBlock branch10Chunks [] branch10BlockOffs branch10_meta_ok
    (.cons branch10_blk0_mach (.cons branch10_blk1_mach (.cons branch10_blk2_mach (.cons branch10_blk3_mach .nil))))
    (.cons branch10_blk0_lift (.cons branch10_blk1_lift (.cons branch10_blk2_lift (.cons branch10_blk3_lift .nil))))

private def branch10Spec (a8 a9 : BitVec 64) (dq : Dfrac) : AbiSpec := {
  stackNeed := 16
  pre := fun rb => ptsToU64 rb.sp dq a8 ∗ ptsToU64 (rb.sp + 8#64) dq a9
  post := fun rb0 rb' =>
    (ptsToU64 rb0.sp dq a8 ∗ ptsToU64 (rb0.sp + 8#64) dq a9) ∗
    ⌜rb'.x0 = if rb0.x0 == 0#64 then rb0.x7 + a9 else a8 + a9⌝
}

private def branch10IrSpec : IRCallSpec :=
  irCallSpecI64 10 1 (fun _ => emp) fun xs rs =>
    match xs, rs with
    | [a0, _, _, _, _, _, _, a7, a8, a9], [r0] =>
        ⌜r0 = if a0 == 0#64 then a7 + a9 else a8 + a9⌝
    | _, _ => ⌜False⌝

private theorem branch10_abi_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (a8 a9 : BitVec 64) (dq : Dfrac)
    (hctx : ctx ⊢ CodeAtomLoaded branch10Atom pl) :
    AbiCallOk onExit (pl.atomAddr branch10Atom.id) ctx (branch10Spec a8 a9 dq) := by
  refine liftFnAtom_abi_stack_sound branch10Atom branch10CFG branch10Hints branch10IR
    (calleeEnvEmpty pl) branch10IrSpec (branch10Spec a8 a9 dq)
    (abiEntryLocsStack 8 2) 1 dq [a8, a9]
    hctx branch10_decompiled (by decide) rfl rfl rfl rfl rfl
    (fun rb0 => by
      have hu : unpackI64Args 10 (readEntryLocValsStack rb0 [a8, a9] (abiEntryLocsStack 8 2)) =
          some [rb0.x0, rb0.x1, rb0.x2, rb0.x3, rb0.x4, rb0.x5, rb0.x6, rb0.x7, a8, a9] :=
        unpackI64Args_readEntryLocValsStack_abi8 rb0 [a8, a9]
      dsimp only [branch10Spec, branch10IrSpec, irCallSpecI64]
      rw [hu, stackArgsOwn_pair]
      simp only [Option.elim, sepConj_emp]
      exact Entails.rfl)
    (fun rb0 rb' _ => by
      have hu : unpackI64Args 10 (readEntryLocValsStack rb0 [a8, a9] (abiEntryLocsStack 8 2)) =
          some [rb0.x0, rb0.x1, rb0.x2, rb0.x3, rb0.x4, rb0.x5, rb0.x6, rb0.x7, a8, a9] :=
        unpackI64Args_readEntryLocValsStack_abi8 rb0 [a8, a9]
      dsimp only [branch10Spec, branch10IrSpec, irCallSpecI64]
      rw [hu, unpackI64Args_readCallRetVals_1, stackArgsOwn_pair]
      exact Entails.rfl)
    calleeAbiEnv_empty ?_
  refine irFnOk_i64Args fun _ xs hlen => ?_
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8', _ | ⟨a9', _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try simp at hlen
  ir_enter
  ir_branch hcond
  · -- Taken (`a0 == 0#64 = true`): block 2 -> fallthrough block 3
    ir_enter
    ir_enter
    have hc : (a0 == 0#64) = true := hcond
    simp only [irCallSpecI64, List.map, unpackI64Args, Option.map, branch10IR, hc, ↓reduceIte]
    exact sepPure_intro rfl (Entails.of_eq (emp_sepConj _))
  · -- Not taken (`a0 == 0#64 = false`): block 1 -> jump block 3
    ir_enter
    ir_enter
    have hc : (a0 == 0#64) = false := hcond
    simp only [irCallSpecI64, List.map, unpackI64Args, Option.map, branch10IR, hc,
      Bool.false_eq_true, ↓reduceIte]
    exact sepPure_intro rfl (Entails.of_eq (emp_sepConj _))

/-! ## 3. Sub-Width Scalar, 32-Bit/Signed Pair, and SIMD Caller Stack Argument Reads -/

private def subwidthSimdStackCfg : FnMachCFG := {
  entry := 0
  blocks := [{
    startOff := 0
    insts := [
      { inst := .ldr .W32 .B8  false (.gpr 1#5) (.Offset .sp 3#64) },
      { inst := .ldr .W64 .B8  true  (.gpr 2#5) (.Offset .sp 5#64) },
      { inst := .ldr .W32 .H16 false (.gpr 3#5) (.Offset .sp 2#64) },
      { inst := .ldr .W64 .H16 true  (.gpr 4#5) (.Offset .sp 6#64) },
      { inst := .ldr .W32 .W32 false (.gpr 5#5) (.Offset .sp 4#64) },
      { inst := .ldr .W64 .W32 true  (.gpr 6#5) (.Offset .sp 12#64) },
      { inst := .ldp .W32 false (.gpr 7#5) (.gpr 8#5) (.Offset .sp 0#64) },
      { inst := .ldp .W64 true  (.gpr 9#5) (.gpr 10#5) (.Offset .sp 8#64) },
      { inst := .ldrSimd .D64  0#5 (.Offset .sp 16#64) },
      { inst := .ldrSimd .Q128 1#5 (.Offset .sp 0#64) },
      { inst := .fmovGprVec true 1#2 0#2 6#3 1#5 11#5 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 9#5) (.gpr 11#5) .LSL 0 }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def subwidthSimdStackHints : FnHints := {
  layout := {
    frameSize := 0
    maxCalleeStack := 0
    regions := []
    stackArgsBytes := 24
  }
  blockIns := [{
    spOff := 0
    symLocs := entryCalleeSymLocs
    ssaLocs := [(.stackArg 0, .i64), (.stackArg 1, .i64), (.stackArg 2, .i64)]
    hasFlags := false
    dSaved := 0xff#8
  }]
  retRegs := [(.gpr 0#5, .i64)]
}

private theorem subwidthSimdStack_lifts :
    (liftFn subwidthSimdStackCfg subwidthSimdStackHints).isSome = true := by
  decide +kernel

/-! ## 4. Negative Rejection Tests -/

/-- Rejects `stackArgsBytes` that is not a multiple of 8. -/
private theorem unalignedStackArgsBytes_rejected :
    ({ frameSize := 0, maxCalleeStack := 0, regions := [],
       stackArgsBytes := 12 } : FrameLayout).checkValid = false := by
  decide +kernel

/-- Rejects `stackArgsBytes > 1048576` (1 MiB cap). -/
private theorem oversizeStackArgsBytes_rejected :
    ({ frameSize := 0, maxCalleeStack := 0, regions := [],
       stackArgsBytes := 1048584 } : FrameLayout).checkValid = false := by
  decide +kernel

/-- Rejects out-of-bounds `Loc.stackArg` in `blockIns`. -/
private theorem outOfBoundsStackArgHint_rejected :
    (liftFn
      { entry := 0, blocks := [{ startOff := 0, insts := [], term := some { inst := .ret (.gpr 30#5) } }] }
      { layout := { frameSize := 0, maxCalleeStack := 0, regions := [], stackArgsBytes := 16 }
        blockIns := [{ spOff := 0, symLocs := entryCalleeSymLocs,
                       ssaLocs := [(.gpr 0#5, .i64), (.stackArg 2, .i64)] }]
        retRegs := [(.gpr 0#5, .i64)] }).isNone = true := by
  decide +kernel

/-- Rejects stores into read-only incoming caller stack argument slots (`[entry_sp + 0]`). -/
private theorem storeToCallerStackArg_rejected :
    (liftFn
      { entry := 0
        blocks := [{
          startOff := 0
          insts := [{ inst := .str .X64 (.gpr 0#5) (.Offset .sp 0#64) }]
          term := some { inst := .ret (.gpr 30#5) } }] }
      { layout := { frameSize := 0, maxCalleeStack := 0, regions := [], stackArgsBytes := 8 }
        blockIns := [{ spOff := 0, symLocs := entryCalleeSymLocs,
                       ssaLocs := [(.gpr 0#5, .i64), (.stackArg 0, .i64)] }]
        retRegs := [(.gpr 0#5, .i64)] }).isNone = true := by
  decide +kernel

/-- Rejects cross-slot unaligned 64-bit loads (`[entry_sp + 4..12)`) across caller stack slots. -/
private theorem crossSlotUnalignedStackArgLoad_rejected :
    (liftFn
      { entry := 0
        blocks := [{
          startOff := 0
          insts := [{ inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset .sp 4#64) }]
          term := some { inst := .ret (.gpr 30#5) } }] }
      { layout := { frameSize := 0, maxCalleeStack := 0, regions := [], stackArgsBytes := 16 }
        blockIns := [{ spOff := 0, symLocs := entryCalleeSymLocs,
                       ssaLocs := [(.stackArg 0, .i64), (.stackArg 1, .i64)] }]
        retRegs := [(.gpr 0#5, .i64)] }).isNone = true := by
  decide +kernel

/-! ## 5. Axiom Hygiene Checks -/

/--
info: '_private.ProofLib.Testing.VDec.FnStackArgsTests.0.VDec.Testing.FnStackArgs.sum9_abi_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms sum9_abi_sound

/--
info: '_private.ProofLib.Testing.VDec.FnStackArgsTests.0.VDec.Testing.FnStackArgs.branch10_abi_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms branch10_abi_sound

/-- info: 'VDec.Lift.liftFnAtom_abi_stack_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VDec.Lift.liftFnAtom_abi_stack_sound

end VDec.Testing.FnStackArgs
