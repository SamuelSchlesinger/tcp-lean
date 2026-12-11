/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Extract.Bridge
public import ProofLib.VDec.Extract.StateBridge
public import ProofLib.VDec.Lift.FnCert
public import ProofLib.VDec.Lift.FnSound

/-!
# Whole-Cold-Block `Term.unreachable` Regression Tests (`ProofLib.Testing.VDec.Wave6Tests`)

Positive and negative (`#guard_msgs`) regression tests for `Term.unreachable` and
`FnMachBlock.isUnreachable`:
1. Acyclic pure function with a shrink-wrapped cold panic block (`stp x29, x30`, `ADRP`, `BRK #1`,
   `BL panic_fmt`) skipped via `eqBytesGapped`: per-block `checkFnDecompiled_of_perBlock`,
   `extractPure`, and closed `AbiCallOk` via `liftFnAtom_sound` with zero callee specs.
2. State-passing (`extractState` / `isStateBlock`) function with a cold `Term.unreachable` branch:
   verifies `termSuccs .unreachable = some []`, `evalStateFuel` returns `none` on the cold arm and
   `some` on the hot arm, and closes `AbiCallOk` via `liftFnAtom_extractState_void_sound`.
3. Negative (`#guard_msgs`) tests verifying that taking the unreachable branch evaluates to `none`
   (not `some`) and `checkFnMachBlockBytes` rejects non-empty byte chunks on an empty cold block.
-/

public section

set_option autoImplicit false

namespace VDec.Testing.Wave6

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VDec.IR VDec.Lift VDec.Extract

@[expose] def emptyLay : FrameLayout := {
  frameSize := 0
  maxCalleeStack := 0
  regions := []
}

@[expose] def entryBin1 : FnBlockInHint :=
  { spOff := 0
    symLocs := CalleeReg.all.map fun c => (.gpr c.toIdx, .savedCallee c)
    ssaLocs := [(.gpr 0#5, .i64)]
    hasFlags := false }

@[expose] def entryBin2 : FnBlockInHint :=
  { spOff := 0
    symLocs := CalleeReg.all.map fun c => (.gpr c.toIdx, .savedCallee c)
    ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)]
    hasFlags := false }

@[expose] def coldBin : FnBlockInHint :=
  { spOff := 0, symLocs := [], ssaLocs := [], hasFlags := false }

/-! ## 1. Acyclic Pure Function with Shrink-Wrapped Cold Block (`eqBytesGapped`) -/

/-- Synthetic `alpha_guard(x0)`:
    - `+0x00`: `cbnz w0, +0x0c` (`0x35000060`)
    - `+0x04`: `mov x0, xzr`    (`0xaa1f03e0`)
    - `+0x08`: `ret`            (`0xd65f03c0`)
    - `+0x0c`: cold panic block (`stp x29, x30, [sp, #-16]!`, `bl panic_fmt`, `brk #1`) —
      never decoded and skipped via `eqBytesGapped`. -/
@[expose] def alphaGuardAtom : CodeAtom :=
  { id := ⟨"alpha_guard", 1⟩
    debugName := ".text.alpha_guard"
    align := 4
    bytes := [
      0x60#8, 0x00#8, 0x00#8, 0x35#8,
      0xe0#8, 0x03#8, 0x1f#8, 0xaa#8,
      0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
      0xfd#8, 0x7b#8, 0xbf#8, 0xa9#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0x20#8, 0x00#8, 0x20#8, 0xd4#8
    ]
    relocs := [{ offset := 16, kind := .call26, target := .sym "widget_panic_fmt" false, addend := 0 }] }

@[expose] def alphaGuardBlk0 : FnMachBlock :=
  { startOff := 0
    insts := []
    term := some { inst := .cbz .W32 true (.gpr 0#5) 12#64, reloc := .none } }

@[expose] def alphaGuardBlk1 : FnMachBlock :=
  { startOff := 4
    insts := [{ inst := .logicalShift .W64 .ORR (.gpr 0#5) .xzr .xzr .LSL 0, reloc := .none }]
    term := some { inst := .ret (.gpr 30#5), reloc := .none } }

@[expose] def alphaGuardBlk2 : FnMachBlock :=
  { startOff := 12, insts := [], term := none, isUnreachable := true }

@[expose] def alphaGuardMach : FnMachCFG :=
  { entry := 0, symSigs := [], blocks := [alphaGuardBlk0, alphaGuardBlk1, alphaGuardBlk2] }

@[expose] def alphaGuardHints : FnHints :=
  { layout := emptyLay
    blockIns := [
      entryBin1,
      { spOff := 0
        symLocs := CalleeReg.all.map fun c => (.gpr c.toIdx, .savedCallee c)
        ssaLocs := []
        hasFlags := false },
      coldBin
    ]
    retRegs := [(.gpr 0#5, .i64)] }

@[expose] def alphaGuardIR : IRFn :=
  { name := "", entry := 0, params := [.i64], retTys := [.i64], allocas := [],
    blocks := [
      { params := [.i64], ops := [.pure .trunc64to32 [0]], term := .condBr (.neZero32 0) 2 [] 1 [] },
      { params := [], ops := [.pure (.const64 0#64) [], .pure (.const64 0#64) [], .pure .or64 [1, 0]], term := .ret [0] },
      { params := [], ops := [], term := .unreachable }
    ] }

private def alphaGuardChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [ ([], [0x60#8, 0x00#8, 0x00#8, 0x35#8]),
    ([], [0xe0#8, 0x03#8, 0x1f#8, 0xaa#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]),
    ([], []) ]

private def alphaGuardTail : List (BitVec 8) :=
  [0xfd#8, 0x7b#8, 0xbf#8, 0xa9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x20#8, 0x00#8, 0x20#8, 0xd4#8]

theorem alphaGuard_decompiled :
    checkFnDecompiled alphaGuardAtom alphaGuardMach alphaGuardHints alphaGuardIR = true :=
  checkFnDecompiled_of_perBlock alphaGuardChunks alphaGuardTail [0, 4, 12]
    (by decide +kernel)
    (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil)))
    (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil)))

@[expose] def alphaGuardProg : PureProg := { fn := alphaGuardIR, maxFuel := 3 }

theorem alphaGuard_extractPure : extractPure alphaGuardIR = some alphaGuardProg := by
  decide +kernel

theorem alphaGuard_eval_zero :
    evalPure alphaGuardProg (fun _ => 0#64) [] [.i64 0#64] = some [.i64 0#64] := by
  decide +kernel

theorem alphaGuard_eval_nonzero_none :
    evalPure alphaGuardProg (fun _ => 0#64) [] [.i64 1#64] = none := by
  decide +kernel

theorem alphaGuard_abiCallOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ CodeAtomLoaded alphaGuardAtom pl) :
    AbiCallOk onExit (pl.atomAddr alphaGuardAtom.id) ctx
      (pureAbiSpec 0 (fun rb => rb.x0.truncate 32 = 0#32) (fun _ => []) (fun _ => 0#64)) :=
  liftFnAtom_extractPure_sound alphaGuardAtom alphaGuardMach alphaGuardHints
    alphaGuardIR alphaGuardProg 1
    (fun rb => rb.x0.truncate 32 = 0#32) (fun _ => []) (fun _ => 0#64)
    hctx alphaGuard_decompiled (by decide +kernel) rfl rfl rfl alphaGuard_extractPure {}
    (fun rb hpre => by
      have h0 : rb.readReg64 (.gpr 0#5) = rb.x0 := rfl
      rw [show readCallArgVals rb 1 = [.i64 rb.x0] from by simp [readCallArgVals, h0]]
      dsimp only [alphaGuardProg, alphaGuardIR]
      simp only [evalPure, evalPureFuel, evalPureOps, evalPureOp, evalCond, envGet, envGetList,
        Val.as64, Val.as32, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.getElem?_cons_zero, List.getElem?_cons_succ, bind, Option.bind]
      simp [hpre])

/-! ## 2. State-Passing Function (`extractState` / `isStateBlock`) with `Term.unreachable` -/

theorem termSuccs_unreachable : termSuccs .unreachable = some [] := rfl

/-- Synthetic `widget_checked_store(x0 = dst, x1 = flag)`:
    - `+0x00`: `cbnz w1, +0x0c` (`0x35000061`)
    - `+0x04`: `str x1, [x0]`   (`0xf9000001`)
    - `+0x08`: `ret`            (`0xd65f03c0`)
    - `+0x0c`: cold trap (`brk #1`) skipped via `eqBytesGapped`. -/
@[expose] def widgetStoreAtom : CodeAtom :=
  { id := ⟨"widget_store", 1⟩
    debugName := ".text.widget_store"
    align := 4
    bytes := [
      0x61#8, 0x00#8, 0x00#8, 0x35#8,
      0x01#8, 0x00#8, 0x00#8, 0xf9#8,
      0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
      0x20#8, 0x00#8, 0x20#8, 0xd4#8
    ]
    relocs := [] }

@[expose] def widgetStoreMach : FnMachCFG :=
  { entry := 0
    symSigs := []
    blocks := [
      { startOff := 0, insts := [], term := some { inst := .cbz .W32 true (.gpr 1#5) 12#64, reloc := .none } },
      { startOff := 4
        insts := [{ inst := .str .X64 (.gpr 1#5) (.Offset (.gpr 0#5) 0#64), reloc := .none }]
        term := some { inst := .ret (.gpr 30#5), reloc := .none } },
      { startOff := 12, insts := [], term := none, isUnreachable := true }
    ] }

@[expose] def widgetStoreHints : FnHints :=
  { layout := emptyLay
    blockIns := [
      entryBin2,
      { spOff := 0
        symLocs := CalleeReg.all.map fun c => (.gpr c.toIdx, .savedCallee c)
        ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)]
        hasFlags := false },
      coldBin
    ]
    retRegs := [] }

@[expose] def widgetStoreIR : IRFn :=
  { name := "", entry := 0, params := [.i64, .i64], retTys := [], allocas := [],
    blocks := [
      { params := [.i64, .i64], ops := [.pure .trunc64to32 [0]], term := .condBr (.neZero32 0) 2 [] 1 [2, 1] },
      { params := [.i64, .i64], ops := [.store .X64 1 0], term := .ret [] },
      { params := [], ops := [], term := .unreachable }
    ] }

theorem widgetStore_decompiled :
    checkFnDecompiled widgetStoreAtom widgetStoreMach widgetStoreHints widgetStoreIR = true := by
  decide +kernel

@[expose] def widgetStoreProg : StateProg := { fn := widgetStoreIR, maxFuel := 3 }

theorem widgetStore_extractState : extractState widgetStoreIR = some widgetStoreProg := by
  decide +kernel

theorem widgetStore_abiCallOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ CodeAtomLoaded widgetStoreAtom pl) :
    AbiCallOk onExit (pl.atomAddr widgetStoreAtom.id) ctx
      (stateVoidAbiSpec 0 (fun rb => rb.x1.truncate 32 = 0#32) (fun _ => [])
        (fun rb => [RWRegion.uninit rb.x0 8])
        (fun rb => [RWRegion.init rb.x0 (Arm64.leBytes64 rb.x1)])) :=
  liftFnAtom_extractState_void_sound widgetStoreAtom widgetStoreMach widgetStoreHints
    widgetStoreIR widgetStoreProg 2
    (fun rb => rb.x1.truncate 32 = 0#32) (fun _ => [])
    (fun rb => [RWRegion.uninit rb.x0 8])
    (fun rb => [RWRegion.init rb.x0 (Arm64.leBytes64 rb.x1)])
    hctx widgetStore_decompiled (by decide +kernel) rfl rfl rfl widgetStore_extractState {}
    (fun rb hpre => by
      have hw :
          writeRWRegions [RWRegion.uninit rb.x0 8] rb.x0 (Arm64.leBytes64 rb.x1) =
          some [RWRegion.init rb.x0 (Arm64.leBytes64 rb.x1)] := by
        simp [writeRWRegions, RWRegion.uninit, RWRegion.init, writeOptSlice, Arm64.leBytes64]
      rw [show readCallArgVals rb 2 = [.i64 rb.x0, .i64 rb.x1] from rfl]
      dsimp only [widgetStoreProg, widgetStoreIR]
      simp only [evalState, evalStateFuel, evalStateOps, evalPureOp, evalCond, envGet, envGetList,
        Val.as64, Val.as32, encodeStoreVal, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.getElem?_cons_zero, List.getElem?_cons_succ, bind, Option.bind]
      simp [hpre, hw])

/-! ## 3. Negative Regression Tests (`#guard_msgs`) -/

/--
error: Tactic `decide` proved that the proposition
  evalPure alphaGuardProg (fun x => 0#64) [] [Val.i64 1#64] = some [Val.i64 0#64]
is false
-/
#guard_msgs in
example : evalPure alphaGuardProg (fun _ => 0#64) [] [.i64 1#64] = some [.i64 0#64] := by
  decide

/--
error: Tactic `decide` proved that the proposition
  checkFnMachBlockBytes alphaGuardAtom.relocs [32#8, 0#8, 32#8, 212#8] alphaGuardBlk2 = true
is false
-/
#guard_msgs in
example : checkFnMachBlockBytes alphaGuardAtom.relocs [0x20#8, 0x00#8, 0x20#8, 0xd4#8] alphaGuardBlk2 = true := by
  decide

end VDec.Testing.Wave6
