/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.ABI.FrameAuto
public import ProofLib.VDec.Extract.LiftMacro

/-!
# Regression Tests for `FrameAuto` & `vdec_lift` v2 (`ProofLib.Testing.VDec.LiftMacroV2Tests`)

- **Layer / Role**: Untrusted verification tests (`Role::Proof`, `0` TCB edits).
- **Coverage**:
  1. `ProofLib.ABI.FrameAuto`: `#derive_abi_frames` (non-parametric, parametric with explicit /
     implicit / typeclass binders, `as <baseName>`, `private`, `@[simp]` rewriting),
     `abi_frame_regs` tactic (direct & universally quantified), plus `#guard_msgs` negative tests.
  2. `vdec_lift pure` and `vdec_lift pure_reg` (direct, `extract`, custom campaign `AbiSpec`
     consequence transfer, and `pair_rel`).
  3. `vdec_lift state` and `vdec_lift state_void` (`extract`, `disjoint`, `sret`, and custom
     campaign `AbiSpec` consequence transfer).
  4. `vdec_lift ir` & `vdec_lift monadic` v2 options: `locs := ...`, `stack := ...` /
     `stack_dq := ...`, `refines := ...` (`MProgTypedRefines`), `call_addrs := [...]`,
     `callee_at_offs`, plus backward-compatible `ir`/`monadic` forms and negative tests.
-/

namespace VDec.Testing.LiftMacroV2

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VDec.IR VDec.Lift VDec.Extract

@[expose] public def le32 (w : BitVec 32) : List (BitVec 8) :=
  [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8]

@[expose] public def encodeWords (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.foldr (fun w acc => le32 w ++ acc) []

private def calleeSavedLocs : List (Loc × SymVal) :=
  CalleeReg.all.map fun c => (.gpr c.toIdx, .savedCallee c)

/-! ## 1. `ProofLib.ABI.FrameAuto`: `abi_frame_regs` & `#derive_abi_frames` -/

section FrameAutoTests

@[expose] public def simpleAbiSpec : AbiSpec where
  stackNeed := 0
  pre rb := ⌜rb.x0 = rb.x1⌝
  post rb rb' := ⌜rb'.x0 = rb.x0 + rb.x1⌝

#derive_abi_frames simpleAbiSpec

/-- Derived `@[simp]` lemmas close `FrameX16` and `FrameX30` directly via `simp`. -/
public theorem simpleAbiSpec_simp_check :
    simpleAbiSpec.FrameX16 ∧ simpleAbiSpec.FrameX30 := by
  exact ⟨by simp, by simp⟩

@[expose] public def paramAbiSpec {α : Type} [Inhabited α] (_tag : α) (n : Nat)
    (dq : Dfrac) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := n
  pre rb := ⌜bs.length = 8⌝ ∗ ptsTo rb.x0 dq bs
  post rb rb' := ⌜rb'.x0 = rb.x0 + 1#64⌝ ∗ ptsTo rb.x0 dq bs

#derive_abi_frames paramAbiSpec as myParamSpec

public theorem paramAbiSpec_derived_check {α : Type} [Inhabited α] (tag : α) (n : Nat)
    (dq : Dfrac) (bs : List (BitVec 8)) :
    (paramAbiSpec tag n dq bs).FrameX16 ∧ (paramAbiSpec tag n dq bs).FrameX30 :=
  ⟨myParamSpec_frameX16 tag n dq bs, myParamSpec_frameX30 tag n dq bs⟩

public theorem paramAbiSpec_simp_check (dq : Dfrac) (bs : List (BitVec 8)) :
    (paramAbiSpec () 16 dq bs).FrameX16 ∧ (paramAbiSpec () 16 dq bs).FrameX30 := by
  exact ⟨by simp, by simp⟩

private def privAbiSpec (k : BitVec 64) : AbiSpec where
  stackNeed := 16
  pre _ := emp
  post rb rb' := ⌜rb'.x0 = rb.x0 + k⌝

private #derive_abi_frames privAbiSpec

private theorem privAbiSpec_derived_check (k : BitVec 64) :
    (privAbiSpec k).FrameX16 ∧ (privAbiSpec k).FrameX30 :=
  ⟨privAbiSpec_frameX16 k, privAbiSpec_frameX30 k⟩

@[expose] public def multiSpecA : AbiSpec where
  stackNeed := 0
  pre _ := emp
  post rb rb' := ⌜rb'.x0 = rb.x0⌝

@[expose] public def multiSpecB (n : Nat) : AbiSpec where
  stackNeed := n
  pre rb := ⌜rb.x0 ≠ 0#64⌝
  post rb rb' := ⌜rb'.x0 = rb.x0 + 1#64⌝

@[expose] public def multiSpecC : AbiSpec where
  stackNeed := 16
  pre _ := emp
  post _ rb' := ⌜rb'.x0 = 42#64⌝

#derive_abi_frames multiSpecA multiSpecB multiSpecC

/-- Multi-spec `#derive_abi_frames` derives `@[simp]` `FrameX16`/`FrameX30` theorems for every listed spec. -/
public theorem multi_derive_abi_frames_check (n : Nat) :
    multiSpecA.FrameX16 ∧ multiSpecA.FrameX30 ∧
    (multiSpecB n).FrameX16 ∧ (multiSpecB n).FrameX30 ∧
    multiSpecC.FrameX16 ∧ multiSpecC.FrameX30 :=
  ⟨multiSpecA_frameX16, multiSpecA_frameX30,
   multiSpecB_frameX16 n, multiSpecB_frameX30 n,
   multiSpecC_frameX16, multiSpecC_frameX30⟩

/-- Direct & universally quantified `abi_frame_regs` tactic tests. -/
public theorem abi_frame_regs_direct_x16 : simpleAbiSpec.FrameX16 := by
  abi_frame_regs

public theorem abi_frame_regs_direct_x30 : simpleAbiSpec.FrameX30 := by
  abi_frame_regs

public theorem abi_frame_regs_quantified_x16 :
    ∀ (n : Nat) (dq : Dfrac) (bs : List (BitVec 8)), (paramAbiSpec () n dq bs).FrameX16 := by
  abi_frame_regs

public theorem abi_frame_regs_quantified_x30 :
    ∀ (n : Nat) (dq : Dfrac) (bs : List (BitVec 8)), (paramAbiSpec () n dq bs).FrameX30 := by
  abi_frame_regs

private def badX16Spec : AbiSpec where
  stackNeed := 0
  pre rb := ⌜rb.x16 = 0#64⌝
  post _ rb' := ⌜rb'.x0 = 0#64⌝

private def badX30Spec : AbiSpec where
  stackNeed := 0
  pre _ := emp
  post rb rb' := ⌜rb'.x0 = rb.x30⌝

/--
error: abi_frame_regs: failed to prove `FrameX16`
-/
#guard_msgs (substring := true) in
example : badX16Spec.FrameX16 := by
  abi_frame_regs

/--
error: `#derive_abi_frames`: failed to prove `FrameX16`
-/
#guard_msgs (substring := true) in
private #derive_abi_frames badX16Spec

/--
error: abi_frame_regs: failed to prove `FrameX30`
-/
#guard_msgs (substring := true) in
example : badX30Spec.FrameX30 := by
  abi_frame_regs

/--
error: abi_frame_regs: expected goal of the form `AtomSep.AbiSpec.FrameX16 spec` or `AtomSep.AbiSpec.FrameX30 spec`
-/
#guard_msgs (substring := true) in
example : True := by
  abi_frame_regs

end FrameAutoTests

/-! ## 2. `vdec_lift pure` & `vdec_lift pure_reg` (Direct, `extract`, Conseq, `pair_rel`) -/

section PureLiftTests

/-- `add x0, x0, x1; ret`. -/
@[expose] public def addAtom : CodeAtom := {
  id := { unit := "lmv2", idx := 1 }, debugName := ".text.lmv2_add"
  bytes := encodeWords [0x8b010000#32, 0xd65f03c0#32]
  relocs := []
}

private def addCFG : FnMachCFG := {
  entry := 0, symSigs := []
  blocks := [{
    startOff := 0
    insts := [{ inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) .LSL 0 }]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def addHints : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
  blockIns := [{ spOff := 0, symLocs := calleeSavedLocs, ssaLocs := abiEntryLocs 2 }]
  retRegs := abiRetRegs 1
}

private def addIR : IRFn := {
  name := "", entry := 0, params := [.i64, .i64], retTys := [.i64], allocas := []
  blocks := [{ params := [.i64, .i64], ops := [.pure .add64 [1, 0]], term := .ret [0] }]
}

private theorem add_decompiled : checkFnDecompiled addAtom addCFG addHints addIR = true := by
  decide +kernel

private def addProg : PureProg := (extractPure addIR).get (by decide)

private theorem add_extracted : extractPure addIR = some addProg := by
  decide +kernel

@[expose] public def addCustomSpec : AbiSpec where
  stackNeed := 16
  pre _ := emp
  post rb rb' := ⌜rb'.x0 = rb.x0 + rb.x1⌝

/-- `vdec_lift pure_reg` directly on `pureRegAbiSpec`. -/
public theorem vdec_lift_pure_reg_direct_test (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (hctx : ctx ⊢ CodeAtomLoaded addAtom pl) :
    AbiCallOk onExit (pl.atomAddr addAtom.id) ctx
      (pureRegAbiSpec 0 (fun _ => True) (fun rb => rb.x0 + rb.x1)) := by
  vdec_lift pure_reg addAtom addCFG addHints addIR 2
    (decompiled := add_decompiled, fuel := fun _ => 2)
  intro rb _
  rfl

/-- `vdec_lift pure_reg` with `extract` + custom campaign `AbiSpec` consequence transfer. -/
public theorem vdec_lift_pure_reg_conseq_test (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (hctx : ctx ⊢ CodeAtomLoaded addAtom pl) :
    AbiCallOk onExit (pl.atomAddr addAtom.id) ctx addCustomSpec := by
  vdec_lift pure_reg addAtom addCFG addHints addIR 2
    (extract, prog := addProg, extracted := add_extracted,
     decompiled := add_decompiled,
     ret := fun rb => rb.x0 + rb.x1,
     hpre := fun _ => by dsimp only [addCustomSpec]; exact pure_intro trivial)
  intro rb _
  rfl

/-- Custom read-only campaign `AbiSpec` carrying a read-only byte slice across `addAtom`. -/
@[expose] public def addRoSpec (dq : Dfrac) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre rb := ⌜bs.length = 8⌝ ∗ ptsTo rb.x0 dq bs
  post rb rb' := ⌜rb'.x0 = rb.x0 + rb.x1⌝ ∗ ptsTo rb.x0 dq bs

/-- `vdec_lift pure` with `extract` auto-discharging `hneed`, `hpre`, `hpost` on a custom spec. -/
public theorem vdec_lift_pure_conseq_auto_test (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (dq : Dfrac) (bs : List (BitVec 8))
    (hctx : ctx ⊢ CodeAtomLoaded addAtom pl) :
    AbiCallOk onExit (pl.atomAddr addAtom.id) ctx (addRoSpec dq bs) := by
  vdec_lift pure addAtom addCFG addHints addIR 2
    (extract, prog := addProg, extracted := add_extracted,
     decompiled := add_decompiled,
     pre := fun _ => bs.length = 8,
     ro := fun rb => [(rb.x0, dq, bs)],
     ret := fun rb => rb.x0 + rb.x1)
  intro rb _
  rfl

/-- `add x1, x0, x0; add x0, x0, #1; ret` (2-register `(x0, x1)` return). -/
@[expose] public def pairAtom : CodeAtom := {
  id := { unit := "lmv2", idx := 2 }, debugName := ".text.lmv2_pair"
  bytes := encodeWords [0x8b000001#32, 0x91000400#32, 0xd65f03c0#32]
  relocs := []
}

private def pairCFG : FnMachCFG := {
  entry := 0, symSigs := []
  blocks := [{
    startOff := 0
    insts := [
      { inst := .addSubShift .W64 .ADD (.gpr 1#5) (.gpr 0#5) (.gpr 0#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 1#12 false }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def pairHints : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
  blockIns := [{ spOff := 0, symLocs := calleeSavedLocs, ssaLocs := abiEntryLocs 1 }]
  retRegs := abiRetRegs 2
}

private def pairIR : IRFn := {
  name := "", entry := 0, params := [.i64], retTys := [.i64, .i64], allocas := []
  blocks := [{
    params := [.i64]
    ops := [.pure .add64 [0, 0], .pure (.const64 1#64) [], .pure .add64 [2, 0]]
    term := .ret [0, 2]
  }]
}

private theorem pair_decompiled : checkFnDecompiled pairAtom pairCFG pairHints pairIR = true := by
  decide +kernel

private def pairProg : PureProg := (extractPure pairIR).get (by decide)

private theorem pair_extracted : extractPure pairIR = some pairProg := by
  decide +kernel

@[expose] public def pairCustomSpec : AbiSpec where
  stackNeed := 0
  pre _ := emp
  post rb rb' := ⌜rb'.x0 = rb.x0 + 1#64 ∧ rb'.x1 = rb.x0 + rb.x0⌝

/-- `vdec_lift pure` with `extract, pair_rel` on a custom 2-return `AbiSpec`. -/
public theorem vdec_lift_pure_pairRel_test (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (hctx : ctx ⊢ CodeAtomLoaded pairAtom pl) :
    AbiCallOk onExit (pl.atomAddr pairAtom.id) ctx pairCustomSpec := by
  vdec_lift pure pairAtom pairCFG pairHints pairIR 1
    (extract, pair_rel, prog := pairProg, extracted := pair_extracted,
     decompiled := pair_decompiled,
     ret_rel := fun rb r0 r1 => r0 = rb.x0 + 1#64 ∧ r1 = rb.x0 + rb.x0,
     hpre := fun _ => by dsimp only [pairCustomSpec, regionsOwn]; exact pure_sepConj_intro_left trivial Entails.rfl)
  intro rb _
  exact ⟨rb.x0 + 1#64, rb.x0 + rb.x0, rfl, ⟨rfl, rfl⟩⟩

end PureLiftTests

/-! ## 3. `vdec_lift state` & `vdec_lift state_void` (`extract`, `disjoint`, `sret`) -/

section StateLiftTests

/-- `str x1, [x0]; mov x0, #0; ret`. -/
@[expose] public def storeRetAtom : CodeAtom := {
  id := { unit := "lmv2", idx := 3 }, debugName := ".text.lmv2_store_ret"
  bytes := encodeWords [0xf9000001#32, 0xd2800000#32, 0xd65f03c0#32]
  relocs := []
}

private def storeRetCFG : FnMachCFG := {
  entry := 0, symSigs := []
  blocks := [{
    startOff := 0
    insts := [
      { inst := .str .W64 (.gpr 1#5) (.Offset (.gpr 0#5) 0#64) },
      { inst := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0 }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def storeRetHints : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
  blockIns := [{ spOff := 0, symLocs := calleeSavedLocs, ssaLocs := abiEntryLocs 2 }]
  retRegs := abiRetRegs 1
}

private def storeRetIR : IRFn := {
  name := "", entry := 0, params := [.i64, .i64], retTys := [.i64], allocas := []
  blocks := [{
    params := [.i64, .i64]
    ops := [.store .W64 1 0, .pure (.const64 0#64) []]
    term := .ret [0]
  }]
}

private theorem storeRet_decompiled :
    checkFnDecompiled storeRetAtom storeRetCFG storeRetHints storeRetIR = true := by
  decide +kernel

private def storeRetProg : StateProg := (extractState storeRetIR).get (by decide)

private theorem storeRet_extracted : extractState storeRetIR = some storeRetProg := by
  decide +kernel

@[expose] public def storeRetSpec (oldV : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre rb := ptsTo rb.x0 .full (leBytes64 oldV)
  post rb rb' := ⌜rb'.x0 = 0#64⌝ ∗ ptsTo rb.x0 .full (leBytes64 rb.x1)

private theorem storeRet_eval_eq (symAddr : SymId → BitVec 64) (p v oldV : BitVec 64) :
    evalState storeRetProg symAddr [] [Val.i64 p, Val.i64 v]
      [RWRegion.init p (leBytes64 oldV)] =
      some ([Val.i64 0#64], [RWRegion.init p (leBytes64 v)]) := by
  have hfn : storeRetProg.fn = storeRetIR := extractState_fn storeRet_extracted
  have hfuel : storeRetProg.maxFuel = 1 := by decide
  unfold evalState
  rw [hfn, hfuel]
  simp [storeRetIR, evalStateFuel, evalStateOps, writeRWRegions, writeOptSlice,
    RWRegion.init, leBytes64, Val.as64, envGet, evalPureOp]

/-- `vdec_lift state` with `extract, disjoint` + custom `AbiSpec` consequence transfer. -/
public theorem vdec_lift_state_extract_disjoint_test (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (oldV : BitVec 64)
    (hctx : ctx ⊢ CodeAtomLoaded storeRetAtom pl) :
    AbiCallOk onExit (pl.atomAddr storeRetAtom.id) ctx (storeRetSpec oldV) := by
  vdec_lift state storeRetAtom storeRetCFG storeRetHints storeRetIR 2
    (extract, disjoint, prog := storeRetProg, extracted := storeRet_extracted,
     decompiled := storeRet_decompiled,
     rw_in := fun rb => [RWRegion.init rb.x0 (leBytes64 oldV)],
     ret := fun _ => 0#64,
     rw_out := fun rb => [RWRegion.init rb.x0 (leBytes64 rb.x1)],
     hpre := fun rb => by
       dsimp only [storeRetSpec, rwRegionsOwn, regionsOwn, RWRegion.init]
       refine Entails.trans (ptsTo_to_rwBytesOwn rb.x0 (leBytes64 oldV)) ?_
       exact Entails.trans (pure_sepConj_intro_left trivial Entails.rfl) (by sep_perm),
     hpost := fun rb rb' => by
       dsimp only [storeRetSpec, rwRegionsOwn, regionsOwn, RWRegion.init]
       refine Entails.trans (by sep_perm) ?_
       exact sepConj_mono_right _ (rwBytesOwn_to_ptsTo rb.x0 (leBytes64 rb.x1)))
  intro rb _ _ _
  exact storeRet_eval_eq _ rb.x0 rb.x1 oldV

/-- `str x0, [x8]; ret` (`x8`-`sret` void state function). -/
@[expose] public def sretStoreAtom : CodeAtom := {
  id := { unit := "lmv2", idx := 4 }, debugName := ".text.lmv2_sret_store"
  bytes := encodeWords [0xf9000100#32, 0xd65f03c0#32]
  relocs := []
}

private def sretStoreCFG : FnMachCFG := {
  entry := 0, symSigs := []
  blocks := [{
    startOff := 0
    insts := [{ inst := .str .W64 (.gpr 0#5) (.Offset (.gpr 8#5) 0#64) }]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def sretStoreHints : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
  blockIns := [{ spOff := 0, symLocs := calleeSavedLocs, ssaLocs := abiEntryLocsSret 1 }]
  retRegs := abiRetRegs 0
}

private def sretStoreIR : IRFn := {
  name := "", entry := 0, params := [.i64, .i64], retTys := [], allocas := []
  blocks := [{
    params := [.i64, .i64]
    ops := [.store .W64 1 0]
    term := .ret []
  }]
}

private theorem sretStore_decompiled :
    checkFnDecompiled sretStoreAtom sretStoreCFG sretStoreHints sretStoreIR = true := by
  decide +kernel

private def sretStoreProg : StateProg := (extractState sretStoreIR).get (by decide)

private theorem sretStore_extracted : extractState sretStoreIR = some sretStoreProg := by
  decide +kernel

/-- `vdec_lift state_void` with `extract, sret, disjoint` directly on `stateVoidAbiSpec`. -/
public theorem vdec_lift_state_void_sret_test (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (oldV : BitVec 64)
    (hctx : ctx ⊢ CodeAtomLoaded sretStoreAtom pl) :
    AbiCallOk onExit (pl.atomAddr sretStoreAtom.id) ctx
      (stateVoidAbiSpec 0 (fun _ => True) (fun _ => [])
        (fun rb => [RWRegion.init rb.x8 (leBytes64 oldV)])
        (fun rb => [RWRegion.init rb.x8 (leBytes64 rb.x0)])) := by
  vdec_lift state_void sretStoreAtom sretStoreCFG sretStoreHints sretStoreIR 1
    (extract, sret, disjoint, prog := sretStoreProg, extracted := sretStore_extracted,
     decompiled := sretStore_decompiled)
  intro rb _ _ _
  have hfn : sretStoreProg.fn = sretStoreIR := extractState_fn sretStore_extracted
  have hfuel : sretStoreProg.maxFuel = 1 := by decide
  unfold evalState
  rw [hfn, hfuel]
  simp [sretStoreIR, evalStateFuel, evalStateOps, writeRWRegions, writeOptSlice,
    RWRegion.init, leBytes64, Val.as64, envGet]

end StateLiftTests

/-! ## 4. `vdec_lift ir` & `vdec_lift monadic` v2 (`locs`, `stack`, `refines`, `call_addrs`, `callee_at_offs`) -/

section IrAndMonadicV2Tests

/-- `fmov x0, d0; ret` (FP/SIMD `v0` entry argument). -/
@[expose] public def v0ToX0Atom : CodeAtom := {
  id := { unit := "lmv2", idx := 5 }, debugName := ".text.lmv2_v0_to_x0"
  bytes := encodeWords [0x9e660000#32, 0xd65f03c0#32]
  relocs := []
}

private def v0ToX0CFG : FnMachCFG := {
  entry := 0, symSigs := []
  blocks := [{
    startOff := 0
    insts := [{ inst := .fmovGprVec true 1#2 0#2 6#3 0#5 0#5 }]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def v0Locs : List (Loc × Ty) := [(.vreg 0#5, .v128)]

private def v0ToX0Hints : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
  blockIns := [{ spOff := 0, symLocs := calleeSavedLocs, ssaLocs := v0Locs }]
  retRegs := abiRetRegs 1
}

private def v0ToX0IR : IRFn := {
  name := "", entry := 0, params := [.v128], retTys := [.i64], allocas := []
  blocks := [{
    params := [.v128]
    ops := [.pure .fmov64FromD [0]]
    term := .ret [0]
  }]
}

private theorem v0ToX0_decompiled :
    checkFnDecompiled v0ToX0Atom v0ToX0CFG v0ToX0Hints v0ToX0IR = true := by
  decide +kernel

@[expose] public def v0ToX0Spec : AbiSpec where
  stackNeed := 0
  pre _ := emp
  post rb rb' := ⌜rb'.x0 = rb.simd.v0.truncate 64⌝

/-- `vdec_lift ir` with `locs := v0Locs` lifts a SIMD `v0` entry function. -/
public theorem vdec_lift_ir_locs_test (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (hctx : ctx ⊢ CodeAtomLoaded v0ToX0Atom pl) :
    AbiCallOk onExit (pl.atomAddr v0ToX0Atom.id) ctx v0ToX0Spec := by
  vdec_lift ir v0ToX0Atom v0ToX0CFG v0ToX0Hints v0ToX0IR (1, 1)
    (locs := v0Locs, decompiled := v0ToX0_decompiled)
  intro ab args
  match args with
  | [.v128 v0] =>
    apply irReaches_noAllocas rfl
    ir_enter; ir_steps
    simp only [v0Locs, v0ToX0Spec]
    exact pure_intro rfl
  | [] | [.i64 _] | [.i32 _] | [.flags _] =>
    simp only [abiCallSpecLocs, abiCallPreLocs, packEntryLocVals, v0Locs, Option.elim]
    exact IRReaches.pure_left False.elim
  | a :: b :: rest =>
    cases a <;> (
      simp only [abiCallSpecLocs, abiCallPreLocs, packEntryLocVals, v0Locs, Option.elim]
      exact IRReaches.pure_left False.elim)

/-- `vdec_lift monadic` with `locs := v0Locs` lifts the same SIMD `v0` entry function. -/
public theorem vdec_lift_monadic_locs_test (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (hctx : ctx ⊢ CodeAtomLoaded v0ToX0Atom pl) :
    AbiCallOk onExit (pl.atomAddr v0ToX0Atom.id) ctx v0ToX0Spec := by
  vdec_lift monadic v0ToX0Atom v0ToX0CFG v0ToX0Hints v0ToX0IR (1, 1)
    (locs := v0Locs, fuel := fun _ => 2, decompiled := v0ToX0_decompiled)
  intro rb ab
  simp only [evalMonadicFuel, v0ToX0IR, v0Locs,
    readEntryLocVals, MachineRegs.readVReg128,
    v0ToX0Spec, abiCallPostLocs, regsOfEntryLocVals, packEntryLocVals, Option.getD,
    MachineRegs.writeVReg128]
  exact mprog_ret_frame (pure_intro rfl)

private theorem add_typed_refines (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (x0 x1 : BitVec 64) :
    MProgTypedRefines (MProg.ret [Val.i64 (x0 + x1)])
      (evalMonadicFuel addIR symAddr ab 4 0 [Val.i64 x0, Val.i64 x1]) := by
  exact MProgTypedRefines.of_eq (by
    simp [evalMonadicFuel, addIR, evalMonadicOps, evalPureOp, envGetList, envGet, Val.as64])

/-- `vdec_lift monadic` with `refines := add_typed_refines` composes `MProgOk.of_typedRefines`
    and automatically cleans empty-alloca scaffolding (`allocaTailPost`, `allocasToRWRegions`,
    `allocaTailReclaim`, `allocasUninit`, `List.nil_append`, `sepConj_emp`). -/
public theorem vdec_lift_monadic_refines_test (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (hctx : ctx ⊢ CodeAtomLoaded addAtom pl) :
    AbiCallOk onExit (pl.atomAddr addAtom.id) ctx
      (AbiSpec.mk 0 (fun _ => emp) (fun rb rb' => ⌜rb'.x0 = rb.x0 + rb.x1⌝)) := by
  vdec_lift monadic addAtom addCFG addHints addIR (2, 1)
    (fuel := fun _ => 4, decompiled := add_decompiled, refines := add_typed_refines)
  intro rb ab
  -- Confirm `allocaTailPost`, `allocasToRWRegions`, `allocaTailReclaim`, `allocasUninit`,
  -- `List.nil_append`, and `sepConj_emp` are already completely simplified away!
  show MProgOk _ []
    (fun rv => abiCallPost (AbiSpec.mk 0 (fun _ => emp) (fun rb rb' => ⌜rb'.x0 = rb.x0 + rb.x1⌝))
      [.i64 rb.x0, .i64 rb.x1] 1 rv)
    (MProg.ret [Val.i64 (rb.x0 + rb.x1)]) [] emp
    (fun rv _ => abiCallPost (AbiSpec.mk 0 (fun _ => emp) (fun rb rb' => ⌜rb'.x0 = rb.x0 + rb.x1⌝))
      [.i64 rb.x0, .i64 rb.x1] 1 rv)
    none
  simp only [abiCallPost, regsOfArgs]
  exact mprog_ret_frame (pure_intro rfl)

/-- `sub sp, sp, #16; add sp, sp, #16; ret` (16-byte stack alloca, testing non-empty alloca preservation). -/
@[expose] public def alloca16IdAtom : CodeAtom := {
  id := { unit := "lmv2", idx := 8 }, debugName := ".text.lmv2_alloca16_id"
  bytes := encodeWords [0xd10043ff#32, 0x910043ff#32, 0xd65f03c0#32]
  relocs := []
}

private def alloca16IdCFG : FnMachCFG := {
  entry := 0, symSigs := []
  blocks := [{
    startOff := 0
    insts := [
      { inst := .addSubImm .W64 .SUB .sp .sp 16#12 false },
      { inst := .addSubImm .W64 .ADD .sp .sp 16#12 false }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def alloca16IdHints : FnHints := {
  layout := { frameSize := 16, maxCalleeStack := 0, regions := [.alloca 0 0 16] }
  blockIns := [{ spOff := 0, symLocs := calleeSavedLocs, ssaLocs := abiEntryLocs 1 }]
  retRegs := abiRetRegs 1
}

private def alloca16IdIR : IRFn := {
  name := "", entry := 0, params := [.i64], retTys := [.i64], allocas := [16]
  blocks := [{ params := [.i64], ops := [], term := .ret [0] }]
}

private theorem alloca16Id_decompiled :
    checkFnDecompiled alloca16IdAtom alloca16IdCFG alloca16IdHints alloca16IdIR = true := by
  decide +kernel

/-- `vdec_lift monadic` strips `++ []` on a non-empty-alloca function without disturbing
    `allocaTailPost`, `allocasToRWRegions`, `allocaTailReclaim`, or `allocasUninit`. -/
public theorem vdec_lift_monadic_nonempty_alloca_preserved_test
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (hctx : ctx ⊢ CodeAtomLoaded alloca16IdAtom pl) :
    AbiCallOk onExit (pl.atomAddr alloca16IdAtom.id) ctx
      (AbiSpec.mk 16 (fun _ => emp) (fun rb rb' => ⌜rb'.x0 = rb.x0⌝)) := by
  vdec_lift monadic alloca16IdAtom alloca16IdCFG alloca16IdHints alloca16IdIR (1, 1)
    (fuel := fun _ => 2, decompiled := alloca16Id_decompiled)
  intro rb ab
  -- `++ []` was cleaned, while non-empty `allocasToRWRegions`, `allocasUninit`,
  -- `allocaTailPost`, and `allocaTailReclaim` remain intact.
  show MProgOk _ []
    (allocaTailPost ab alloca16IdIR.allocas
      (abiCallPost (AbiSpec.mk 16 (fun _ => emp) (fun rb rb' => ⌜rb'.x0 = rb.x0⌝))
        [.i64 rb.x0] 1))
    (evalMonadicFuel alloca16IdIR _ ab 2 0 [.i64 rb.x0])
    (allocasToRWRegions ab alloca16IdIR.allocas 0)
    emp
    (fun rv _ =>
      abiCallPost (AbiSpec.mk 16 (fun _ => emp) (fun rb rb' => ⌜rb'.x0 = rb.x0⌝))
        [.i64 rb.x0] 1 rv ∗
      allocasUninit ab alloca16IdIR.allocas 0)
    (allocaTailReclaim ab alloca16IdIR.allocas)
  simp only [evalMonadicFuel, alloca16IdIR, abiCallPost, regsOfArgs]
  exact mprog_ret_alloca (allocas := [16]) ⟨rfl, rfl, trivial⟩ (pure_intro rfl)

/-- `ldr x8, [sp, #0]; add x0, x0, x8; ret` (9-argument function with 1 incoming caller stack arg). -/
@[expose] public def stack9Atom : CodeAtom := {
  id := { unit := "lmv2", idx := 6 }, debugName := ".text.lmv2_stack9"
  bytes := encodeWords [0xf94003e8#32, 0x8b080000#32, 0xd65f03c0#32]
  relocs := []
}

private def stack9CFG : FnMachCFG := {
  entry := 0, symSigs := []
  blocks := [{
    startOff := 0
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset .sp 0#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 8#5) .LSL 0 }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def stack9Hints : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 0, regions := [], stackArgsBytes := 8 }
  blockIns := [{ spOff := 0, symLocs := calleeSavedLocs, ssaLocs := abiEntryLocsStack 8 1 }]
  retRegs := abiRetRegs 1
}

private def stack9IR : IRFn := {
  name := "", entry := 0
  params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64]
  retTys := [.i64], allocas := []
  blocks := [{
    params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64]
    ops := [.pure .add64 [8, 0]]
    term := .ret [0]
  }]
}

private theorem stack9_decompiled :
    checkFnDecompiled stack9Atom stack9CFG stack9Hints stack9IR = true := by
  decide +kernel

@[expose] public def stack9Spec (a8 : BitVec 64) (dq : Dfrac) : AbiSpec where
  stackNeed := 0
  pre rb := ptsToU64 rb.sp dq a8
  post rb rb' := ⌜rb'.x0 = rb.x0 + a8⌝ ∗ ptsToU64 rb.sp dq a8

private def stack9IrSpec : IRCallSpec :=
  irCallSpecI64 9 1 (fun _ => emp) fun xs rs =>
    match xs, rs with
    | [a0, _, _, _, _, _, _, _, a8], [r0] => ⌜r0 = a0 + a8⌝
    | _, _ => ⌜False⌝

/-- `vdec_lift ir` with `stack := [a8], stack_dq := dq` lifts an incoming stack-arg function. -/
public theorem vdec_lift_ir_stack_test (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (a8 : BitVec 64) (dq : Dfrac)
    (hctx : ctx ⊢ CodeAtomLoaded stack9Atom pl) :
    AbiCallOk onExit (pl.atomAddr stack9Atom.id) ctx (stack9Spec a8 dq) := by
  vdec_lift ir stack9Atom stack9CFG stack9Hints stack9IR (9, 1)
    (stack := [a8], stack_dq := dq, ir_spec := stack9IrSpec, decompiled := stack9_decompiled)
  · intro rb0
    have hu : unpackI64Args 9 (readEntryLocValsStack rb0 [a8] (abiEntryLocsStack 8 1)) =
        some [rb0.x0, rb0.x1, rb0.x2, rb0.x3, rb0.x4, rb0.x5, rb0.x6, rb0.x7, a8] :=
      unpackI64Args_readEntryLocValsStack_abi8 rb0 [a8]
    dsimp only [stack9Spec, stack9IrSpec, irCallSpecI64]
    rw [hu, stackArgsOwn_singleton]
    simp only [Option.elim, sepConj_emp]
    exact Entails.rfl
  · intro rb0 rb' _
    have hu : unpackI64Args 9 (readEntryLocValsStack rb0 [a8] (abiEntryLocsStack 8 1)) =
        some [rb0.x0, rb0.x1, rb0.x2, rb0.x3, rb0.x4, rb0.x5, rb0.x6, rb0.x7, a8] :=
      unpackI64Args_readEntryLocValsStack_abi8 rb0 [a8]
    dsimp only [stack9Spec, stack9IrSpec, irCallSpecI64]
    rw [hu, unpackI64Args_readCallRetVals_1, stackArgsOwn_singleton]
    dsimp only
    sep_perm
  · refine irFnOk_i64Args fun _ xs hlen => ?_
    rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8', _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      try simp at hlen
    ir_enter
    simp only [irCallSpecI64, List.map, unpackI64Args, Option.map, stack9IR]
    exact sepPure_intro rfl (Entails.of_eq (emp_sepConj _))

/-- `stp x29, x30, [sp, #-16]!; bl foo; ldp x29, x30, [sp], #16; ret` for `callee_at_offs` +
    `call_addrs := [...]` testing. -/
@[expose] public def callFooAtom : CodeAtom := {
  id := { unit := "lmv2", idx := 7 }, debugName := ".text.lmv2_call_foo"
  bytes := encodeWords [0xa9bf7bfd#32, 0x94000000#32, 0xa8c17bfd#32, 0xd65f03c0#32]
  relocs := [{ offset := 4, kind := .call26, target := .sym "foo" false, addend := 0 }]
}

private def callFooCFG : FnMachCFG := {
  entry := 0, symSigs := [(.sym "foo" false, 1, 1)]
  blocks := [{
    startOff := 0
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (BitVec.ofInt 64 (-16))) },
      { inst := .bl 0#64, reloc := .call26 0 (.sym "foo" false) 1 1 },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 16#64) }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def callFooHints : FnHints := {
  layout := { frameSize := 16, maxCalleeStack := 0, regions := [.slot 0 0 8, .slot 1 8 8] }
  blockIns := [{ spOff := 0, symLocs := calleeSavedLocs, ssaLocs := abiEntryLocs 1 }]
  retRegs := abiRetRegs 1
}

private def callFooIR : IRFn := {
  name := "", entry := 0, params := [.i64], retTys := [.i64], allocas := []
  blocks := [{
    params := [.i64]
    ops := [.call 0 [0] 1]
    term := .ret [0]
  }]
}

private theorem callFoo_decompiled :
    checkFnDecompiled callFooAtom callFooCFG callFooHints callFooIR = true := by
  decide +kernel

@[expose] public def fooSpec : AbiSpec where
  stackNeed := 0
  pre _ := emp
  post rb rb' := ⌜rb'.x0 = rb.x0 + 1#64⌝

@[expose] public def callFooSpec : AbiSpec where
  stackNeed := 16
  pre _ := emp
  post rb rb' := ⌜rb'.x0 = rb.x0 + 1#64⌝

/-- `vdec_lift ir` with `call_addrs := [...]` and `callee_at_offs [4]` (zero manual `rcases`!). -/
public theorem vdec_lift_ir_call_addrs_and_callee_at_offs_test
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded callFooAtom pl)
    (hven4 : pl.veneerAt callFooAtom.id 4 = none)
    (hfoo : AbiCallOk onExit (pl.symAddr "foo") ctx fooSpec) :
    AbiCallOk onExit (pl.atomAddr callFooAtom.id) ctx callFooSpec := by
  vdec_lift ir callFooAtom callFooCFG callFooHints callFooIR (1, 1)
    (callees := calleeEnvOfListWithAddr pl callFooCFG.symSigs
       [fun s => s = abiCallSpec 1 1 fooSpec] (fun _ _ => False),
     call_addrs := [callee_at_offs [4] fun _ hs => ⟨fooSpec, hs, {}, Nat.le_refl _, hfoo⟩],
     decompiled := callFoo_decompiled)
  intro ab x0
  apply irReaches_noAllocas rfl
  ir_enter
  ir_call (abiCallSpec 1 1 fooSpec) with r0
  ir_steps; ir_abi_simp
  exact pure_sepConj_elim_left fun hr0 => pure_intro hr0

/-- `callee_at_offs` with explicit `using [hven4]` list witness. -/
public theorem vdec_lift_ir_callee_at_offs_using_test
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded callFooAtom pl)
    (hven4 : pl.veneerAt callFooAtom.id 4 = none)
    (hfoo : AbiCallOk onExit (pl.symAddr "foo") ctx fooSpec) :
    AbiCallOk onExit (pl.atomAddr callFooAtom.id) ctx callFooSpec := by
  vdec_lift ir callFooAtom callFooCFG callFooHints callFooIR (1, 1)
    (callees := calleeEnvOfList pl callFooCFG.symSigs [fun s => s = abiCallSpec 1 1 fooSpec],
     callee_entries := [callee_at_offs [4] using [hven4] fun _ hs => ⟨fooSpec, hs, {}, Nat.le_refl _, hfoo⟩],
     decompiled := callFoo_decompiled)
  intro ab x0
  apply irReaches_noAllocas rfl
  ir_enter
  ir_call (abiCallSpec 1 1 fooSpec) with r0
  ir_steps; ir_abi_simp
  exact pure_sepConj_elim_left fun hr0 => pure_intro hr0

/--
error: vdec_lift ir: option `refines` is only supported by `vdec_lift monadic`
-/
#guard_msgs (substring := true) in
example (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded addAtom pl) :
    AbiCallOk onExit (pl.atomAddr addAtom.id) ctx addCustomSpec := by
  vdec_lift ir addAtom addCFG addHints addIR (2, 1)
    (decompiled := add_decompiled, refines := add_typed_refines)

/--
error: vdec_lift monadic: option `stack` is only supported by `vdec_lift ir`
-/
#guard_msgs (substring := true) in
example (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded addAtom pl) :
    AbiCallOk onExit (pl.atomAddr addAtom.id) ctx addCustomSpec := by
  vdec_lift monadic addAtom addCFG addHints addIR (2, 1)
    (decompiled := add_decompiled, stack := [])

/-- `vdec_lift monadic` automatically discharges `hctx` via `Entails.rfl` when `ctx` is literally
    `CodeAtomLoaded atom pl` (no `hctx` hypothesis required!). -/
public theorem vdec_lift_monadic_default_hctx_rfl_test
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr addAtom.id) (CodeAtomLoaded addAtom pl)
      (AbiSpec.mk 0 (fun _ => emp) (fun rb rb' => ⌜rb'.x0 = rb.x0 + rb.x1⌝)) := by
  vdec_lift monadic addAtom addCFG addHints addIR (2, 1)
    (fuel := fun _ => 4, decompiled := add_decompiled, refines := add_typed_refines)
  intro rb ab
  simp only [abiCallPost, regsOfArgs]
  exact mprog_ret_frame (pure_intro rfl)

/-- `vdec_lift monadic` with `ctx, va, materialized` (and `alloca_va_materialized`) dispatches to
    `liftFnAtom_monadic_sound_ctx_alloca_va_materialized`, working even on leaf functions with
    `maxCalleeStack = 0` and an alloca at `sp + 0` (plus `hctx := Entails.rfl`!). -/
public theorem vdec_lift_monadic_ctx_va_materialized_test
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr alloca16IdAtom.id) (CodeAtomLoaded alloca16IdAtom pl)
      (AbiSpec.mk 16 (fun _ => emp) (fun rb rb' => ⌜rb'.x0 = rb.x0⌝)) := by
  vdec_lift monadic alloca16IdAtom alloca16IdCFG alloca16IdHints alloca16IdIR (1, 1)
    (ctx, va, materialized,
     frame := fun _ => emp,
     fuel := fun _ => 2,
     decompiled := alloca16Id_decompiled,
     hpre := fun _ => Entails.trans (sepConj_elim_right _ _)
       (Entails.trans (Entails.of_eq (by simp [rwRegionsOwn, regionsOwn])) (bupd_intro _)))
  intro rb ab bss _hva hbss _hdisj
  simp only [evalMonadicFuel, alloca16IdIR, abiCallPost, regsOfArgs]
  rcases bss with _ | ⟨bs0, _ | _⟩
  · cases hbss
  · have hlen0 : bs0.length = 16 := hbss.1
    refine MProgOk.ret ?_
    simp only [allocasInitToRWRegions, rwRegionsOwn, regionsOwn, allocasUninit, sepConj_emp]
    have huninit := rwBytesOwn_to_ptsToUninit (ab 0) (bs0.map some)
    rw [List.length_map, hlen0] at huninit
    exact Entails.trans huninit (bupd_mono (pure_sepConj_intro_left rfl Entails.rfl))
  · cases hbss.2

/-- `vdec_lift monadic` with explicit `hneed` and `honly` overrides (e.g. symbolic `mcs`). -/
public theorem vdec_lift_monadic_hneed_honly_test
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (extra : Nat)
    (hspecNeed : (16 + extra) = 16 + extra) :
    AbiCallOk onExit (pl.atomAddr alloca16IdAtom.id) (CodeAtomLoaded alloca16IdAtom pl)
      (AbiSpec.mk (16 + extra) (fun _ => emp) (fun rb rb' => ⌜rb'.x0 = rb.x0⌝)) := by
  vdec_lift monadic alloca16IdAtom alloca16IdCFG alloca16IdHints alloca16IdIR (1, 1)
    (va, mcs := extra, fuel := fun _ => 2, decompiled := alloca16Id_decompiled,
     hneed := hspecNeed, honly := ⟨fun _ => rfl, fun _ _ => rfl⟩)
  intro rb ab _hva _hdisj
  simp only [evalMonadicFuel, alloca16IdIR, abiCallPost, regsOfArgs]
  exact mprog_ret_alloca (allocas := [16]) ⟨rfl, rfl, trivial⟩ (pure_intro rfl)

end IrAndMonadicV2Tests

/-! ## 5. Strict Axiom Audits -/

/-- info: 'VDec.Testing.LiftMacroV2.simpleAbiSpec_frameX16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms simpleAbiSpec_frameX16

/-- info: 'VDec.Testing.LiftMacroV2.myParamSpec_frameX30' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms myParamSpec_frameX30

/-- info: 'VDec.Testing.LiftMacroV2.vdec_lift_pure_conseq_auto_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms vdec_lift_pure_conseq_auto_test

/--
info: 'VDec.Testing.LiftMacroV2.vdec_lift_state_extract_disjoint_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms vdec_lift_state_extract_disjoint_test

/-- info: 'VDec.Testing.LiftMacroV2.vdec_lift_monadic_refines_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms vdec_lift_monadic_refines_test

end VDec.Testing.LiftMacroV2
