/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Extract.StateBridge
import ProofLib.Pure.Slice
import ProofLib.Sep.Tactics

/-!
# End-to-End & Negative Regression Tests for `VDec.Extract.State` (`ProofLib.Testing.VDec.StateExtractTests`)

Exercises the full verified state-passing read-write decompilation-into-logic pipeline with
**zero manual IR proof lines**:
1. Acyclic `1` RO + `1` conditional uninit→init RW (`H16` store on success, untouched `ptsToUninit`
   on failure), verified end-to-end with `extractState` / `liftFnAtom_extractState_sound` /
   `abiCallOk_of_state_spec_conseq`.
2. Acyclic `2` disjoint RW regions + `1` RO region void function (`stateVoidAbiSpec`,
   `liftFnAtom_extractState_void_sound`, and `abiCallOk_of_stateVoid_spec_conseq_ctx` pulling RO
   data directly from persistent `ctx`).
3. Cyclic fuel-indexed initialized R+W byte loop (`evalStateFuel_sound` + `liftFnAtom_state_void_sound`
   + `stateVoidAbiSpec`), updating a byte buffer in place (`bs.map (· + 1#8)`).
4. `#print axioms` `#guard_msgs` pinning `evalStateFuel_sound`, `extractState_sound`,
   `liftFnAtom_state_sound`, `liftFnAtom_state_void_sound`, `liftFnAtom_extractState_sound`,
   `liftFnAtom_extractState_void_sound`, and end-to-end theorems strictly to
   `[propext, Classical.choice, Quot.sound]`.
5. Negative `#guard_msgs` tests: straddling read, straddling write, RO-targeted write, uninitialized
   RW read, OOB read/write, and `extractState` rejecting `.allocaAddr`, `.call`, and cyclic CFGs.
-/

public section

set_option autoImplicit false

namespace VDec.Testing

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VDec.IR VDec.Lift VDec.Extract

private def stateCalleeSymLocs : List (Loc × SymVal) :=
  CalleeReg.all.map (fun c => (.gpr c.toIdx, .savedCallee c))

/-! ## Test 1: Acyclic 1 RO + 1 Conditional Uninit→Init RW (`H16` Store on Success) -/

private def condStoreH16Bytes : List (BitVec 8) :=
  leBytes32 0x39400002#32 ++ -- ldrb w2, [x0, #0]
  leBytes32 0x7100285f#32 ++ -- cmp w2, #10
  leBytes32 0x54000082#32 ++ -- b.hs #16 (off 8 -> 24)
  leBytes32 0x79000022#32 ++ -- strh w2, [x1, #0]
  leBytes32 0xd2800020#32 ++ -- mov x0, #1
  leBytes32 0xd65f03c0#32 ++ -- ret
  leBytes32 0xd2800000#32 ++ -- mov x0, #0
  leBytes32 0xd65f03c0#32    -- ret

def condStoreH16Atom : CodeAtom := {
  id := ⟨"state_extract_test", 1⟩
  debugName := "cond_store_h16"
  align := 4
  bytes := condStoreH16Bytes
  relocs := []
}

private def condStoreH16Cfg : FnMachCFG := {
  entry := 0, symSigs := []
  blocks := [
    { startOff := 0
      insts := [
        { inst := .ldr .W32 .B8 false (.gpr 2#5) (.Offset (.gpr 0#5) 0#64) },
        { inst := .addSubImm .W32 .SUBS .xzr (.gpr 2#5) 10#12 false }
      ]
      term := some { inst := .bCond .CS 16#64 } },
    { startOff := 12
      insts := [
        { inst := .str .H16 (.gpr 2#5) (.Offset (.gpr 1#5) 0#64) },
        { inst := .moveWide .W64 .MOVZ (.gpr 0#5) 1#16 0 }
      ]
      term := some { inst := .ret (.gpr 30#5) } },
    { startOff := 24
      insts := [{ inst := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0 }]
      term := some { inst := .ret (.gpr 30#5) } }
  ]
}

private def condStoreH16Hints : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
  blockIns := [
    { spOff := 0, symLocs := stateCalleeSymLocs,
      ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)] },
    { spOff := 0, symLocs := stateCalleeSymLocs,
      ssaLocs := [(.gpr 1#5, .i64), (.gpr 2#5, .i64)] },
    { spOff := 0, symLocs := stateCalleeSymLocs,
      ssaLocs := [] }
  ]
  retRegs := [(.gpr 0#5, .i64)]
}

private def condStoreH16IR : IRFn := {
  name := ""
  entry := 0
  params := [.i64, .i64]
  retTys := [.i64]
  allocas := []
  blocks := [
    { params := [.i64, .i64]
      ops := [
        .load .B8 false false 1,
        .pure (.const32 10#32) [],
        .pure .sub32 [1, 0],
        .pure .subFlags32 [2, 1],
        .pure .zext32to64 [3]
      ]
      term := .condBr (.flags .CS 1) 2 [] 1 [5, 0] },
    { params := [.i64, .i64]
      ops := [
        .pure .trunc64to32 [0],
        .store .H16 2 0,
        .pure (.const64 1#64) []
      ]
      term := .ret [0] },
    { params := []
      ops := [.pure (.const64 0#64) []]
      term := .ret [0] }
  ]
}

private def condStoreH16Prog : StateProg :=
  { fn := condStoreH16IR, maxFuel := 3 }

private theorem condStoreH16_decompiled_ok :
    checkFnDecompiled condStoreH16Atom condStoreH16Cfg condStoreH16Hints condStoreH16IR = true := by
  decide +kernel

private theorem condStoreH16_extracted_ok :
    extractState condStoreH16IR = some condStoreH16Prog := by
  decide +kernel

/-- Pure output-region model for `condStoreH16`: writes `leBytes16 (b.zeroExtend 16)` when
    `b < 10#8`, and leaves the 2-byte slot uninitialized otherwise. -/
def condStoreH16RwOut (dst : BitVec 64) (b : BitVec 8) : List RWRegion :=
  if b < 10#8 then
    [RWRegion.init dst (leBytes16 (b.zeroExtend 16))]
  else
    [RWRegion.uninit dst 2]

def condStoreH16Ret (b : BitVec 8) : BitVec 64 :=
  if b < 10#8 then 1#64 else 0#64

private theorem condStoreH16_eval_eq (symAddr : SymId → BitVec 64)
    (src dst : BitVec 64) (b : BitVec 8)
    (hdisj : ¬ ((src - dst).toNat + 1 ≤ 2)) :
    evalState condStoreH16Prog symAddr [(src, [b])] [.i64 src, .i64 dst] [RWRegion.uninit dst 2] =
      some ([.i64 (condStoreH16Ret b)], condStoreH16RwOut dst b) := by
  have hread : readStateMem [(src, [b])] [RWRegion.uninit dst 2] src .B8 = some [b] := by
    unfold readStateMem readRWRegions RWRegion.uninit
    simp only [MemWidth.bytes, List.length_replicate]
    rw [ite_eq_right (fun hc => hdisj (of_decide_eq_true hc))]
    simp [readRWRegions, readMemRegions, AtomSep.Pure.readSlice]
  have hwrite :
      writeRWRegions [RWRegion.uninit dst 2] dst
        (leBytes16 (((((b.zeroExtend 32).zeroExtend 64).truncate 32).truncate 16))) =
      some [RWRegion.init dst (leBytes16 (b.zeroExtend 16))] := by
    have htrunc : (((b.zeroExtend 32).zeroExtend 64).truncate 32).truncate 16 = b.zeroExtend 16 := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide : 2 ^ 8 < 2 ^ 16))]
    rw [htrunc]
    simp [writeRWRegions, RWRegion.uninit, RWRegion.init, writeOptSlice, leBytes16]
  have hcs : ConditionHolds .CS (subPState (b.zeroExtend 32) 10#32) = decide (¬ (b < 10#8)) := by
    have hb32 : b.toNat < 2 ^ 32 := Nat.lt_trans b.isLt (by decide)
    simp [ConditionHolds, subPState_c, BitVec.le_def, BitVec.lt_def, Nat.mod_eq_of_lt hb32]
  dsimp only [condStoreH16Prog, condStoreH16IR, condStoreH16Ret, condStoreH16RwOut]
  ir_state_extract_eq
  rw [hread]
  ir_state_extract_eq
  simp only [List.headD_cons, hcs]
  by_cases hlt : b < 10#8
  · simp only [hlt, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [hwrite]
  · simp only [hlt, not_false_eq_true, decide_true, ↓reduceIte]

theorem condStoreH16_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (dq : Dfrac) (b : BitVec 8)
    (hctx : ctx ⊢ CodeAtomLoaded condStoreH16Atom pl) :
    AbiCallOk onExit (pl.atomAddr condStoreH16Atom.id) ctx
      (stateAbiSpec 0
        (fun rb => ¬ ((rb.x0 - rb.x1).toNat + 1 ≤ 2))
        (fun rb => [(rb.x0, dq, [b])])
        (fun rb => [RWRegion.uninit rb.x1 2])
        (fun _ => condStoreH16Ret b)
        (fun rb => condStoreH16RwOut rb.x1 b)) :=
  liftFnAtom_extractState_sound
    condStoreH16Atom condStoreH16Cfg condStoreH16Hints condStoreH16IR condStoreH16Prog 2
    (fun rb => ¬ ((rb.x0 - rb.x1).toNat + 1 ≤ 2))
    (fun rb => [(rb.x0, dq, [b])])
    (fun rb => [RWRegion.uninit rb.x1 2])
    (fun _ => condStoreH16Ret b)
    (fun rb => condStoreH16RwOut rb.x1 b)
    hctx condStoreH16_decompiled_ok (by decide +kernel) rfl rfl rfl
    condStoreH16_extracted_ok {}
    (fun rb hdisj =>
      condStoreH16_eval_eq (symAddrOfSigs pl condStoreH16Cfg.symSigs) rb.x0 rb.x1 b hdisj)

/-- Custom campaign `AbiSpec` with zero explicit disjointness assumptions in `pre` and a
    conditional initialized-vs-uninitialized postcondition. -/
def condStoreH16CustomSpec (dq : Dfrac) (b : BitVec 8) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ptsTo rb.x0 dq [b] ∗ ptsToUninit rb.x1 2
  post := fun rb rb' =>
    ⌜rb'.x0 = condStoreH16Ret b⌝ ∗
    ptsTo rb.x0 dq [b] ∗
    (if b < 10#8 then ptsTo rb.x1 .full (leBytes16 (b.zeroExtend 16))
     else ptsToUninit rb.x1 2)

theorem condStoreH16_custom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (dq : Dfrac) (b : BitVec 8)
    (hctx : ctx ⊢ CodeAtomLoaded condStoreH16Atom pl) :
    AbiCallOk onExit (pl.atomAddr condStoreH16Atom.id) ctx (condStoreH16CustomSpec dq b) :=
  abiCallOk_of_state_spec_conseq
    (Nat.le_refl _)
    (fun rb => by
      dsimp only [condStoreH16CustomSpec, rwRegionsOwn, regionsOwn, RWRegion.uninit]
      have hconv :
          (ptsTo rb.x0 dq [b] ∗ ptsToUninit rb.x1 2) ⊢
            (rwBytesOwn rb.x1 (List.replicate 2 none) ∗ ptsTo rb.x0 dq [b]) :=
        Entails.trans (sepConj_mono_right _ (ptsToUninit_to_rwBytesOwn rb.x1 2)) (by sep_perm)
      refine Entails.trans hconv ?_
      refine Entails.trans (assert_pure_left (rwBytesOwn_ptsTo_noOverlap rb.x1 _ rb.x0 dq [b])) ?_
      apply pure_sepConj_elim_left; intro hno
      have hdisj : ¬ ((rb.x0 - rb.x1).toNat + 1 ≤ 2) := by
        simpa using hno 0 1 (by omega) (by simp)
      refine pure_sepConj_intro_left hdisj ?_
      sep_perm)
    (fun rb rb' => by
      dsimp only [condStoreH16CustomSpec, condStoreH16RwOut, rwRegionsOwn, regionsOwn]
      by_cases hlt : b < 10#8
      · simp only [hlt, ↓reduceIte, RWRegion.init, rwRegionsOwn]
        exact Entails.trans
          (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_left _
            (rwBytesOwn_to_ptsTo rb.x1 (leBytes16 (b.zeroExtend 16))))))
          (by sep_perm)
      · simp only [hlt, ↓reduceIte, RWRegion.uninit, rwRegionsOwn]
        exact Entails.trans
          (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_left _
            (rwBytesOwn_to_ptsToUninit_exact rb.x1 2))))
          (by sep_perm))
    (condStoreH16_atom_ok onExit pl ctx dq b hctx)

/-! ## Test 2: Acyclic Multi-RW (`2` Disjoint RW + `1` RO in `ctx`) Void Function -/

private def multiRwVoidBytes : List (BitVec 8) :=
  leBytes32 0x39400003#32 ++ -- ldrb w3, [x0, #0]
  leBytes32 0x79000023#32 ++ -- strh w3, [x1, #0]
  leBytes32 0x39000043#32 ++ -- strb w3, [x2, #0]
  leBytes32 0xd65f03c0#32    -- ret

def multiRwVoidAtom : CodeAtom := {
  id := ⟨"state_extract_test", 2⟩
  debugName := "multi_rw_void"
  align := 4
  bytes := multiRwVoidBytes
  relocs := []
}

private def multiRwVoidCfg : FnMachCFG := {
  entry := 0, symSigs := []
  blocks := [{
    startOff := 0
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 3#5) (.Offset (.gpr 0#5) 0#64) },
      { inst := .str .H16 (.gpr 3#5) (.Offset (.gpr 1#5) 0#64) },
      { inst := .str .B8 (.gpr 3#5) (.Offset (.gpr 2#5) 0#64) }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def multiRwVoidHints : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
  blockIns := [{
    spOff := 0, symLocs := stateCalleeSymLocs,
    ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)]
  }]
  retRegs := []
}

private def multiRwVoidIR : IRFn := {
  name := ""
  entry := 0
  params := [.i64, .i64, .i64]
  retTys := []
  allocas := []
  blocks := [{
    params := [.i64, .i64, .i64]
    ops := [
      .load .B8 false false 2,
      .store .H16 2 0,
      .store .B8 1 0
    ]
    term := .ret []
  }]
}

private def multiRwVoidProg : StateProg :=
  { fn := multiRwVoidIR, maxFuel := 1 }

private theorem multiRwVoid_decompiled_ok :
    checkFnDecompiled multiRwVoidAtom multiRwVoidCfg multiRwVoidHints multiRwVoidIR = true := by
  decide +kernel

private theorem multiRwVoid_extracted_ok :
    extractState multiRwVoidIR = some multiRwVoidProg := by
  decide +kernel

/-- Shallow extracted view exercising the `O(1)`-kernel-step `ir_state_blk_*` TV macros
    (`ir_state_blk_ops`, `ir_state_blk_load`, `ir_state_blk_store`, `ir_state_blk_ret`). -/
private def multiRwVoid_ir_0 : BasicBlock := {
  params := [.i64, .i64, .i64]
  ops := [
    .load .B8 false false 2,
    .store .H16 2 0,
    .store .B8 1 0
  ]
  term := .ret []
}

private def multiRwVoidShallow (ro : List ReadRegion) (p0 p1 p2 : BitVec 64)
    (rw : List RWRegion) : Option (List RWRegion) := do
  let bs3 ← readStateMem ro rw p0 .B8
  let v3 : BitVec 32 := (bs3.headD 0#8).zeroExtend 32
  let rw ← writeRWRegions rw p1 (Arm64.leBytes16 (v3.truncate 16))
  let rw ← writeRWRegions rw p2 [v3.truncate 8]
  some rw

private theorem multiRwVoidShallow_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion)
    (fuel : Nat) (p0 p1 p2 : BitVec 64) (rw : List RWRegion) :
    evalStateFuel multiRwVoidIR symAddr ro (fuel + 1) 0 [.i64 p0, .i64 p1, .i64 p2] rw =
      (multiRwVoidShallow ro p0 p1 p2 rw).map (fun rw' => ([], rw')) := by
  rw [evalStateFuel_succ_blk (blk := multiRwVoid_ir_0) rfl]
  dsimp only [multiRwVoid_ir_0, multiRwVoidShallow]
  ir_state_blk_ops
  ir_state_blk_load
  ir_state_blk_store
  ir_state_blk_store
  ir_state_blk_ret

private theorem multiRwVoid_eval_eq (symAddr : SymId → BitVec 64)
    (roAddr out1 out2 : BitVec 64) (b : BitVec 8)
    (hro1 : ¬ ((roAddr - out1).toNat + 1 ≤ 2))
    (hro2 : ¬ ((roAddr - out2).toNat + 1 ≤ 1))
    (h12 : ¬ ((out2 - out1).toNat + 1 ≤ 2)) :
    evalState multiRwVoidProg symAddr [(roAddr, [b])]
      [.i64 roAddr, .i64 out1, .i64 out2]
      [RWRegion.uninit out1 2, RWRegion.uninit out2 1] =
      some ([], [RWRegion.init out1 (leBytes16 (b.zeroExtend 16)), RWRegion.init out2 [b]]) := by
  have hread : readStateMem [(roAddr, [b])]
      [RWRegion.uninit out1 2, RWRegion.uninit out2 1] roAddr .B8 = some [b] := by
    unfold readStateMem readRWRegions RWRegion.uninit
    simp only [MemWidth.bytes, List.length_replicate]
    rw [ite_eq_right (fun hc => hro1 (of_decide_eq_true hc))]
    unfold readRWRegions
    simp only [MemWidth.bytes, List.length_replicate]
    rw [ite_eq_right (fun hc => hro2 (of_decide_eq_true hc))]
    simp [readRWRegions, readMemRegions, AtomSep.Pure.readSlice]
  have htr16 : (b.zeroExtend 32).truncate 16 = b.zeroExtend 16 := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide : 2 ^ 8 < 2 ^ 16))]
  have htr8 : (b.zeroExtend 32).truncate 8 = b := by
    apply BitVec.eq_of_toNat_eq
    simp
  have hw1 :
      writeRWRegions [RWRegion.uninit out1 2, RWRegion.uninit out2 1] out1
        (leBytes16 (b.zeroExtend 16)) =
      some [RWRegion.init out1 (leBytes16 (b.zeroExtend 16)), RWRegion.uninit out2 1] := by
    simp [writeRWRegions, RWRegion.uninit, RWRegion.init, writeOptSlice, leBytes16]
  have hw2 :
      writeRWRegions [RWRegion.init out1 (leBytes16 (b.zeroExtend 16)), RWRegion.uninit out2 1]
        out2 [b] =
      some [RWRegion.init out1 (leBytes16 (b.zeroExtend 16)), RWRegion.init out2 [b]] := by
    unfold writeRWRegions RWRegion.init RWRegion.uninit
    simp only [List.length_singleton, List.length_map, AtomSep.Pure.leBytes16_length]
    rw [ite_eq_right (fun hc => h12 (of_decide_eq_true hc))]
    simp [writeRWRegions, writeOptSlice]
  dsimp only [multiRwVoidProg, multiRwVoidIR]
  ir_state_extract_eq
  rw [hread]
  ir_state_extract_eq
  simp only [List.headD_cons, htr16, htr8]
  rw [hw1]
  ir_state_extract_eq
  rw [hw2]

/-- Target `AbiSpec` where the RO table lives in persistent `ctx` (e.g. `RODataAtomLoaded`) rather
    than in `target.pre` / `target.post`. -/
def multiRwVoidCtxSpec (roAddr : BitVec 64) (b : BitVec 8) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ⌜rb.x0 = roAddr⌝ ∗ ptsToUninit rb.x1 2 ∗ ptsToUninit rb.x2 1
  post := fun rb _ =>
    ptsTo rb.x1 .full (leBytes16 (b.zeroExtend 16)) ∗ ptsTo rb.x2 .full [b]

theorem multiRwVoid_ctx_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (roAddr : BitVec 64) (b : BitVec 8)
    (hctxCode : ctx ⊢ CodeAtomLoaded multiRwVoidAtom pl)
    (hctxRo : ctx ⊢ ptsTo roAddr .discarded [b]) :
    AbiCallOk onExit (pl.atomAddr multiRwVoidAtom.id) ctx (multiRwVoidCtxSpec roAddr b) := by
  let preP : MachineRegs → Prop := fun rb =>
    ¬ ((rb.x0 - rb.x1).toNat + 1 ≤ 2) ∧
    ¬ ((rb.x0 - rb.x2).toNat + 1 ≤ 1) ∧
    ¬ ((rb.x2 - rb.x1).toNat + 1 ≤ 2)
  have hbase : AbiCallOk onExit (pl.atomAddr multiRwVoidAtom.id) ctx
      (stateVoidAbiSpec 0 preP
        (fun rb => [(rb.x0, .discarded, [b])])
        (fun rb => [RWRegion.uninit rb.x1 2, RWRegion.uninit rb.x2 1])
        (fun rb => [RWRegion.init rb.x1 (leBytes16 (b.zeroExtend 16)), RWRegion.init rb.x2 [b]])) :=
    liftFnAtom_extractState_void_sound
      multiRwVoidAtom multiRwVoidCfg multiRwVoidHints multiRwVoidIR multiRwVoidProg 3
      preP
      (fun rb => [(rb.x0, .discarded, [b])])
      (fun rb => [RWRegion.uninit rb.x1 2, RWRegion.uninit rb.x2 1])
      (fun rb => [RWRegion.init rb.x1 (leBytes16 (b.zeroExtend 16)), RWRegion.init rb.x2 [b]])
      hctxCode multiRwVoid_decompiled_ok (by decide +kernel) rfl rfl rfl
      multiRwVoid_extracted_ok {}
      (fun rb ⟨h1, h2, h3⟩ =>
        multiRwVoid_eval_eq (symAddrOfSigs pl multiRwVoidCfg.symSigs) rb.x0 rb.x1 rb.x2 b h1 h2 h3)
  refine abiCallOk_of_stateVoid_spec_conseq_ctx (Nat.le_refl _) (fun rb => ?_) (fun rb _ => ?_) hbase
  · dsimp only [multiRwVoidCtxSpec, preP, rwRegionsOwn, regionsOwn, RWRegion.uninit]
    have hfront :
        (ctx ∗ ⌜rb.x0 = roAddr⌝ ∗ ptsToUninit rb.x1 2 ∗ ptsToUninit rb.x2 1) =
          (⌜rb.x0 = roAddr⌝ ∗ ctx ∗ ptsToUninit rb.x1 2 ∗ ptsToUninit rb.x2 1) := by sep_perm
    rw [hfront]
    apply pure_sepConj_elim_left; intro hx0; rw [hx0]
    have hconv :
        (ctx ∗ ptsToUninit rb.x1 2 ∗ ptsToUninit rb.x2 1) ⊢
          (rwBytesOwn rb.x1 (List.replicate 2 none) ∗
           rwBytesOwn rb.x2 (List.replicate 1 none) ∗
           ptsTo roAddr .discarded [b]) :=
      Entails.trans (sepConj_mono hctxRo
        (sepConj_mono (ptsToUninit_to_rwBytesOwn rb.x1 2) (ptsToUninit_to_rwBytesOwn rb.x2 1)))
        (by sep_perm)
    refine Entails.trans hconv ?_
    have hd1 :
        (rwBytesOwn rb.x1 (List.replicate 2 none) ∗
         rwBytesOwn rb.x2 (List.replicate 1 none) ∗
         ptsTo roAddr .discarded [b]) ⊢
        ⌜¬ ((roAddr - rb.x1).toNat + 1 ≤ 2)⌝ := by
      have hp :
          (rwBytesOwn rb.x1 (List.replicate 2 none) ∗
           rwBytesOwn rb.x2 (List.replicate 1 none) ∗
           ptsTo roAddr .discarded [b]) =
          ((rwBytesOwn rb.x1 (List.replicate 2 none) ∗ ptsTo roAddr .discarded [b]) ∗
           rwBytesOwn rb.x2 (List.replicate 1 none)) := by sep_perm
      rw [hp]
      refine Entails.trans (sepConj_elim_left _ _) ?_
      refine Entails.trans (rwBytesOwn_ptsTo_noOverlap rb.x1 _ roAddr .discarded [b]) ?_
      exact pure_elim fun h => pure_intro (by simpa using h 0 1 (by omega) (by simp))
    have hd2 :
        (rwBytesOwn rb.x1 (List.replicate 2 none) ∗
         rwBytesOwn rb.x2 (List.replicate 1 none) ∗
         ptsTo roAddr .discarded [b]) ⊢
        ⌜¬ ((roAddr - rb.x2).toNat + 1 ≤ 1)⌝ := by
      refine Entails.trans (sepConj_elim_right _ _) ?_
      refine Entails.trans (rwBytesOwn_ptsTo_noOverlap rb.x2 _ roAddr .discarded [b]) ?_
      exact pure_elim fun h => pure_intro (by simpa using h 0 1 (by omega) (by simp))
    have hd3 :
        (rwBytesOwn rb.x1 (List.replicate 2 none) ∗
         rwBytesOwn rb.x2 (List.replicate 1 none) ∗
         ptsTo roAddr .discarded [b]) ⊢
        ⌜¬ ((rb.x2 - rb.x1).toNat + 1 ≤ 2)⌝ := by
      have hp :
          (rwBytesOwn rb.x1 (List.replicate 2 none) ∗
           rwBytesOwn rb.x2 (List.replicate 1 none) ∗
           ptsTo roAddr .discarded [b]) =
          ((rwBytesOwn rb.x1 (List.replicate 2 none) ∗ rwBytesOwn rb.x2 (List.replicate 1 none)) ∗
           ptsTo roAddr .discarded [b]) := by sep_perm
      rw [hp]
      refine Entails.trans (sepConj_elim_left _ _) ?_
      refine Entails.trans (rwBytesOwn_rwBytesOwn_noOverlap rb.x1 _ rb.x2 _) ?_
      exact pure_elim fun h => pure_intro (by simpa using h 0 1 (by omega) (by simp))
    refine Entails.trans (assert_pure_left hd1) (pure_sepConj_elim_left fun h1 => ?_)
    refine Entails.trans (assert_pure_left hd2) (pure_sepConj_elim_left fun h2 => ?_)
    refine Entails.trans (assert_pure_left hd3) (pure_sepConj_elim_left fun h3 => ?_)
    exact pure_sepConj_intro_left ⟨h1, h2, h3⟩ (by sep_perm)
  · dsimp only [multiRwVoidCtxSpec, rwRegionsOwn, regionsOwn, RWRegion.init]
    have hdrop :
        ((rwBytesOwn rb.x1 ((leBytes16 (b.zeroExtend 16)).map some) ∗
          rwBytesOwn rb.x2 ([b].map some) ∗ emp) ∗
         (ptsTo rb.x0 .discarded [b] ∗ emp)) ⊢
        (rwBytesOwn rb.x1 ((leBytes16 (b.zeroExtend 16)).map some) ∗
         rwBytesOwn rb.x2 ([b].map some)) :=
      Entails.trans (sepConj_elim_left _ _) (by sep_perm)
    exact Entails.trans hdrop
      (sepConj_mono (rwBytesOwn_to_ptsTo rb.x1 _) (rwBytesOwn_to_ptsTo rb.x2 _))

/-! ## Test 3: Cyclic Fuel-Indexed Initialized R+W Byte Loop (`incBufLoop`) -/

private def incBufLoopBytes : List (BitVec 8) :=
  leBytes32 0xb40000e1#32 ++ -- cbz x1, #28 (off 0 -> 28)
  leBytes32 0x39400002#32 ++ -- ldrb w2, [x0, #0]
  leBytes32 0x11000442#32 ++ -- add w2, w2, #1
  leBytes32 0x39000002#32 ++ -- strb w2, [x0, #0]
  leBytes32 0x91000400#32 ++ -- add x0, x0, #1
  leBytes32 0xf1000421#32 ++ -- subs x1, x1, #1
  leBytes32 0x54ffff61#32 ++ -- b.ne #-20 (off 24 -> 4)
  leBytes32 0xd65f03c0#32    -- ret

def incBufLoopAtom : CodeAtom := {
  id := ⟨"state_extract_test", 3⟩
  debugName := "inc_buf_loop"
  align := 4
  bytes := incBufLoopBytes
  relocs := []
}

private def incBufLoopCfg : FnMachCFG := {
  entry := 0, symSigs := []
  blocks := [
    { startOff := 0
      insts := []
      term := some { inst := .cbz .W64 false (.gpr 1#5) 28#64 } },
    { startOff := 4
      insts := [
        { inst := .ldr .W32 .B8 false (.gpr 2#5) (.Offset (.gpr 0#5) 0#64) },
        { inst := .addSubImm .W32 .ADD (.gpr 2#5) (.gpr 2#5) 1#12 false },
        { inst := .str .B8 (.gpr 2#5) (.Offset (.gpr 0#5) 0#64) },
        { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 1#12 false },
        { inst := .addSubImm .W64 .SUBS (.gpr 1#5) (.gpr 1#5) 1#12 false }
      ]
      term := some { inst := .bCond .NE (BitVec.ofInt 64 (-20)) } },
    { startOff := 28
      insts := []
      term := some { inst := .ret (.gpr 30#5) } }
  ]
}

private def incBufLoopHints : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
  blockIns := [
    { spOff := 0, symLocs := stateCalleeSymLocs,
      ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)] },
    { spOff := 0, symLocs := stateCalleeSymLocs,
      ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)] },
    { spOff := 0, symLocs := stateCalleeSymLocs,
      ssaLocs := [] }
  ]
  retRegs := []
}

private def incBufLoopIR : IRFn := {
  name := ""
  entry := 0
  params := [.i64, .i64]
  retTys := []
  allocas := []
  blocks := [
    { params := [.i64, .i64]
      ops := []
      term := .condBr (.eqZero64 0) 2 [] 1 [1, 0] },
    { params := [.i64, .i64]
      ops := [
        .load .B8 false false 1,
        .pure (.const32 1#32) [],
        .pure .add32 [1, 0],
        .store .B8 4 0,
        .pure (.const64 1#64) [],
        .pure .add64 [5, 0],
        .pure (.const64 1#64) [],
        .pure .sub64 [6, 0],
        .pure .subFlags64 [7, 1]
      ]
      term := .condBr (.flags .NE 0) 1 [3, 1] 2 [] },
    { params := []
      ops := []
      term := .ret [] }
  ]
}

private theorem incBufLoop_decompiled_ok :
    checkFnDecompiled incBufLoopAtom incBufLoopCfg incBufLoopHints incBufLoopIR = true := by
  decide +kernel

private theorem incBufLoop_blk0 : incBufLoopIR.blocks[0]? = some
    { params := [.i64, .i64]
      ops := []
      term := .condBr (.eqZero64 0) 2 [] 1 [1, 0] } := rfl

private theorem incBufLoop_blk1 : incBufLoopIR.blocks[1]? = some
    { params := [.i64, .i64]
      ops := [
        .load .B8 false false 1,
        .pure (.const32 1#32) [],
        .pure .add32 [1, 0],
        .store .B8 4 0,
        .pure (.const64 1#64) [],
        .pure .add64 [5, 0],
        .pure (.const64 1#64) [],
        .pure .sub64 [6, 0],
        .pure .subFlags64 [7, 1]
      ]
      term := .condBr (.flags .NE 0) 1 [3, 1] 2 [] } := rfl

private theorem incBufLoop_blk2 : incBufLoopIR.blocks[2]? = some
    { params := []
      ops := []
      term := .ret [] } := rfl

private theorem incBufLoop_body_eval (symAddr : SymId → BitVec 64)
    (base : BitVec 64) (bs : List (BitVec 8)) (hlt : bs.length < 2 ^ 64) :
    ∀ (rem off : Nat),
      0 < rem → off + rem = bs.length →
      evalStateFuel incBufLoopIR symAddr [] (rem + 1) 1
        [.i64 (base + BitVec.ofNat 64 off), .i64 (BitVec.ofNat 64 rem)]
        [RWRegion.init base (AtomSep.Pure.mapPrefix (· + 1#8) off bs)] =
        some ([], [RWRegion.init base (bs.map (· + 1#8))]) := by
  intro rem
  induction rem with
  | zero => intro _ hpos; omega
  | succ k ih =>
      intro off _ hoff
      have hoffLt : off < bs.length := by omega
      have hoff64 : off < 2 ^ 64 := by omega
      have hsub : (base + BitVec.ofNat 64 off - base).toNat = off := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel]
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64]
      let cur := AtomSep.Pure.mapPrefix (· + 1#8) off bs
      have hcurLen : cur.length = bs.length := AtomSep.Pure.mapPrefix_length _ _ _
      have hcurGet : cur[off]'(by omega) = bs[off] :=
        AtomSep.Pure.mapPrefix_getElem_of_ge (· + 1#8) (Nat.le_refl off) hoffLt
      have hslice : AtomSep.Pure.readSlice cur off 1 = [bs[off]] := by
        rw [AtomSep.Pure.readSlice, List.drop_eq_getElem_cons (by omega), hcurGet]
        rfl
      have hread :
          readStateMem [] [RWRegion.init base cur] (base + BitVec.ofNat 64 off) .B8 =
            some [bs[off]] := by
        have hbnd : off + 1 ≤ cur.length := by omega
        simp [readStateMem, readRWRegions, RWRegion.init, MemWidth.bytes, hsub, hbnd, hslice,
          readOptBytes]
      have hinc8 : ((bs[off]).zeroExtend 32 + 1#32).truncate 8 = bs[off] + 1#8 := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add]
      have hwrite :
          writeRWRegions [RWRegion.init base cur] (base + BitVec.ofNat 64 off)
            [bs[off] + 1#8] =
          some [RWRegion.init base (AtomSep.Pure.mapPrefix (· + 1#8) (off + 1) bs)] := by
        have hbnd : off + 1 ≤ cur.length := by omega
        have hstep := AtomSep.Pure.mapPrefix_writeSlice_step (· + 1#8) hoffLt
        simp only [writeRWRegions, RWRegion.init, List.length_singleton, List.length_map,
          hsub, hbnd, decide_true, ↓reduceIte, Option.some.injEq, List.cons.injEq,
          Prod.mk.injEq, true_and, and_true]
        change writeOptSlice (cur.map some) off ([bs[off] + 1#8].map some) = _
        rw [writeSlice_map_some, hstep]
      rw [evalStateFuel_succ, incBufLoop_blk1]
      ir_state_extract_step
      rw [hread]
      ir_state_extract_step
      simp only [List.headD_cons, hinc8]
      rw [hwrite]
      ir_state_extract_step
      have hne : ConditionHolds .NE (subPState (BitVec.ofNat 64 (k + 1)) 1#64) =
          !(BitVec.ofNat 64 (k + 1) == 1#64) := by
        simp [ConditionHolds, subPState_z]
      simp only [hne]
      have hstepPtr : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
        rw [BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      have hstepRem : BitVec.ofNat 64 (k + 1) - 1#64 = BitVec.ofNat 64 k := by
        apply BitVec.eq_of_toNat_eq
        have hk64 : k + 1 < 2 ^ 64 := by omega
        simp [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
        omega
      cases k with
      | zero =>
          simp only [Nat.zero_add, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [evalStateFuel_succ, incBufLoop_blk2]
          ir_state_extract_step
          have hdone := AtomSep.Pure.mapPrefix_of_ge (· + 1#8) (show bs.length ≤ off + 1 by omega)
          rw [hdone]
      | succ k' =>
          have hnotOne : (BitVec.ofNat 64 (k' + 1 + 1) == 1#64) = false := by
            apply beq_false_of_ne
            intro heq
            have htn := congrArg BitVec.toNat heq
            have hk64 : k' + 1 + 1 < 2 ^ 64 := by omega
            simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64] at htn
          simp only [hnotOne, Bool.not_false, ↓reduceIte]
          rw [hstepPtr, hstepRem]
          exact ih (off + 1) (by omega) (by omega)

private theorem incBufLoop_eval (symAddr : SymId → BitVec 64)
    (base len : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = len.toNat) :
    evalStateFuel incBufLoopIR symAddr [] (len.toNat + 2) 0
      [.i64 base, .i64 len] [RWRegion.init base bs] =
      some ([], [RWRegion.init base (bs.map (· + 1#8))]) := by
  have hlt : bs.length < 2 ^ 64 := by rw [hlen]; exact len.isLt
  rw [evalStateFuel_succ, incBufLoop_blk0]
  ir_state_extract_step
  by_cases hz : len = 0#64
  · subst hz
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [evalStateFuel_succ, incBufLoop_blk2]
    ir_state_extract_step
    rfl
  · have hbeq : (len == 0#64) = false := beq_false_of_ne hz
    have hpos : 0 < len.toNat := by
      rcases Nat.eq_zero_or_pos len.toNat with h0 | hp
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) hz
      · exact hp
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    have hbase0 : base = base + BitVec.ofNat 64 0 := by simp
    have hlenOf : len = BitVec.ofNat 64 len.toNat := by
      apply BitVec.eq_of_toNat_eq
      simp
    rw [hbase0, hlenOf]
    simpa [AtomSep.Pure.mapPrefix_zero] using
      incBufLoop_body_eval symAddr base bs hlt len.toNat 0 hpos (by omega)

def incBufCustomSpec (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ⌜bs.length = rb.x1.toNat⌝ ∗ ptsTo rb.x0 .full bs
  post := fun rb _ => ptsTo rb.x0 .full (bs.map (· + 1#8))

theorem incBufLoop_custom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (bs : List (BitVec 8))
    (hctx : ctx ⊢ CodeAtomLoaded incBufLoopAtom pl) :
    AbiCallOk onExit (pl.atomAddr incBufLoopAtom.id) ctx (incBufCustomSpec bs) :=
  abiCallOk_of_stateVoid_spec_conseq
    (Nat.le_refl _)
    (fun rb => by
      dsimp only [incBufCustomSpec, rwRegionsOwn, regionsOwn, RWRegion.init]
      exact Entails.trans (sepConj_mono_right _ (ptsTo_to_rwBytesOwn rb.x0 bs)) (by sep_perm))
    (fun rb _ => by
      dsimp only [incBufCustomSpec, rwRegionsOwn, regionsOwn, RWRegion.init]
      exact Entails.trans (by sep_perm) (rwBytesOwn_to_ptsTo rb.x0 (bs.map (· + 1#8))))
    (liftFnAtom_state_void_sound
      incBufLoopAtom incBufLoopCfg incBufLoopHints incBufLoopIR 2
      (fun rb => bs.length = rb.x1.toNat)
      (fun _ => [])
      (fun rb => [RWRegion.init rb.x0 bs])
      (fun rb => [RWRegion.init rb.x0 (bs.map (· + 1#8))])
      (fun rb => rb.x1.toNat + 2)
      hctx incBufLoop_decompiled_ok (by decide +kernel) rfl rfl rfl {}
      (fun rb hlen =>
        incBufLoop_eval (symAddrOfSigs pl incBufLoopCfg.symSigs) rb.x0 rb.x1 bs hlen))

/-! ## Test 4: Strict Axiom Pinning (`[propext, Classical.choice, Quot.sound]`) -/

/-- info: 'VDec.Extract.evalStateFuel_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VDec.Extract.evalStateFuel_sound

/-- info: 'VDec.Extract.extractState_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VDec.Extract.extractState_sound

/-- info: 'VDec.Extract.liftFnAtom_state_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VDec.Extract.liftFnAtom_state_sound

/-- info: 'VDec.Extract.liftFnAtom_state_void_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VDec.Extract.liftFnAtom_state_void_sound

/-- info: 'VDec.Extract.liftFnAtom_extractState_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VDec.Extract.liftFnAtom_extractState_sound

/-- info: 'VDec.Extract.liftFnAtom_extractState_void_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VDec.Extract.liftFnAtom_extractState_void_sound

/-- info: 'VDec.Testing.condStoreH16_custom_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms condStoreH16_custom_ok

/-- info: 'VDec.Testing.multiRwVoid_ctx_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms multiRwVoid_ctx_ok

/-- info: 'VDec.Testing.incBufLoop_custom_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms incBufLoop_custom_ok

/-! ## Test 5: Negative Tests (Straddling, RO Write, Uninit Read, OOB, & `extractState` Rejections) -/

private def adjRwRegions : List RWRegion :=
  [RWRegion.init 0x1000#64 [1#8, 2#8], RWRegion.init 0x1002#64 [3#8, 4#8]]

private def roOnlyRegion : List ReadRegion :=
  [(0x2000#64, [10#8, 20#8])]

private def partialRwRegions : List RWRegion :=
  [(0x3000#64, [some 7#8, none])]

private def stateAllocaAddrFn : IRFn := {
  entry := 0, params := [.i64], retTys := [.i64], allocas := []
  blocks := [{
    params := [.i64]
    ops := [.pure (.allocaAddr 0 0) []]
    term := .ret [0]
  }]
}

private def stateCallFn : IRFn := {
  entry := 0, params := [.i64], retTys := [.i64], allocas := []
  blocks := [{
    params := [.i64]
    ops := [.call 0 [0] 1]
    term := .ret [0]
  }]
}

private def stateCycleFn : IRFn := {
  entry := 0, params := [.i64], retTys := [.i64], allocas := []
  blocks := [{
    params := [.i64]
    ops := []
    term := .jump 0 [0]
  }]
}

private theorem state_negative_cases_return_none :
    -- (a) Straddling read across two adjacent RW regions returns `none`
    readStateMem [] adjRwRegions 0x1001#64 .H16 = none ∧
    -- (b) Straddling write across two adjacent RW regions returns `none`
    writeRWRegions adjRwRegions 0x1001#64 [9#8, 10#8] = none ∧
    -- (c) Write targeting an RO region returns `none`
    writeRWRegions adjRwRegions 0x2000#64 [9#8] = none ∧
    evalStateOps (fun _ => 0#64) roOnlyRegion [.store .B8 1 0] [.i64 9#64, .i64 0x2000#64] adjRwRegions = none ∧
    -- (d) Read of an uninitialized byte in RW returns `none` (and does not fall back to RO)
    readStateMem [(0x3000#64, [7#8, 8#8])] partialRwRegions 0x3000#64 .H16 = none ∧
    evalStateOps (fun _ => 0#64) [] [.load .B8 false false 0] [.i64 0x3001#64] partialRwRegions = none ∧
    -- (e) Out-of-bounds read and write return `none`
    readStateMem [] adjRwRegions 0x1004#64 .B8 = none ∧
    writeRWRegions adjRwRegions 0x1004#64 [5#8] = none ∧
    -- (f) `extractState` rejects `.allocaAddr`, `.call`, and cyclic CFGs
    extractState stateAllocaAddrFn = none ∧
    extractState stateCallFn = none ∧
    extractState stateCycleFn = none ∧
    extractState incBufLoopIR = none := by
  decide +kernel

/-- error: Tactic `decide` proved that the proposition
  (readStateMem [] adjRwRegions (4097#64) MemWidth.H16).isSome = true
is false -/
#guard_msgs in
private theorem neg_straddling_read_not_some :
    (readStateMem [] adjRwRegions 0x1001#64 .H16).isSome = true := by
  decide +kernel

/-- error: Tactic `decide` proved that the proposition
  (writeRWRegions adjRwRegions 4097#64 [9#8, 10#8]).isSome = true
is false -/
#guard_msgs in
private theorem neg_straddling_write_not_some :
    (writeRWRegions adjRwRegions 0x1001#64 [9#8, 10#8]).isSome = true := by
  decide +kernel

/-- error: Tactic `decide` proved that the proposition
  (writeRWRegions adjRwRegions 8192#64 [9#8]).isSome = true
is false -/
#guard_msgs in
private theorem neg_ro_write_not_some :
    (writeRWRegions adjRwRegions 0x2000#64 [9#8]).isSome = true := by
  decide +kernel

/-- error: Tactic `decide` proved that the proposition
  (readStateMem [(12288#64, [7#8, 8#8])] partialRwRegions (12288#64) MemWidth.H16).isSome = true
is false -/
#guard_msgs in
private theorem neg_uninit_read_not_some :
    (readStateMem [(0x3000#64, [7#8, 8#8])] partialRwRegions 0x3000#64 .H16).isSome = true := by
  decide +kernel

/-- error: Tactic `decide` proved that the proposition
  (readStateMem [] adjRwRegions (4100#64) MemWidth.B8).isSome = true
is false -/
#guard_msgs in
private theorem neg_oob_read_not_some :
    (readStateMem [] adjRwRegions 0x1004#64 .B8).isSome = true := by
  decide +kernel

/-- error: Tactic `decide` proved that the proposition
  (writeRWRegions adjRwRegions 4100#64 [5#8]).isSome = true
is false -/
#guard_msgs in
private theorem neg_oob_write_not_some :
    (writeRWRegions adjRwRegions 0x1004#64 [5#8]).isSome = true := by
  decide +kernel

/-- error: Tactic `decide` proved that the proposition
  (extractState stateAllocaAddrFn).isSome = true
is false -/
#guard_msgs in
private theorem neg_extractState_alloca_not_some :
    (extractState stateAllocaAddrFn).isSome = true := by
  decide +kernel

/-- error: Tactic `decide` proved that the proposition
  (extractState stateCallFn).isSome = true
is false -/
#guard_msgs in
private theorem neg_extractState_call_not_some :
    (extractState stateCallFn).isSome = true := by
  decide +kernel

/-- error: Tactic `decide` proved that the proposition
  (extractState stateCycleFn).isSome = true
is false -/
#guard_msgs in
private theorem neg_extractState_cycle_not_some :
    (extractState stateCycleFn).isSome = true := by
  decide +kernel

/-- error: Tactic `decide` proved that the proposition
  (extractState incBufLoopIR).isSome = true
is false -/
#guard_msgs in
private theorem neg_extractState_loop_not_some :
    (extractState incBufLoopIR).isSome = true := by
  decide +kernel

end VDec.Testing
