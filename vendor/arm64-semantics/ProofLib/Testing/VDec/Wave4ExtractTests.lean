/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Extract.Oracle
import ProofLib.Pure.Slice
import ProofLib.Sep.Tactics

/-!
# Wave 4 Extractor Regression & Adversarial Trap Suite (`ProofLib.Testing.VDec.Wave4ExtractTests`)

Covers every Phase 1 (`G1`) trap (`T1`–`T5`, `T9`), plus end-to-end relational 2-register
(`x0`, `x1`) and `bupd` postcondition bridges:
1. **T1 (`loadPair64` single-region + wraparound boundary)**: positive single-region RO & RW
   `loadPair64`, plus negative `#guard_msgs` when halves straddle adjacent regions (RW+RO, RW+RW)
   or wrap around `0xfffffffffffffff8#64`.
2. **T2 (`loadPair64` De Bruijn push order)**: positive test with distinct words verifying index 0
   = high word (`bs.drop 8`), index 1 = low word (`bs.take 8`), plus negative `#guard_msgs`
   confirming the swapped assertion fails.
3. **T3 (`storePair64` single-region & RO rejection)**: positive init & uninit single-region RW
   `storePair64`, plus negative `#guard_msgs` straddling two adjacent 8B RW regions and targeting
   an RO region.
4. **T4 (`loadD` `.v128` representation & no type-punning)**: positive Pure & State `loadD`
   verifying `.v128 ((word64OfBytesLE bs 0).zeroExtend 128)`, end-to-end `ldr d0, [x0]; fmov x0, d0;
   ret` lifting, plus negative `#guard_msgs` for `Val.as128 (.i64 x) = 0#128`,
   `Val.as64 (.v128 x) = 0#64`, and OOB/uninit `loadD`.
5. **T5 (`undef64` explicit oracle)**: positive end-to-end `x ⊕ x = 0` for all `oracle` via
   `liftFnAtom_pureOracle_sound`, positive end-to-end relational 2-reg `(x0, x1)` with `undef64`
   on the `None` branch via `liftFnAtom_stateOracle_pairRel_sound`, plus negative `#guard_msgs`
   confirming deterministic `evalPureOps`/`evalStateOps`/`extractPure`/`extractState` reject
   `undef64` and two distinct oracles diverge when `undef64` escapes.
6. **Relational 2-reg `(x0, x1)` + `bupd` post**: end-to-end `purePairRelAbiSpec` (unconstrained
   `x1` on error path, `_conseq` & `_conseq_ctx`) and `statePairRelAbiSpec` with `bupd` post
   disposing `ptsTo` to `ptsToUninit` (`abiCallOk_of_statePairRel_spec_conseq_bupd` & `_ctx`), plus
   `O(1)` TV tactic checks (`ir_pure_blk_loadPair64`, `ir_pure_blk_loadD`,
   `ir_state_blk_loadPair64`, `ir_state_blk_loadD`, `ir_state_blk_storePair64`).
7. **T9 (`#print axioms`)**: pins all new core Wave 4 theorems strictly to
   `[propext, Classical.choice, Quot.sound]`.
-/

public section

set_option autoImplicit false

namespace VDec.Testing

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VDec.IR VDec.Lift VDec.Extract

private def wave4CalleeSymLocs : List (Loc × SymVal) :=
  CalleeReg.all.map (fun c => (.gpr c.toIdx, .savedCallee c))

/-! ## T1 & T2: `loadPair64` Single-Region, Wraparound, & De Bruijn Push Order -/

private def distinctLoWord : BitVec 64 := 0x1122334455667788#64
private def distinctHiWord : BitVec 64 := 0x99aabbccddeeff00#64
private def distinctPairBytes : List (BitVec 8) :=
  leBytes64 distinctLoWord ++ leBytes64 distinctHiWord

private def adjRw8Regions : List RWRegion :=
  [RWRegion.init 0x1000#64 (leBytes64 distinctLoWord),
   RWRegion.init 0x1008#64 (leBytes64 distinctHiWord)]

private def halfRw8Region : List RWRegion :=
  [RWRegion.init 0x1000#64 (leBytes64 distinctLoWord)]

private def halfRo8Region : List ReadRegion :=
  [(0x1008#64, leBytes64 distinctHiWord)]

private def wrapRoPairRegions : List ReadRegion :=
  [(0xfffffffffffffff8#64, leBytes64 distinctLoWord),
   (0#64, leBytes64 distinctHiWord)]

private def wrapRoZero16Region : List ReadRegion :=
  [(0#64, distinctPairBytes)]

private def wrapRwPairRegions : List RWRegion :=
  [RWRegion.init 0xfffffffffffffff8#64 (leBytes64 distinctLoWord),
   RWRegion.init 0#64 (leBytes64 distinctHiWord)]

private theorem t1_t2_loadPair64_positive :
    -- T1: single RO region succeeds
    readMemRegions16 [(0x1000#64, distinctPairBytes)] 0x1000#64 = some distinctPairBytes ∧
    -- T1: single RW region succeeds
    readRWRegions16 [RWRegion.init 0x1000#64 distinctPairBytes] 0x1000#64 =
      .hit distinctPairBytes ∧
    readStateMem16 [] [RWRegion.init 0x1000#64 distinctPairBytes] 0x1000#64 =
      some distinctPairBytes ∧
    -- T2: Pure `loadPair64` pushes index 0 = high word, index 1 = low word
    evalPureOps (fun _ => 0#64) [(0x1000#64, distinctPairBytes)] [.loadPair64 0] [.i64 0x1000#64] =
      some [.i64 distinctHiWord, .i64 distinctLoWord, .i64 0x1000#64] ∧
    -- T2: State `loadPair64` pushes index 0 = high word, index 1 = low word
    evalStateOps (fun _ => 0#64) [] [.loadPair64 0] [.i64 0x1000#64]
        [RWRegion.init 0x1000#64 distinctPairBytes] =
      some ([.i64 distinctHiWord, .i64 distinctLoWord, .i64 0x1000#64],
            [RWRegion.init 0x1000#64 distinctPairBytes]) ∧
    -- T1 negative cases return `none` / `.miss`
    readStateMem16 halfRo8Region halfRw8Region 0x1000#64 = none ∧
    readStateMem16 [] adjRw8Regions 0x1000#64 = none ∧
    readMemRegions16 wrapRoPairRegions 0xfffffffffffffff8#64 = none ∧
    readMemRegions16 wrapRoZero16Region 0xfffffffffffffff8#64 = none ∧
    readStateMem16 [] wrapRwPairRegions 0xfffffffffffffff8#64 = none := by
  decide +kernel

/-- error: Tactic `decide` proved that the proposition
  (readStateMem16 halfRo8Region halfRw8Region 4096#64).isSome = true
is false -/
#guard_msgs in
private theorem neg_t1_loadPair64_straddle_rw_ro :
    (readStateMem16 halfRo8Region halfRw8Region 0x1000#64).isSome = true := by
  decide +kernel

/-- error: Tactic `decide` proved that the proposition
  (readStateMem16 [] adjRw8Regions 4096#64).isSome = true
is false -/
#guard_msgs in
private theorem neg_t1_loadPair64_straddle_rw_rw :
    (readStateMem16 [] adjRw8Regions 0x1000#64).isSome = true := by
  decide +kernel

/-- error: Tactic `decide` proved that the proposition
  (readMemRegions16 wrapRoPairRegions 18446744073709551608#64).isSome = true
is false -/
#guard_msgs in
private theorem neg_t1_loadPair64_wrap_pair :
    (readMemRegions16 wrapRoPairRegions 0xfffffffffffffff8#64).isSome = true := by
  decide +kernel

/-- error: Tactic `decide` proved that the proposition
  (readMemRegions16 wrapRoZero16Region 18446744073709551608#64).isSome = true
is false -/
#guard_msgs in
private theorem neg_t1_loadPair64_wrap_against_zero16 :
    (readMemRegions16 wrapRoZero16Region 0xfffffffffffffff8#64).isSome = true := by
  decide +kernel

/-- error: Tactic `decide` proved that the proposition
  evalPureOps (fun x => 0#64) [(4096#64, distinctPairBytes)] [Op.loadPair64 0] [Val.i64 4096#64] =
    some [Val.i64 distinctLoWord, Val.i64 distinctHiWord, Val.i64 4096#64]
is false -/
#guard_msgs in
private theorem neg_t2_loadPair64_swapped_order_fails :
    evalPureOps (fun _ => 0#64) [(0x1000#64, distinctPairBytes)] [.loadPair64 0] [.i64 0x1000#64] =
      some [.i64 distinctLoWord, .i64 distinctHiWord, .i64 0x1000#64] := by
  decide +kernel

/-! ## T3: `storePair64` Single-Region Init/Uninit & Straddling/RO Rejection -/

private theorem t3_storePair64_positive_and_negative :
    -- Positive: single initialized RW region
    evalStateOps (fun _ => 0#64) [] [.storePair64 2 1 0]
        [.i64 distinctHiWord, .i64 distinctLoWord, .i64 0x2000#64]
        [RWRegion.init 0x2000#64 (List.replicate 16 0#8)] =
      some ([.i64 distinctHiWord, .i64 distinctLoWord, .i64 0x2000#64],
            [RWRegion.init 0x2000#64 distinctPairBytes]) ∧
    -- Positive: single uninitialized RW region
    evalStateOps (fun _ => 0#64) [] [.storePair64 2 1 0]
        [.i64 distinctHiWord, .i64 distinctLoWord, .i64 0x2000#64]
        [RWRegion.uninit 0x2000#64 16] =
      some ([.i64 distinctHiWord, .i64 distinctLoWord, .i64 0x2000#64],
            [RWRegion.init 0x2000#64 distinctPairBytes]) ∧
    -- Negative: straddling two adjacent 8B RW regions returns `none`
    evalStateOps (fun _ => 0#64) [] [.storePair64 2 1 0]
        [.i64 distinctHiWord, .i64 distinctLoWord, .i64 0x1000#64] adjRw8Regions = none ∧
    -- Negative: targeting an RO region returns `none`
    evalStateOps (fun _ => 0#64) [(0x3000#64, distinctPairBytes)] [.storePair64 2 1 0]
        [.i64 distinctHiWord, .i64 distinctLoWord, .i64 0x3000#64]
        [RWRegion.uninit 0x2000#64 16] = none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- error: Tactic `decide` proved that the proposition
  (evalStateOps (fun x => 0#64) [] [Op.storePair64 2 1 0]
        [Val.i64 distinctHiWord, Val.i64 distinctLoWord, Val.i64 4096#64] adjRw8Regions).isSome =
    true
is false -/
#guard_msgs in
private theorem neg_t3_storePair64_straddle_adj8 :
    (evalStateOps (fun _ => 0#64) [] [.storePair64 2 1 0]
      [.i64 distinctHiWord, .i64 distinctLoWord, .i64 0x1000#64] adjRw8Regions).isSome = true := by
  decide +kernel

/-- error: Tactic `decide` proved that the proposition
  (evalStateOps (fun x => 0#64) [(12288#64, distinctPairBytes)] [Op.storePair64 2 1 0]
        [Val.i64 distinctHiWord, Val.i64 distinctLoWord, Val.i64 12288#64] [RWRegion.uninit (8192#64) 16]).isSome =
    true
is false -/
#guard_msgs in
private theorem neg_t3_storePair64_ro_target :
    (evalStateOps (fun _ => 0#64) [(0x3000#64, distinctPairBytes)] [.storePair64 2 1 0]
      [.i64 distinctHiWord, .i64 distinctLoWord, .i64 0x3000#64]
      [RWRegion.uninit 0x2000#64 16]).isSome = true := by
  decide +kernel

/-! ## T4: `loadD` `.v128` Representation, End-to-End Lifting, & No Type-Punning -/

private def sampleDBytes : List (BitVec 8) := leBytes64 distinctLoWord

private theorem t4_loadD_positive_and_no_typepun :
    -- Pure `loadD` produces `.v128 ((word64OfBytesLE bs 0).zeroExtend 128)`
    evalPureOps (fun _ => 0#64) [(0x4000#64, sampleDBytes)] [.loadD 0] [.i64 0x4000#64] =
      some [.v128 (distinctLoWord.zeroExtend 128), .i64 0x4000#64] ∧
    -- State `loadD` produces `.v128 ((word64OfBytesLE bs 0).zeroExtend 128)`
    evalStateOps (fun _ => 0#64) [] [.loadD 0] [.i64 0x4000#64]
        [RWRegion.init 0x4000#64 sampleDBytes] =
      some ([.v128 (distinctLoWord.zeroExtend 128), .i64 0x4000#64],
            [RWRegion.init 0x4000#64 sampleDBytes]) ∧
    -- No type-punning between `.i64` and `.v128`
    Val.as128 (.i64 distinctLoWord) = 0#128 ∧
    Val.as64 (.v128 (distinctLoWord.zeroExtend 128)) = 0#64 ∧
    -- OOB and uninit `loadD` return `none`
    evalPureOps (fun _ => 0#64) [(0x4000#64, [1#8, 2#8, 3#8, 4#8])] [.loadD 0] [.i64 0x4000#64] =
      none ∧
    evalStateOps (fun _ => 0#64) [] [.loadD 0] [.i64 0x4000#64]
        [RWRegion.uninit 0x4000#64 8] = none := by
  decide +kernel

/-- error: Tactic `decide` proved that the proposition
  (Val.i64 distinctLoWord).as128 = BitVec.zeroExtend 128 distinctLoWord
is false -/
#guard_msgs in
private theorem neg_t4_no_typepun_i64_as128 :
    Val.as128 (.i64 distinctLoWord) = distinctLoWord.zeroExtend 128 := by
  decide +kernel

/-- error: Tactic `decide` proved that the proposition
  (Val.v128 (BitVec.zeroExtend 128 distinctLoWord)).as64 = distinctLoWord
is false -/
#guard_msgs in
private theorem neg_t4_no_typepun_v128_as64 :
    Val.as64 (.v128 (distinctLoWord.zeroExtend 128)) = distinctLoWord := by
  decide +kernel

/-- error: Tactic `decide` proved that the proposition
  (evalPureOps (fun x => 0#64) [(16384#64, [1#8, 2#8, 3#8, 4#8])] [Op.loadD 0] [Val.i64 16384#64]).isSome = true
is false -/
#guard_msgs in
private theorem neg_t4_loadD_oob :
    (evalPureOps (fun _ => 0#64) [(0x4000#64, [1#8, 2#8, 3#8, 4#8])]
      [.loadD 0] [.i64 0x4000#64]).isSome = true := by
  decide +kernel

/-- error: Tactic `decide` proved that the proposition
  (evalStateOps (fun x => 0#64) [] [Op.loadD 0] [Val.i64 16384#64] [RWRegion.uninit (16384#64) 8]).isSome = true
is false -/
#guard_msgs in
private theorem neg_t4_loadD_uninit :
    (evalStateOps (fun _ => 0#64) [] [.loadD 0] [.i64 0x4000#64]
      [RWRegion.uninit 0x4000#64 8]).isSome = true := by
  decide +kernel

-- End-to-end `ldr d0, [x0, #0]; fmov x0, d0; ret`
private def loadDFmovBytes : List (BitVec 8) :=
  leBytes32 0xfd400000#32 ++ -- ldr d0, [x0, #0]
  leBytes32 0x9e660000#32 ++ -- fmov x0, d0
  leBytes32 0xd65f03c0#32    -- ret

def loadDFmovAtom : CodeAtom := {
  id := ⟨"wave4_extract_test", 1⟩
  debugName := "load_d_fmov"
  align := 4
  bytes := loadDFmovBytes
  relocs := []
}

private def loadDFmovCfg : FnMachCFG := {
  entry := 0, symSigs := []
  blocks := [{
    startOff := 0
    insts := [
      { inst := .ldrSimd .D64 0#5 (.Offset (.gpr 0#5) 0#64) },
      { inst := .fmovGprVec true 1#2 0#2 6#3 0#5 0#5 }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def loadDFmovHints : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
  blockIns := [{ spOff := 0, symLocs := wave4CalleeSymLocs, ssaLocs := [(.gpr 0#5, .i64)] }]
  retRegs := [(.gpr 0#5, .i64)]
}

private def loadDFmovIR : IRFn := {
  name := ""
  entry := 0
  params := [.i64]
  retTys := [.i64]
  allocas := []
  blocks := [{
    params := [.i64]
    ops := [.loadD 0, .pure .fmov64FromD [0]]
    term := .ret [0]
  }]
}

private theorem loadDFmov_decompiled :
    checkFnDecompiled loadDFmovAtom loadDFmovCfg loadDFmovHints loadDFmovIR = true := by
  decide +kernel

private theorem loadDFmov_extracted :
    extractPure loadDFmovIR = some { fn := loadDFmovIR, maxFuel := 1 } := by
  decide +kernel

private theorem truncate64_zeroExtend128 (w : BitVec 64) :
    (w.zeroExtend 128).truncate 64 = w :=
  BitVec.eq_of_toNat_eq (by simp)

private theorem loadDFmov_tv_tactic (symAddr : SymId → BitVec 64) (mem : List ReadRegion)
    (ptr : BitVec 64) :
    evalPureFuel loadDFmovIR symAddr mem 1 0 [.i64 ptr] =
      ((readMemRegions mem ptr .X64).bind fun bs =>
        some (Arm64.word64OfBytesLE bs 0)).map (fun v => [.i64 v]) := by
  rw [evalPureFuel_succ_blk
    (blk := { params := [.i64], ops := [.loadD 0, .pure .fmov64FromD [0]], term := .ret [0] }) rfl]
  dsimp only
  ir_pure_blk_ops
  ir_pure_blk_loadD
  rw [evalPureOps_nil, option_bind_some_left]
  dsimp only [envGet, envGetList, Option.map]
  rw [truncate64_zeroExtend128]

private theorem loadDFmov_state_tv_tactic (symAddr : SymId → BitVec 64) (ro : List ReadRegion)
    (ptr : BitVec 64) (rw : List RWRegion) :
    evalStateFuel loadDFmovIR symAddr ro 1 0 [.i64 ptr] rw =
      ((readStateMem ro rw ptr .X64).bind fun bs =>
        some (Arm64.word64OfBytesLE bs 0, rw)).map (fun t => ([.i64 t.1], t.2)) := by
  rw [evalStateFuel_succ_blk
    (blk := { params := [.i64], ops := [.loadD 0, .pure .fmov64FromD [0]], term := .ret [0] }) rfl]
  dsimp only
  ir_state_blk_ops
  ir_state_blk_loadD
  rw [evalStateOps_nil, option_bind_some_left]
  dsimp only [envGet, envGetList, Option.map]
  rw [truncate64_zeroExtend128]

theorem loadDFmov_abi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dq : Dfrac) (bs : List (BitVec 8))
    (hctx : ctx ⊢ CodeAtomLoaded loadDFmovAtom pl) :
    AbiCallOk onExit (pl.atomAddr loadDFmovAtom.id) ctx
      (pureAbiSpec 0
        (fun _ => bs.length = 8)
        (fun rb => [(rb.x0, dq, bs)])
        (fun _ => Arm64.word64OfBytesLE bs 0)) := by
  refine liftFnAtom_extractPure_sound loadDFmovAtom loadDFmovCfg loadDFmovHints loadDFmovIR
    { fn := loadDFmovIR, maxFuel := 1 } 1
    (fun _ => bs.length = 8)
    (fun rb => [(rb.x0, dq, bs)])
    (fun _ => Arm64.word64OfBytesLE bs 0)
    hctx loadDFmov_decompiled rfl rfl rfl rfl loadDFmov_extracted {} ?_
  intro rb hlen
  unfold evalPure
  rw [show readCallArgVals rb 1 = [.i64 rb.x0] from rfl,
      show loadDFmovIR.entry = 0 from rfl, loadDFmov_tv_tactic]
  simp only [sepRegionsToMem, List.map_cons, List.map_nil, readMemRegions, BitVec.sub_self,
    BitVec.toNat_zero, Nat.zero_add, MemWidth.bytes, hlen, Nat.le_refl, decide_true, ↓reduceIte,
    Option.bind_some, Option.map_some, AtomSep.Pure.readSlice, List.drop_zero]
  rw [List.take_of_length_le (by omega)]

/-! ## End-to-End Pure Relational 2-Reg (`purePairRelAbiSpec`) + `loadPair64` -/

private def purePairRelBytes : List (BitVec 8) :=
  leBytes32 0xb4000060#32 ++ -- cbz x0, #12 (off 0 -> 12)
  leBytes32 0xa9400440#32 ++ -- ldp x0, x1, [x2, #0]
  leBytes32 0xd65f03c0#32 ++ -- ret
  leBytes32 0xd2800000#32 ++ -- mov x0, #0
  leBytes32 0xd2800841#32 ++ -- mov x1, #0x42
  leBytes32 0xd65f03c0#32    -- ret

def purePairRelAtom : CodeAtom := {
  id := ⟨"wave4_extract_test", 2⟩
  debugName := "pure_pair_rel"
  align := 4
  bytes := purePairRelBytes
  relocs := []
}

private def purePairRelCfg : FnMachCFG := {
  entry := 0, symSigs := []
  blocks := [
    { startOff := 0
      insts := []
      term := some { inst := .cbz .W64 false (.gpr 0#5) 12#64 } },
    { startOff := 4
      insts := [{ inst := .ldp .W64 false (.gpr 0#5) (.gpr 1#5) (.Offset (.gpr 2#5) 0#64) }]
      term := some { inst := .ret (.gpr 30#5) } },
    { startOff := 12
      insts := [
        { inst := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0 },
        { inst := .moveWide .W64 .MOVZ (.gpr 1#5) 0x42#16 0 }
      ]
      term := some { inst := .ret (.gpr 30#5) } }
  ]
}

private def purePairRelHints : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
  blockIns := [
    { spOff := 0, symLocs := wave4CalleeSymLocs,
      ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)] },
    { spOff := 0, symLocs := wave4CalleeSymLocs,
      ssaLocs := [(.gpr 2#5, .i64)] },
    { spOff := 0, symLocs := wave4CalleeSymLocs,
      ssaLocs := [] }
  ]
  retRegs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)]
}

private def purePairRelIR : IRFn := {
  name := ""
  entry := 0
  params := [.i64, .i64, .i64]
  retTys := [.i64, .i64]
  allocas := []
  blocks := [
    { params := [.i64, .i64, .i64]
      ops := []
      term := .condBr (.eqZero64 2) 2 [] 1 [0] },
    { params := [.i64]
      ops := [.loadPair64 0]
      term := .ret [1, 0] },
    { params := []
      ops := [.pure (.const64 0#64) [], .pure (.const64 0x42#64) []]
      term := .ret [1, 0] }
  ]
}

private theorem purePairRel_decompiled :
    checkFnDecompiled purePairRelAtom purePairRelCfg purePairRelHints purePairRelIR = true := by
  decide +kernel

private theorem purePairRel_extracted :
    extractPure purePairRelIR = some { fn := purePairRelIR, maxFuel := 3 } := by
  decide +kernel

private theorem purePairRel_blk1_tv (symAddr : SymId → BitVec 64) (mem : List ReadRegion)
    (ptr : BitVec 64) :
    evalPureFuel purePairRelIR symAddr mem 2 1 [.i64 ptr] =
      ((readMemRegions16 mem ptr).bind fun bs =>
        some (Arm64.word64OfBytesLE (bs.take 8) 0, Arm64.word64OfBytesLE (bs.drop 8) 0)).map
        (fun p => [.i64 p.1, .i64 p.2]) := by
  rw [evalPureFuel_succ_blk
    (blk := { params := [.i64], ops := [.loadPair64 0], term := .ret [1, 0] }) rfl]
  dsimp only
  ir_pure_blk_ops
  ir_pure_blk_loadPair64
  ir_pure_blk_ret

@[expose] def purePairRelSpec (dq : Dfrac) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ⌜bs.length = 16⌝ ∗ ptsTo rb.x2 dq bs
  post := fun rb rb' =>
    ⌜if rb.x0 = 0#64 then rb'.x0 = 0#64
      else rb'.x0 = Arm64.word64OfBytesLE (bs.take 8) 0 ∧
           rb'.x1 = Arm64.word64OfBytesLE (bs.drop 8) 0⌝ ∗
    ptsTo rb.x2 dq bs

theorem purePairRel_custom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dq : Dfrac) (bs : List (BitVec 8))
    (hctx : ctx ⊢ CodeAtomLoaded purePairRelAtom pl) :
    AbiCallOk onExit (pl.atomAddr purePairRelAtom.id) ctx (purePairRelSpec dq bs) := by
  let retRel : MachineRegs → BitVec 64 → BitVec 64 → Prop := fun rb r0 r1 =>
    if rb.x0 = 0#64 then r0 = 0#64
    else r0 = Arm64.word64OfBytesLE (bs.take 8) 0 ∧ r1 = Arm64.word64OfBytesLE (bs.drop 8) 0
  have hok := liftFnAtom_extractPure_pairRel_sound (onExit := onExit) purePairRelAtom purePairRelCfg
    purePairRelHints purePairRelIR { fn := purePairRelIR, maxFuel := 3 } 3
    (fun _ => bs.length = 16)
    (fun rb => [(rb.x2, dq, bs)])
    retRel
    hctx purePairRel_decompiled rfl rfl rfl rfl purePairRel_extracted {}
    (by
      intro rb hlen
      unfold evalPure
      rw [show readCallArgVals rb 3 = [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2] from rfl]
      by_cases h0 : rb.x0 = 0#64
      · refine ⟨0#64, 0x42#64, ?_, by simp [retRel, h0]⟩
        simp only [purePairRelIR, evalPureFuel, evalPureOps, evalPureOp, evalCond,
          envGet, envGetList, Val.as64, List.reverse, List.reverseAux,
          List.getElem?_cons_zero, List.getElem?_cons_succ,
          Bind.bind, Option.bind, h0, beq_self_eq_true, ↓reduceIte]
      · refine ⟨Arm64.word64OfBytesLE (bs.take 8) 0, Arm64.word64OfBytesLE (bs.drop 8) 0,
          ?_, by simp [retRel, h0]⟩
        have hbeq : (rb.x0 == 0#64) = false := beq_false_of_ne h0
        rw [show purePairRelIR.entry = 0 from rfl,
          evalPureFuel_succ_blk
            (blk := { params := [.i64, .i64, .i64], ops := [], term := .condBr (.eqZero64 2) 2 [] 1 [0] }) rfl]
        dsimp only
        ir_pure_blk_ops
        ir_pure_blk_term
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        rw [purePairRel_blk1_tv]
        simp only [sepRegionsToMem, List.map_cons, List.map_nil, readMemRegions16, BitVec.sub_self,
          BitVec.toNat_zero, Nat.zero_add, hlen, Nat.le_refl, decide_true, ↓reduceIte,
          Option.bind_some, Option.map_some, AtomSep.Pure.readSlice, List.drop_zero]
        have htake16 : bs.take 16 = bs := List.take_of_length_le (by omega)
        rw [htake16])
  refine abiCallOk_of_purePairRel_spec_conseq (Nat.le_refl 0) ?_ ?_ hok
  · intro rb; dsimp only [purePairRelSpec, regionsOwn]; sep_perm
  · intro rb rb'; dsimp only [purePairRelSpec, regionsOwn]; sep_perm

/-! ## End-to-End State Relational 2-Reg (`statePairRelAbiSpec`) + `bupd` Post (`ptsTo → ptsToUninit`) -/

private def stateCopyDisposeBytes : List (BitVec 8) :=
  leBytes32 0xa9400c02#32 ++ -- ldp x2, x3, [x0, #0]
  leBytes32 0xa9000c22#32 ++ -- stp x2, x3, [x1, #0]
  leBytes32 0xaa0203e0#32 ++ -- mov x0, x2
  leBytes32 0xaa0303e1#32 ++ -- mov x1, x3
  leBytes32 0xd65f03c0#32    -- ret

def stateCopyDisposeAtom : CodeAtom := {
  id := ⟨"wave4_extract_test", 3⟩
  debugName := "state_copy_dispose_pair"
  align := 4
  bytes := stateCopyDisposeBytes
  relocs := []
}

private def stateCopyDisposeCfg : FnMachCFG := {
  entry := 0, symSigs := []
  blocks := [{
    startOff := 0
    insts := [
      { inst := .ldp .W64 false (.gpr 2#5) (.gpr 3#5) (.Offset (.gpr 0#5) 0#64) },
      { inst := .stp .W64 (.gpr 2#5) (.gpr 3#5) (.Offset (.gpr 1#5) 0#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 2#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 3#5) .LSL 0 }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def stateCopyDisposeHints : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
  blockIns := [{ spOff := 0, symLocs := wave4CalleeSymLocs,
                 ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)] }]
  retRegs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)]
}

private def stateCopyDisposeIR : IRFn := {
  name := ""
  entry := 0
  params := [.i64, .i64]
  retTys := [.i64, .i64]
  allocas := []
  blocks := [{
    params := [.i64, .i64]
    ops := [
      .loadPair64 1,
      .storePair64 2 1 0,
      .pure (.const64 0#64) [],
      .pure .or64 [0, 2],
      .pure (.const64 0#64) [],
      .pure .or64 [0, 3]
    ]
    term := .ret [2, 0]
  }]
}

private theorem stateCopyDispose_decompiled :
    checkFnDecompiled stateCopyDisposeAtom stateCopyDisposeCfg stateCopyDisposeHints
      stateCopyDisposeIR = true := by
  decide +kernel

private theorem stateCopyDispose_extracted :
    extractState stateCopyDisposeIR = some { fn := stateCopyDisposeIR, maxFuel := 1 } := by
  decide +kernel

private theorem stateCopyDispose_tv_tactic (symAddr : SymId → BitVec 64) (ro : List ReadRegion)
    (src dst : BitVec 64) (rw : List RWRegion) :
    evalStateFuel stateCopyDisposeIR symAddr ro 1 0 [.i64 src, .i64 dst] rw =
      ((readStateMem16 ro rw src).bind fun bs =>
        let lo := Arm64.word64OfBytesLE (bs.take 8) 0
        let hi := Arm64.word64OfBytesLE (bs.drop 8) 0
        (writeRWRegions rw dst (Arm64.leBytes64 lo ++ Arm64.leBytes64 hi)).bind fun rw' =>
          some (0#64 ||| lo, 0#64 ||| hi, rw')).map
        (fun t => ([.i64 t.1, .i64 t.2.1], t.2.2)) := by
  rw [evalStateFuel_succ_blk
    (blk := {
      params := [.i64, .i64]
      ops := [
        .loadPair64 1,
        .storePair64 2 1 0,
        .pure (.const64 0#64) [],
        .pure .or64 [0, 2],
        .pure (.const64 0#64) [],
        .pure .or64 [0, 3]
      ]
      term := .ret [2, 0]
    }) rfl]
  dsimp only
  ir_state_blk_ops
  ir_state_blk_loadPair64
  ir_state_blk_storePair64
  ir_state_blk_ret

@[expose] def stateCopyDisposeSpec (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ⌜bs.length = 16⌝ ∗ ptsTo rb.x0 .full bs ∗ ptsToUninit rb.x1 16
  post := fun rb rb' =>
    ⌜rb'.x0 = Arm64.word64OfBytesLE (bs.take 8) 0 ∧
     rb'.x1 = Arm64.word64OfBytesLE (bs.drop 8) 0⌝ ∗
    ptsToUninit rb.x0 16 ∗ ptsTo rb.x1 .full bs

private theorem leBytes64_word64OfBytesLE_pair {bs : List (BitVec 8)} (hlen : bs.length = 16) :
    Arm64.leBytes64 (Arm64.word64OfBytesLE (bs.take 8) 0) ++
      Arm64.leBytes64 (Arm64.word64OfBytesLE (bs.drop 8) 0) = bs := by
  have h1 : 0 + 8 ≤ (bs.take 8).length := by rw [List.length_take]; omega
  have h2 : 0 + 8 ≤ (bs.drop 8).length := by rw [List.length_drop]; omega
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE h1, AtomSep.Pure.leBytes64_word64OfBytesLE h2]
  simp only [List.drop_zero]
  have hdrop : (bs.drop 8).take 8 = bs.drop 8 :=
    List.take_of_length_le (by rw [List.length_drop]; omega)
  rw [List.take_take, Nat.min_self, hdrop, List.take_append_drop]

theorem stateCopyDispose_bupd_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (bs : List (BitVec 8))
    (hctx : ctx ⊢ CodeAtomLoaded stateCopyDisposeAtom pl) :
    AbiCallOk onExit (pl.atomAddr stateCopyDisposeAtom.id) ctx (stateCopyDisposeSpec bs) := by
  let preP : MachineRegs → Prop := fun rb =>
    bs.length = 16 ∧ ¬ ((rb.x1 - rb.x0).toNat + 16 ≤ 16)
  let rwIn : MachineRegs → List RWRegion := fun rb =>
    [RWRegion.init rb.x0 bs, RWRegion.uninit rb.x1 16]
  let rwOut : MachineRegs → List RWRegion := fun rb =>
    [RWRegion.init rb.x0 bs, RWRegion.init rb.x1 bs]
  let retRel : MachineRegs → BitVec 64 → BitVec 64 → Prop := fun _ r0 r1 =>
    bs.length = 16 ∧
    r0 = Arm64.word64OfBytesLE (bs.take 8) 0 ∧ r1 = Arm64.word64OfBytesLE (bs.drop 8) 0
  have hok := liftFnAtom_extractState_pairRel_sound (onExit := onExit) stateCopyDisposeAtom
    stateCopyDisposeCfg stateCopyDisposeHints stateCopyDisposeIR
    { fn := stateCopyDisposeIR, maxFuel := 1 } 2
    preP (fun _ => []) rwIn retRel rwOut
    hctx stateCopyDispose_decompiled rfl rfl rfl rfl stateCopyDispose_extracted {}
    (by
      intro rb ⟨hlen, hdisj⟩
      refine ⟨Arm64.word64OfBytesLE (bs.take 8) 0, Arm64.word64OfBytesLE (bs.drop 8) 0,
        ?_, ⟨hlen, rfl, rfl⟩⟩
      unfold evalState
      rw [show readCallArgVals rb 2 = [.i64 rb.x0, .i64 rb.x1] from rfl,
          show stateCopyDisposeIR.entry = 0 from rfl, stateCopyDispose_tv_tactic]
      have hread : readStateMem16 [] (rwIn rb) rb.x0 = some bs := by
        simp only [readStateMem16, rwIn, readRWRegions16_init, BitVec.sub_self,
          BitVec.toNat_zero, Nat.zero_add, hlen, Nat.le_refl, decide_true, ↓reduceIte,
          AtomSep.Pure.readSlice, List.drop_zero]
        rw [List.take_of_length_le (by omega)]
      have hpatch : Arm64.leBytes64 (Arm64.word64OfBytesLE (bs.take 8) 0) ++
          Arm64.leBytes64 (Arm64.word64OfBytesLE (bs.drop 8) 0) = bs :=
        leBytes64_word64OfBytesLE_pair hlen
      have hcond1 : decide ((rb.x1 - rb.x0).toNat + 16 ≤ 16) = false :=
        decide_eq_false hdisj
      have hwrite : writeRWRegions (rwIn rb) rb.x1 bs = some (rwOut rb) := by
        simp only [rwIn, rwOut, writeRWRegions, RWRegion.init, RWRegion.uninit,
          List.length_map, List.length_replicate, hlen, hcond1, Bool.false_eq_true, ↓reduceIte,
          BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add, Nat.le_refl, decide_true,
          writeOptSlice, List.take_zero, List.nil_append, List.drop_replicate, Nat.sub_self,
          List.replicate_zero, List.append_nil, Option.map_some]
      simp only [sepRegionsToMem, List.map_nil, hread, Option.bind_some, hpatch, hwrite,
        Option.map_some, BitVec.zero_or])
  refine abiCallOk_of_statePairRel_spec_conseq_bupd (Nat.le_refl 0) ?_ ?_ hok
  · intro rb
    dsimp only [stateCopyDisposeSpec, rwRegionsOwn, regionsOwn, rwIn, RWRegion.init, RWRegion.uninit, preP]
    apply pure_sepConj_elim_left; intro hlen
    have hconv : (ptsTo rb.x0 .full bs ∗ ptsToUninit rb.x1 16) ⊢
        (rwBytesOwn rb.x0 (bs.map some) ∗ rwBytesOwn rb.x1 (List.replicate 16 none)) :=
      sepConj_mono (ptsTo_to_rwBytesOwn rb.x0 bs) (ptsToUninit_to_rwBytesOwn rb.x1 16)
    refine Entails.trans hconv ?_
    refine Entails.trans (assert_pure_left (rwBytesOwn_rwBytesOwn_noOverlap rb.x0 (bs.map some)
      rb.x1 (List.replicate 16 none))) ?_
    apply pure_sepConj_elim_left; intro hno
    have hdisj : ¬ ((rb.x1 - rb.x0).toNat + 16 ≤ 16) := by
      have h0 := hno 0 16 (by omega) (by simp)
      simp only [BitVec.add_zero, List.length_map, hlen] at h0
      exact h0
    have hpreP : preP rb := ⟨hlen, hdisj⟩
    refine Entails.trans (pure_sepConj_intro_left hpreP Entails.rfl) ?_
    sep_perm
  · intro rb rb'
    dsimp only [stateCopyDisposeSpec, rwRegionsOwn, regionsOwn, rwOut, RWRegion.init, retRel]
    apply pure_sepConj_elim_left; intro ⟨hlen, hr0, hr1⟩
    have hdisp : rwBytesOwn rb.x0 (bs.map some) ⊢ |==> ptsToUninit rb.x0 16 := by
      have h := rwBytesOwn_to_ptsToUninit rb.x0 (bs.map some)
      simpa [List.length_map, hlen] using h
    have hdst : rwBytesOwn rb.x1 (bs.map some) ⊢ ptsTo rb.x1 .full bs :=
      rwBytesOwn_to_ptsTo rb.x1 bs
    have hstep1 :
        (rwBytesOwn rb.x0 (bs.map some) ∗ rwBytesOwn rb.x1 (bs.map some) ∗ emp) ∗ emp ⊢
          (|==> ptsToUninit rb.x0 16) ∗ ptsTo rb.x1 .full bs :=
      Entails.trans (by sep_perm) (sepConj_mono hdisp hdst)
    refine Entails.trans hstep1 (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
    exact pure_sepConj_intro_left ⟨hr0, hr1⟩ Entails.rfl

/-! ## T5: `undef64` Explicit Oracle (`Oracle.lean`) Positive & Negative Tests -/

-- T5a: `b #4; eor x0, x9, x9; ret` where `x9` is undef on the edge `0 → 1`
private def undefXorBytes : List (BitVec 8) :=
  leBytes32 0x14000001#32 ++ -- b #4 (off 0 -> 4)
  leBytes32 0xca090120#32 ++ -- eor x0, x9, x9
  leBytes32 0xd65f03c0#32    -- ret

def undefXorAtom : CodeAtom := {
  id := ⟨"wave4_extract_test", 4⟩
  debugName := "undef_xor_self"
  align := 4
  bytes := undefXorBytes
  relocs := []
}

private def undefXorCfg : FnMachCFG := {
  entry := 0, symSigs := []
  blocks := [
    { startOff := 0
      insts := []
      term := some { inst := .b 4#64 } },
    { startOff := 4
      insts := [{ inst := .logicalShift .W64 .EOR (.gpr 0#5) (.gpr 9#5) (.gpr 9#5) .LSL 0 }]
      term := some { inst := .ret (.gpr 30#5) } }
  ]
}

private def undefXorHints : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
  blockIns := [
    { spOff := 0, symLocs := wave4CalleeSymLocs, ssaLocs := [] },
    { spOff := 0, symLocs := wave4CalleeSymLocs, ssaLocs := [(.gpr 9#5, .i64)] }
  ]
  retRegs := [(.gpr 0#5, .i64)]
}

private def undefXorIR : IRFn := {
  name := ""
  entry := 0
  params := []
  retTys := [.i64]
  allocas := []
  blocks := [
    { params := []
      ops := [.undef64]
      term := .jump 1 [0] },
    { params := [.i64]
      ops := [.pure .xor64 [0, 0]]
      term := .ret [0] }
  ]
}

private theorem undefXor_decompiled :
    checkFnDecompiled undefXorAtom undefXorCfg undefXorHints undefXorIR = true := by
  decide +kernel

theorem undefXor_oracle_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded undefXorAtom pl) :
    AbiCallOk onExit (pl.atomAddr undefXorAtom.id) ctx
      (pureAbiSpec 0 (fun _ => True) (fun _ => []) (fun _ => 0#64)) := by
  refine liftFnAtom_pureOracle_sound undefXorAtom undefXorCfg undefXorHints undefXorIR 0
    (fun _ => True) (fun _ => []) (fun _ => 0#64) (fun _ => 2)
    hctx undefXor_decompiled rfl rfl rfl rfl {} ?_
  intro _ _ oracle
  refine ⟨1, ?_⟩
  simp [undefXorIR, evalPureFuelOracle, evalPureOpsOracle, evalPureOp, envGet, envGetList,
    Val.as64, readCallArgVals, Bind.bind, Option.bind]

-- T5b: Relational 2-reg `(x0, x1)` where `x1` is `undef64` on the `None` branch
private def undefOptStateBytes : List (BitVec 8) :=
  leBytes32 0xb40000a0#32 ++ -- cbz x0, #20 (off 0 -> 20)
  leBytes32 0xa9000020#32 ++ -- stp x0, x0, [x1, #0]
  leBytes32 0xd2800020#32 ++ -- mov x0, #1
  leBytes32 0xd2800ee1#32 ++ -- mov x1, #0x77
  leBytes32 0x14000002#32 ++ -- b #8 (off 16 -> 24)
  leBytes32 0xd2800000#32 ++ -- mov x0, #0 (off 20 -> fallthrough 24)
  leBytes32 0xd65f03c0#32    -- ret (off 24)

def undefOptStateAtom : CodeAtom := {
  id := ⟨"wave4_extract_test", 5⟩
  debugName := "undef_opt_state"
  align := 4
  bytes := undefOptStateBytes
  relocs := []
}

private def undefOptStateCfg : FnMachCFG := {
  entry := 0, symSigs := []
  blocks := [
    { startOff := 0
      insts := []
      term := some { inst := .cbz .W64 false (.gpr 0#5) 20#64 } },
    { startOff := 4
      insts := [
        { inst := .stp .W64 (.gpr 0#5) (.gpr 0#5) (.Offset (.gpr 1#5) 0#64) },
        { inst := .moveWide .W64 .MOVZ (.gpr 0#5) 1#16 0 },
        { inst := .moveWide .W64 .MOVZ (.gpr 1#5) 0x77#16 0 }
      ]
      term := some { inst := .b 8#64 } },
    { startOff := 20
      insts := [{ inst := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0 }]
      term := none },
    { startOff := 24
      insts := []
      term := some { inst := .ret (.gpr 30#5) } }
  ]
}

private def undefOptStateHints : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
  blockIns := [
    { spOff := 0, symLocs := wave4CalleeSymLocs,
      ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)] },
    { spOff := 0, symLocs := wave4CalleeSymLocs,
      ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)] },
    { spOff := 0, symLocs := wave4CalleeSymLocs,
      ssaLocs := [] },
    { spOff := 0, symLocs := wave4CalleeSymLocs,
      ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)] }
  ]
  retRegs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)]
}

private def undefOptStateIR : IRFn := {
  name := ""
  entry := 0
  params := [.i64, .i64]
  retTys := [.i64, .i64]
  allocas := []
  blocks := [
    { params := [.i64, .i64]
      ops := []
      term := .condBr (.eqZero64 1) 2 [] 1 [1, 0] },
    { params := [.i64, .i64]
      ops := [
        .storePair64 0 1 1,
        .pure (.const64 1#64) [],
        .pure (.const64 0x77#64) []
      ]
      term := .jump 3 [1, 0] },
    { params := []
      ops := [.pure (.const64 0#64) [], .undef64]
      term := .jump 3 [1, 0] },
    { params := [.i64, .i64]
      ops := []
      term := .ret [1, 0] }
  ]
}

private theorem undefOptState_decompiled :
    checkFnDecompiled undefOptStateAtom undefOptStateCfg undefOptStateHints
      undefOptStateIR = true := by
  decide +kernel

theorem undefOptState_oracle_pairRel_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded undefOptStateAtom pl) :
    AbiCallOk onExit (pl.atomAddr undefOptStateAtom.id) ctx
      (statePairRelAbiSpec 0
        (fun _ => True)
        (fun _ => [])
        (fun rb => [RWRegion.uninit rb.x1 16])
        (fun rb r0 r1 => if rb.x0 = 0#64 then r0 = 0#64 else r0 = 1#64 ∧ r1 = 0x77#64)
        (fun rb =>
          if rb.x0 = 0#64 then [RWRegion.uninit rb.x1 16]
          else [RWRegion.init rb.x1 (leBytes64 rb.x0 ++ leBytes64 rb.x0)])) := by
  refine liftFnAtom_stateOracle_pairRel_sound undefOptStateAtom undefOptStateCfg
    undefOptStateHints undefOptStateIR 2
    (fun _ => True)
    (fun _ => [])
    (fun rb => [RWRegion.uninit rb.x1 16])
    (fun rb r0 r1 => if rb.x0 = 0#64 then r0 = 0#64 else r0 = 1#64 ∧ r1 = 0x77#64)
    (fun rb =>
      if rb.x0 = 0#64 then [RWRegion.uninit rb.x1 16]
      else [RWRegion.init rb.x1 (leBytes64 rb.x0 ++ leBytes64 rb.x0)])
    (fun _ => 3)
    hctx undefOptState_decompiled rfl rfl rfl rfl {} ?_
  intro rb _ oracle
  rw [show readCallArgVals rb 2 = [.i64 rb.x0, .i64 rb.x1] from rfl]
  by_cases h0 : rb.x0 = 0#64
  · refine ⟨0#64, oracle 0, 1, ?_, by simp [h0]⟩
    simp only [undefOptStateIR, evalStateFuelOracle, evalStateOpsOracle, evalPureOp, evalCond,
      envGet, envGetList, Val.as64, List.reverse, List.reverseAux,
      List.getElem?_cons_zero, List.getElem?_cons_succ,
      Bind.bind, Option.bind, h0, beq_self_eq_true, ↓reduceIte]
  · refine ⟨1#64, 0x77#64, 0, ?_, by simp [h0]⟩
    have hbeq : (rb.x0 == 0#64) = false := beq_false_of_ne h0
    have hlen16 : (leBytes64 rb.x0 ++ leBytes64 rb.x0).length = 16 := rfl
    simp only [undefOptStateIR, evalStateFuelOracle, evalStateOpsOracle, evalPureOp, evalCond,
      envGet, envGetList, Val.as64, List.reverse, List.reverseAux,
      List.getElem?_cons_zero, List.getElem?_cons_succ,
      Bind.bind, Option.bind, h0, hbeq, Bool.false_eq_true, ↓reduceIte,
      writeRWRegions, RWRegion.uninit, RWRegion.init, BitVec.sub_self, BitVec.toNat_zero,
      Nat.zero_add, hlen16, List.length_replicate, Nat.le_refl, decide_true,
      writeOptSlice, List.take_zero, List.nil_append, List.length_map, List.drop_replicate,
      Nat.sub_self, List.replicate_zero, List.append_nil]

-- T5 negative tests: deterministic evaluators reject `undef64`, and escaping `undef64` diverges
private def escapingUndefIR : IRFn := {
  name := ""
  entry := 0
  params := []
  retTys := [.i64]
  allocas := []
  blocks := [{ params := [], ops := [.undef64], term := .ret [0] }]
}

private theorem t5_undef_negative_cases :
    evalPureOps (fun _ => 0#64) [] [.undef64] [] = none ∧
    evalStateOps (fun _ => 0#64) [] [.undef64] [] [] = none ∧
    extractPure undefXorIR = none ∧
    extractState undefOptStateIR = none ∧
    evalPureFuelOracle escapingUndefIR (fun _ => 0#64) [] (fun _ => 1#64) 1 0 [] 0 =
      some ([.i64 1#64], 1) ∧
    evalPureFuelOracle escapingUndefIR (fun _ => 0#64) [] (fun _ => 2#64) 1 0 [] 0 =
      some ([.i64 2#64], 1) := by
  decide +kernel

/-- error: Tactic `decide` proved that the proposition
  (evalPureOps (fun x => 0#64) [] [Op.undef64] []).isSome = true
is false -/
#guard_msgs in
private theorem neg_t5_det_pure_rejects_undef64 :
    (evalPureOps (fun _ => 0#64) [] [.undef64] []).isSome = true := by
  decide +kernel

/-- error: Tactic `decide` proved that the proposition
  (evalStateOps (fun x => 0#64) [] [Op.undef64] [] []).isSome = true
is false -/
#guard_msgs in
private theorem neg_t5_det_state_rejects_undef64 :
    (evalStateOps (fun _ => 0#64) [] [.undef64] [] []).isSome = true := by
  decide +kernel

/-- error: Tactic `decide` proved that the proposition
  evalPureFuelOracle escapingUndefIR (fun x => 0#64) [] (fun x => 1#64) 1 0 [] 0 =
    evalPureFuelOracle escapingUndefIR (fun x => 0#64) [] (fun x => 2#64) 1 0 [] 0
is false -/
#guard_msgs in
private theorem neg_t5_escaping_undef_oracles_diverge :
    evalPureFuelOracle escapingUndefIR (fun _ => 0#64) [] (fun _ => 1#64) 1 0 [] 0 =
      evalPureFuelOracle escapingUndefIR (fun _ => 0#64) [] (fun _ => 2#64) 1 0 [] 0 := by
  decide +kernel

/-! ## T9: `#print axioms` Pinning All New Wave 4 Core & End-to-End Theorems -/

/-- info: 'VDec.Extract.readMemRegions16_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VDec.Extract.readMemRegions16_sound

/-- info: 'VDec.Extract.evalPureOps_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VDec.Extract.evalPureOps_sound

/-- info: 'VDec.Extract.liftFnAtom_pure_pairRel_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VDec.Extract.liftFnAtom_pure_pairRel_sound

/-- info: 'VDec.Extract.liftFnAtom_extractPure_pairRel_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VDec.Extract.liftFnAtom_extractPure_pairRel_sound

/-- info: 'VDec.Extract.abiCallOk_of_purePairRel_spec_conseq_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VDec.Extract.abiCallOk_of_purePairRel_spec_conseq_ctx

/-- info: 'VDec.Extract.readRWRegions16_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VDec.Extract.readRWRegions16_sound

/-- info: 'VDec.Extract.readStateMem16_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VDec.Extract.readStateMem16_sound

/-- info: 'VDec.Extract.evalStateOps_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VDec.Extract.evalStateOps_sound

/-- info: 'VDec.Extract.liftFnAtom_state_pairRel_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VDec.Extract.liftFnAtom_state_pairRel_sound

/-- info: 'VDec.Extract.liftFnAtom_extractState_pairRel_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VDec.Extract.liftFnAtom_extractState_pairRel_sound

/-- info: 'VDec.Extract.abiCallOk_of_statePairRel_spec_conseq_bupd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VDec.Extract.abiCallOk_of_statePairRel_spec_conseq_bupd

/-- info: 'VDec.Extract.abiCallOk_of_statePairRel_spec_conseq_bupd_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VDec.Extract.abiCallOk_of_statePairRel_spec_conseq_bupd_ctx

/-- info: 'VDec.Extract.evalPureOpsOracle_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VDec.Extract.evalPureOpsOracle_sound

/-- info: 'VDec.Extract.evalPureFuelOracle_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VDec.Extract.evalPureFuelOracle_sound

/-- info: 'VDec.Extract.evalStateOpsOracle_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VDec.Extract.evalStateOpsOracle_sound

/-- info: 'VDec.Extract.evalStateFuelOracle_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VDec.Extract.evalStateFuelOracle_sound

/-- info: 'VDec.Extract.liftFnAtom_pureOracle_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VDec.Extract.liftFnAtom_pureOracle_sound

/-- info: 'VDec.Extract.liftFnAtom_stateOracle_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VDec.Extract.liftFnAtom_stateOracle_sound

/-- info: 'VDec.Extract.liftFnAtom_stateOracle_pairRel_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VDec.Extract.liftFnAtom_stateOracle_pairRel_sound

/-- info: 'VDec.Testing.loadDFmov_abi_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms loadDFmov_abi_ok

/-- info: 'VDec.Testing.purePairRel_custom_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms purePairRel_custom_ok

/-- info: 'VDec.Testing.stateCopyDispose_bupd_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stateCopyDispose_bupd_ok

/-- info: 'VDec.Testing.undefXor_oracle_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms undefXor_oracle_ok

/-- info: 'VDec.Testing.undefOptState_oracle_pairRel_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms undefOptState_oracle_pairRel_ok

end VDec.Testing
