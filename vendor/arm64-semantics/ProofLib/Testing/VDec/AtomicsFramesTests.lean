/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Extract.MonadicBridge
import ProofLib.VDec.Lift.FnCert
import ProofLib.Pure.Bytes
import ProofLib.Sep.Tactics

/-!
# VDec Wave 7.5 Atomics, General Frames, `.ldst128Lo12`, & `v0` ABI End-to-End Tests

End-to-end verification tests covering Wave 7.5 AArch64 ISA and ABI additions directly from
assembled `CodeAtom` bytes through `checkFnDecompiled_of_perBlock ... (by decide +kernel)` to
closed `AtomSep.AbiCallOk` theorems with strict `[propext, Classical.choice, Quot.sound]` pins:
1. **`scAtomicRmwCas_abiCallOk`**: `dmb ish; ldar x8, [x0]; add x8, x8, #1; stlr x8, [x0];
   ldadd x1, x9, [x0]; cas x9, x2, [x0]; mov x0, x9; ret` via
   `MProg.{readAtomic,writeAtomic,atomicRmwOp,casOp}`.
2. **`llscInc_abiCallOk`**: LL/SC exclusive atomic increment loop
   `ldaxr x8, [x0]; add x9, x8, #1; stlxr w10, x9, [x0]; cbnz w10, -12; mov x0, x8; ret`
   proved by induction on `exclFuel k` via `MProgOk.stxrOp` + `Reaches.intro_exclFuel`.
3. **`singleRegSpAndEntrySpAlloca_abiCallOk`**: single-register SP pre/post-index spills and
   `EntrySp+imm` escaped alloca folding (`str x21, [sp, #-32]!; ...; ldr x21, [sp], #32; ret`).
4. **`v0ArgAndLdst128Lo12_abiCallOk`**: `v0` FP/SIMD entry argument via `liftFnAtom_abi_locs_sound`
   combined with `.ldst128Lo12` `adrp x8, sym; ldr q1, [x8, :lo12:sym]; fmov ...; ret`.
-/

set_option autoImplicit false

namespace VDec.Testing.AtomicsFrames

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VDec.IR VDec.Lift VDec.Extract

private def emptyLay : FrameLayout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
private def calleeSymLocs : List (Loc × SymVal) :=
  CalleeReg.all.map fun c => (.gpr c.toIdx, .savedCallee c)
private def mkEntryBin (ssaLocs : List (Loc × Ty)) : FnBlockInHint :=
  { spOff := 0, symLocs := calleeSymLocs, ssaLocs := ssaLocs, hasFlags := false }

private theorem readOptBytes_map_some : ∀ bs : List (BitVec 8), readOptBytes (bs.map some) = some bs
  | [] => rfl
  | _ :: rest => by simp [readOptBytes, readOptBytes_map_some rest]
private theorem readRW1_hit (p v : BitVec 64) :
    readRWRegions [RWRegion.init p (Arm64.leBytes64 v)] p .X64 = .hit (Arm64.leBytes64 v) := by
  have htake : (Arm64.leBytes64 v).take 8 = Arm64.leBytes64 v :=
    List.take_of_length_le (by simp [AtomSep.Pure.leBytes64_length])
  simp only [readRWRegions, RWRegion.init, List.length_map, AtomSep.Pure.leBytes64_length,
    BitVec.sub_self, BitVec.toNat_zero, MemWidth.bytes, Nat.zero_add, Nat.le_refl, decide_true,
    ↓reduceIte, readOptSlice, List.drop_zero, ← List.map_take, htake, readOptBytes_map_some]
private theorem readStateMem1_some (p v : BitVec 64) :
    readStateMem [] [RWRegion.init p (Arm64.leBytes64 v)] p .X64 = some (Arm64.leBytes64 v) := by
  simp only [readStateMem, readRW1_hit]
private theorem writeRW1_some (p v w : BitVec 64) :
    writeRWRegions [RWRegion.init p (Arm64.leBytes64 v)] p (Arm64.leBytes64 w) =
      some [RWRegion.init p (Arm64.leBytes64 w)] := by
  have hdrop : ((Arm64.leBytes64 v).map some).drop 8 = [] :=
    List.drop_of_length_le (by simp [AtomSep.Pure.leBytes64_length])
  simp only [writeRWRegions, RWRegion.init, List.length_map, AtomSep.Pure.leBytes64_length,
    BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add, Nat.le_refl, decide_true, ↓reduceIte,
    writeOptSlice, List.take_zero, List.nil_append, hdrop, List.append_nil]

/-! ## 1. `DMB ISH` + `LDAR` + `STLR` + `LDADD` + `CAS` End-to-End `AtomSep.AbiCallOk` -/

/-- Assembled AArch64 `sc_atomic_rmw_cas(x0 = ptr, x1 = delta, x2 = swapVal)` (32 bytes):
    `dmb ish; ldar x8, [x0]; add x8, x8, #1; stlr x8, [x0]; ldadd x1, x9, [x0];
     cas x9, x2, [x0]; mov x0, x9; ret`. -/
@[expose] public def scAtomicRmwCasAtom : CodeAtom :=
  { id := ⟨"sc_atomic_rmw_cas", 1⟩, debugName := ".text.sc_atomic_rmw_cas", align := 4, relocs := [],
    bytes := [0xbf#8, 0x3b#8, 0x03#8, 0xd5#8, 0x08#8, 0xfc#8, 0xdf#8, 0xc8#8, 0x08#8, 0x05#8,
      0x00#8, 0x91#8, 0x08#8, 0xfc#8, 0x9f#8, 0xc8#8, 0x09#8, 0x00#8, 0x21#8, 0xf8#8, 0x02#8,
      0x7c#8, 0xa9#8, 0xc8#8, 0xe0#8, 0x03#8, 0x09#8, 0xaa#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8] }

/-- ABI contract for `sc_atomic_rmw_cas(ptr, delta, swapVal)` on an aligned 64-bit word holding `v`:
    increments by `1`, atomically adds `delta`, CASes against `v + 1` to `swapVal`, returns `v + 1 + delta`. -/
@[expose] public def scAtomicRmwCasAbiSpec (v : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre rb := ⌜MemWidth.X64.isAligned rb.x0 = true⌝ ∗ ptsTo rb.x0 .full (Arm64.leBytes64 v)
  post rb rb' :=
    let v2 := (v + 1#64) + rb.x1
    let final := if rb.x1 == 0#64 then rb.x2 else v2
    ⌜rb'.x0 = v2⌝ ∗ ptsTo rb.x0 .full (Arm64.leBytes64 final)

private def scAtomicRmwCasMach : FnMachCFG :=
  { entry := 0, symSigs := [], blocks := [{
      startOff := 0, term := some { inst := .ret (.gpr 30#5) }
      insts := [
        { inst := .barrier 0xb#4 0x5#3 }, { inst := .ldarStlr .X64 true (.gpr 0#5) (.gpr 8#5) },
        { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
        { inst := .ldarStlr .X64 false (.gpr 0#5) (.gpr 8#5) },
        { inst := .atomicRmw .ADD .X64 false false (.gpr 1#5) (.gpr 0#5) (.gpr 9#5) },
        { inst := .cas .X64 false false (.gpr 9#5) (.gpr 0#5) (.gpr 2#5) },
        { inst := .logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 9#5) .LSL 0 }] }] }

private def scAtomicRmwCasHints : FnHints :=
  { layout := emptyLay, retRegs := [(.gpr 0#5, .i64)]
    blockIns := [mkEntryBin [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)]] }
private def scAtomicRmwCasIR : IRFn :=
  { name := "", entry := 0, params := [.i64, .i64, .i64], retTys := [.i64], allocas := []
    blocks := [{
      params := [.i64, .i64, .i64], term := .ret [0]
      ops := [.loadAtomic .X64 true 2, .pure (.const64 1#64) [], .pure .add64 [1, 0],
        .storeAtomic .X64 5 0, .atomicRmw .ADD .X64 true 5 4, .cas .X64 true 6 0 4,
        .pure (.const64 0#64) [], .pure .or64 [0, 1]] }] }
private theorem scAtomicRmwCas_decompiled :
    checkFnDecompiled scAtomicRmwCasAtom scAtomicRmwCasMach scAtomicRmwCasHints scAtomicRmwCasIR = true :=
  checkFnDecompiled_of_perBlock [([], scAtomicRmwCasAtom.bytes)] [] [0]
    (by decide +kernel) (.cons (by decide +kernel) .nil) (.cons (by decide +kernel) .nil)
private theorem scAtomicRmwCas_monadic_eq (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (p0 p1 p2 : BitVec 64) :
    evalMonadicFuel scAtomicRmwCasIR symAddr ab 1 0 [.i64 p0, .i64 p1, .i64 p2] =
      .readAtomic p0 .X64 fun bs3 =>
        .writeAtomic p0 .X64 (Arm64.leBytes64 (Arm64.word64OfBytesLE bs3 0 + 1#64))
          (.atomicRmwOp .ADD .X64 p0 p1 fun bs6 =>
            .casOp .X64 p0 (Arm64.word64OfBytesLE bs6 0) p2 fun bs7 =>
              .ret [.i64 (0#64 ||| Arm64.word64OfBytesLE bs7 0)]) := rfl

public theorem scAtomicRmwCas_abiCallOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ CodeAtomLoaded scAtomicRmwCasAtom pl)
    (v : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr scAtomicRmwCasAtom.id) ctx (scAtomicRmwCasAbiSpec v) := by
  refine liftFnAtom_monadic_sound scAtomicRmwCasAtom scAtomicRmwCasMach scAtomicRmwCasHints
    scAtomicRmwCasIR (calleeEnvEmpty pl []) (scAtomicRmwCasAbiSpec v) 3 1
    (fun _ => []) (fun rb => [RWRegion.init rb.x0 (Arm64.leBytes64 v)])
    (fun rb => ⌜MemWidth.X64.isAligned rb.x0 = true⌝ ∗ emp) (fun _ => 1)
    hctx scAtomicRmwCas_decompiled (by decide +kernel) rfl rfl rfl rfl {} calleeAbiEnv_empty ?_ ?_
  · intro rb; dsimp only [scAtomicRmwCasAbiSpec]
    refine pure_sepConj_elim_left fun hal => Entails.trans ?_ (bupd_intro _)
    simp only [rwRegionsOwn, regionsOwn, RWRegion.init, sepConj_emp]
    exact Entails.trans (ptsTo_to_rwBytesOwn rb.x0 (Arm64.leBytes64 v))
      (Entails.trans (pure_sepConj_intro_left hal Entails.rfl) (by sep_perm))
  · intro rb ab
    rw [show readCallArgVals rb 3 = [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2] from rfl,
      show scAtomicRmwCasIR.entry = 0 from rfl, scAtomicRmwCas_monadic_eq,
      show scAtomicRmwCasIR.allocas = [] from rfl]
    simp only [allocasToRWRegions, List.nil_append]
    refine .pure_left fun hal => .readAtomic hal (readStateMem1_some rb.x0 v) ?_
    rw [AtomSep.Pure.word64OfBytesLE_leBytes64]
    refine .writeAtomic hal (AtomSep.Pure.leBytes64_length _) (writeRW1_some rb.x0 v (v + 1#64)) ?_
    have hrmwEq : encodeAtomicRmwBytes .ADD .X64 (Arm64.leBytes64 (v + 1#64)) (.i64 rb.x1) =
        Arm64.leBytes64 ((v + 1#64) + rb.x1) := by
      simp [encodeAtomicRmwBytes, decodeUnsigned64, Arm64.evalAtomicOp, encodeStoreVal, Val.as64,
        AtomSep.Pure.word64OfBytesLE_leBytes64]
    refine .atomicRmwOp hal (readRW1_hit rb.x0 (v + 1#64))
      (by rw [hrmwEq]; exact writeRW1_some rb.x0 (v + 1#64) ((v + 1#64) + rb.x1)) ?_
    rw [AtomSep.Pure.word64OfBytesLE_leBytes64]
    have hcasEq : encodeCasBytes .X64 (Arm64.leBytes64 ((v + 1#64) + rb.x1))
        (.i64 (v + 1#64)) (.i64 rb.x2) =
        Arm64.leBytes64 (if rb.x1 == 0#64 then rb.x2 else (v + 1#64) + rb.x1) := by
      have hiff : (((v + 1#64) + rb.x1) == (v + 1#64)) = (rb.x1 == 0#64) := by
        by_cases hx : rb.x1 = 0#64
        · rw [hx]; simp
        · have hne : (v + 1#64) + rb.x1 ≠ v + 1#64 := fun heq => hx (by bv_omega)
          simp [beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr hx]
      simp only [encodeCasBytes, decodeUnsigned64, casExpectedVal, encodeStoreVal, Val.as64,
        AtomSep.Pure.word64OfBytesLE_leBytes64, hiff]
      split <;> rfl
    refine .casOp hal (readRW1_hit rb.x0 ((v + 1#64) + rb.x1))
      (by rw [hcasEq]; exact writeRW1_some rb.x0 ((v + 1#64) + rb.x1) _) (.ret ?_)
    rw [AtomSep.Pure.word64OfBytesLE_leBytes64, BitVec.zero_or]
    simp only [rwRegionsOwn, regionsOwn, RWRegion.init, abiCallPost, scAtomicRmwCasAbiSpec,
      allocasUninit, sepConj_emp]
    rw [show regsOfArgs [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2] =
      { x0 := rb.x0, x1 := rb.x1, x2 := rb.x2 } from rfl]
    exact Entails.trans (rwBytesOwn_to_ptsTo rb.x0 _)
      (Entails.trans (pure_sepConj_intro_left rfl Entails.rfl) (bupd_intro _))

/-! ## 2. LL/SC Exclusive Atomic Increment Loop (`LDAXR` + `STLXR` + `CBNZ`) -/

/-- Assembled AArch64 `llsc_inc(x0 = ptr)` (24 bytes):
    `ldaxr x8, [x0]; add x9, x8, #1; stlxr w10, x9, [x0]; cbnz w10, -12; mov x0, x8; ret`. -/
@[expose] public def llscIncAtom : CodeAtom :=
  { id := ⟨"llsc_inc", 1⟩, debugName := ".text.llsc_inc", align := 4, relocs := [],
    bytes := [0x08#8, 0xfc#8, 0x5f#8, 0xc8#8, 0x09#8, 0x05#8, 0x00#8, 0x91#8, 0x09#8, 0xfc#8,
      0x0a#8, 0xc8#8, 0xaa#8, 0xff#8, 0xff#8, 0x35#8, 0xe0#8, 0x03#8, 0x08#8, 0xaa#8, 0xc0#8,
      0x03#8, 0x5f#8, 0xd6#8] }

/-- Clean `exclFuel`-free ABI contract for `llsc_inc(ptr)`: atomically increments the aligned
    64-bit word at `ptr` from `v` to `v + 1` and returns the old value `v`. -/
@[expose] public def llscIncAbiSpec (v : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre rb := ⌜MemWidth.X64.isAligned rb.x0 = true⌝ ∗ ptsTo rb.x0 .full (Arm64.leBytes64 v)
  post rb rb' := ⌜rb'.x0 = v⌝ ∗ ptsTo rb.x0 .full (Arm64.leBytes64 (v + 1#64))

private def llscIncMach : FnMachCFG :=
  { entry := 0, symSigs := [], blocks := [
      { startOff := 0,
        insts := [{ inst := .ldxr .X64 true (.gpr 0#5) (.gpr 8#5) },
          { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 8#5) 1#12 false },
          { inst := .stxr .X64 true (.gpr 10#5) (.gpr 0#5) (.gpr 9#5) }],
        term := some { inst := .cbz .W32 true (.gpr 10#5) 0xfffffffffffffff4#64 } },
      { startOff := 16,
        insts := [{ inst := .logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 8#5) .LSL 0 }],
        term := some { inst := .ret (.gpr 30#5) } }] }

private def llscIncHints : FnHints :=
  { layout := emptyLay, retRegs := [(.gpr 0#5, .i64)],
    blockIns := [mkEntryBin [(.gpr 0#5, .i64)], mkEntryBin [(.gpr 8#5, .i64)]] }
private def llscIncIR : IRFn :=
  { name := "", entry := 0, params := [.i64], retTys := [.i64], allocas := [], blocks := [
      { params := [.i64], term := .condBr (.neZero32 0) 0 [4] 1 [3],
        ops := [.loadAtomic .X64 true 0, .pure (.const64 1#64) [], .pure .add64 [1, 0], .stxr .X64 3 0] },
      { params := [.i64], ops := [.pure (.const64 0#64) [], .pure .or64 [0, 1]], term := .ret [0] }] }
private theorem llscInc_decompiled :
    checkFnDecompiled llscIncAtom llscIncMach llscIncHints llscIncIR = true :=
  checkFnDecompiled_of_perBlock
    [([], llscIncAtom.bytes.take 16), ([], llscIncAtom.bytes.drop 16)] [] [0, 16]
    (by decide +kernel)
    (.cons (by decide +kernel) (.cons (by decide +kernel) .nil))
    (.cons (by decide +kernel) (.cons (by decide +kernel) .nil))
private theorem llscInc_step_eq (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (fuel : Nat) (p : BitVec 64) :
    evalMonadicFuel llscIncIR symAddr ab (fuel + 2) 0 [.i64 p] =
      .readAtomic p .X64 fun bs =>
        .stxrOp .X64 p (Arm64.leBytes64 (Arm64.word64OfBytesLE bs 0 + 1#64)) fun st =>
          if st != 0#32 then evalMonadicFuel llscIncIR symAddr ab (fuel + 1) 0 [.i64 p]
          else .ret [.i64 (0#64 ||| Arm64.word64OfBytesLE bs 0)] := rfl

private theorem llscInc_mprogOk (callees : CalleeEnv) (ab : AllocaId → BitVec 64)
    (tailPost : List Val → SepProp) (p v : BitVec 64) (hal : MemWidth.X64.isAligned p = true)
    (Q : List Val → List RWRegion → SepProp)
    (hret : rwRegionsOwn [RWRegion.init p (Arm64.leBytes64 (v + 1#64))] ∗ regionsOwn [] ∗ emp ⊢
      |==> Q [.i64 v] [RWRegion.init p (Arm64.leBytes64 (v + 1#64))]) (k : Nat) :
    MProgOk callees [] tailPost
      (evalMonadicFuel llscIncIR callees.symAddr ab (k + 2) 0 [.i64 p])
      [RWRegion.init p (Arm64.leBytes64 v)] (exclFuel k ∗ emp) Q := by
  induction k with
  | zero =>
    rw [llscInc_step_eq]; refine .readAtomic hal (readStateMem1_some p v) ?_
    rw [AtomSep.Pure.word64OfBytesLE_leBytes64]
    refine .stxrOp (fuel := 0) (R := emp) hal (AtomSep.Pure.leBytes64_length _)
      (readRW1_hit p v) (writeRW1_some p v (v + 1#64)) Entails.rfl ?_ (fun h => by omega)
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, BitVec.zero_or]
    exact .ret (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_elim_right _ _))) hret)
  | succ k ih =>
    rw [llscInc_step_eq]; refine .readAtomic hal (readStateMem1_some p v) ?_
    rw [AtomSep.Pure.word64OfBytesLE_leBytes64]
    refine .stxrOp (fuel := k + 1) (R := emp) hal (AtomSep.Pure.leBytes64_length _)
      (readRW1_hit p v) (writeRW1_some p v (v + 1#64)) Entails.rfl ?_ (fun _ => ?_)
    · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, BitVec.zero_or]
      exact .ret (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_elim_right _ _))) hret)
    · simp only [show (1#32 != 0#32) = true from rfl, ↓reduceIte, Nat.add_sub_cancel]; exact ih

private theorem llscInc_abiCallOk_fuel {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ CodeAtomLoaded llscIncAtom pl)
    (v : BitVec 64) (k : Nat) :
    AbiCallOk onExit (pl.atomAddr llscIncAtom.id) ctx
      { llscIncAbiSpec v with pre := fun rb => exclFuel k ∗ (llscIncAbiSpec v).pre rb } := by
  refine liftFnAtom_monadic_sound llscIncAtom llscIncMach llscIncHints llscIncIR
    (calleeEnvEmpty pl [])
    { llscIncAbiSpec v with pre := fun rb => exclFuel k ∗ (llscIncAbiSpec v).pre rb } 1 1
    (fun _ => []) (fun rb => [RWRegion.init rb.x0 (Arm64.leBytes64 v)])
    (fun rb => ⌜MemWidth.X64.isAligned rb.x0 = true⌝ ∗ (exclFuel k ∗ emp)) (fun _ => k + 2)
    hctx llscInc_decompiled (by decide +kernel) rfl rfl rfl rfl {} calleeAbiEnv_empty ?_ ?_
  · intro rb; dsimp only [llscIncAbiSpec]
    have hperm : exclFuel k ∗ (⌜MemWidth.X64.isAligned rb.x0 = true⌝ ∗ ptsTo rb.x0 .full (Arm64.leBytes64 v)) ⊢
        ⌜MemWidth.X64.isAligned rb.x0 = true⌝ ∗ (exclFuel k ∗ ptsTo rb.x0 .full (Arm64.leBytes64 v)) := by sep_perm
    refine Entails.trans hperm (pure_sepConj_elim_left fun hal => Entails.trans ?_ (bupd_intro _))
    simp only [rwRegionsOwn, regionsOwn, RWRegion.init, sepConj_emp]
    exact Entails.trans (sepConj_mono Entails.rfl (ptsTo_to_rwBytesOwn rb.x0 _))
      (Entails.trans (pure_sepConj_intro_left hal Entails.rfl) (by sep_perm))
  · intro rb ab
    rw [show readCallArgVals rb 1 = [.i64 rb.x0] from rfl,
      show llscIncIR.entry = 0 from rfl, show llscIncIR.allocas = [] from rfl]
    simp only [allocasToRWRegions, List.nil_append]
    refine .pure_left fun hal => llscInc_mprogOk _ ab _ rb.x0 v hal _ ?_ k
    simp only [rwRegionsOwn, regionsOwn, RWRegion.init, abiCallPost, llscIncAbiSpec,
      allocasUninit, sepConj_emp]
    rw [show regsOfArgs [.i64 rb.x0] = { x0 := rb.x0 } from rfl]
    exact Entails.trans (rwBytesOwn_to_ptsTo rb.x0 _)
      (Entails.trans (pure_sepConj_intro_left trivial Entails.rfl) (bupd_intro _))

public theorem llscInc_abiCallOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ CodeAtomLoaded llscIncAtom pl)
    (v : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr llscIncAtom.id) ctx (llscIncAbiSpec v) := by
  intro rb cap hsp hcap
  refine Reaches.intro_exclFuel fun k =>
    Reaches.conseq ?_ (fun _ => Entails.rfl) (llscInc_abiCallOk_fuel hctx v k rb cap hsp hcap)
  show exclFuel k ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (llscIncAbiSpec v).pre rb ⊢
    ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (exclFuel k ∗ (llscIncAbiSpec v).pre rb)
  sep_perm

/-! ## 3. Single-Register SP Pre/Post-Index & `EntrySp+imm` Escaped Alloca Folding -/

/-- Assembled AArch64 `single_reg_sp_alloca(x0, x1)` (36 bytes):
    `str x21, [sp, #-32]!; mov x21, x0; add x8, sp, #8; add x8, x8, #8; str x1, [x8];
     ldr x0, [sp, #16]; add x0, x0, x21; ldr x21, [sp], #32; ret`. -/
@[expose] public def singleRegSpAllocaAtom : CodeAtom :=
  { id := ⟨"single_reg_sp_alloca", 1⟩, debugName := ".text.single_reg_sp_alloca", align := 4, relocs := [],
    bytes := [0xf5#8, 0x0f#8, 0x1e#8, 0xf8#8, 0xf5#8, 0x03#8, 0x00#8, 0xaa#8, 0xe8#8, 0x23#8,
      0x00#8, 0x91#8, 0x08#8, 0x21#8, 0x00#8, 0x91#8, 0x01#8, 0x01#8, 0x00#8, 0xf9#8, 0xe0#8,
      0x0b#8, 0x40#8, 0xf9#8, 0x00#8, 0x00#8, 0x15#8, 0x8b#8, 0xf5#8, 0x07#8, 0x42#8, 0xf8#8,
      0xc0#8, 0x03#8, 0x5f#8, 0xd6#8] }

/-- ABI contract for `single_reg_sp_alloca(x0, x1)`: 32-byte frame with single-reg `x21`
    pre/post-index spill/restore and escaped 16-byte alloca at `[sp, #16]`, returning `x1 + x0`. -/
@[expose] public def singleRegSpAllocaAbiSpec : AbiSpec where
  stackNeed := 32
  pre _ := emp
  post rb rb' := ⌜rb'.x0 = rb.x1 + rb.x0⌝

private def singleRegSpAllocaMach : FnMachCFG :=
  { entry := 0, symSigs := [], blocks := [{
      startOff := 0, term := some { inst := .ret (.gpr 30#5) }
      insts := [
        { inst := .str .X64 (.gpr 21#5) (.PreIndex .sp 0xffffffffffffffe0#64) },
        { inst := .logicalShift .W64 .ORR (.gpr 21#5) .xzr (.gpr 0#5) .LSL 0 },
        { inst := .addSubImm .W64 .ADD (.gpr 8#5) .sp 8#12 false },
        { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 8#12 false },
        { inst := .str .X64 (.gpr 1#5) (.Offset (.gpr 8#5) 0#64) },
        { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset .sp 0x10#64) },
        { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 21#5) .LSL 0 },
        { inst := .ldr .W64 .X64 false (.gpr 21#5) (.PostIndex .sp 0x20#64) }] }] }

private def singleRegSpAllocaHints : FnHints :=
  { layout := { frameSize := 32, maxCalleeStack := 0, regions := [.slot 0 0 8, .pad 8 8, .alloca 0 16 16] }
    blockIns := [mkEntryBin [(.gpr 0#5, .i64), (.gpr 1#5, .i64)]], retRegs := [(.gpr 0#5, .i64)] }
private def singleRegSpAllocaIR : IRFn :=
  { name := "", entry := 0, params := [.i64, .i64], retTys := [.i64], allocas := [16]
    blocks := [{
      params := [.i64, .i64], term := .ret [0]
      ops := [.pure (.const64 0#64) [], .pure .or64 [0, 2], .pure (.allocaAddr 0 0) [],
        .store .X64 0 3, .pure (.allocaAddr 0 0) [], .load .X64 false true 0, .pure .add64 [0, 3]] }] }
private theorem singleRegSpAlloca_decompiled :
    checkFnDecompiled singleRegSpAllocaAtom singleRegSpAllocaMach singleRegSpAllocaHints
      singleRegSpAllocaIR = true :=
  checkFnDecompiled_of_perBlock [([], singleRegSpAllocaAtom.bytes)] [] [0]
    (by decide +kernel) (.cons (by decide +kernel) .nil) (.cons (by decide +kernel) .nil)
private theorem singleRegSpAlloca_monadic_eq (symAddr : SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) (p0 p1 : BitVec 64) :
    evalMonadicFuel singleRegSpAllocaIR symAddr ab 1 0 [.i64 p0, .i64 p1] =
      .writeMem (ab 0 + 0#64) (Arm64.leBytes64 p1)
        (.readMem (ab 0 + 0#64) .X64 fun bs =>
          .ret [.i64 (Arm64.word64OfBytesLE bs 0 + (0#64 ||| p0))]) := rfl

public theorem singleRegSpAndEntrySpAlloca_abiCallOk {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded singleRegSpAllocaAtom pl) :
    AbiCallOk onExit (pl.atomAddr singleRegSpAllocaAtom.id) ctx singleRegSpAllocaAbiSpec := by
  refine liftFnAtom_monadic_sound singleRegSpAllocaAtom singleRegSpAllocaMach
    singleRegSpAllocaHints singleRegSpAllocaIR (calleeEnvEmpty pl []) singleRegSpAllocaAbiSpec
    2 1 (fun _ => []) (fun _ => []) (fun _ => emp) (fun _ => 1)
    hctx singleRegSpAlloca_decompiled (by decide +kernel) rfl rfl rfl rfl {} calleeAbiEnv_empty ?_ ?_
  · intro _; simp only [singleRegSpAllocaAbiSpec, rwRegionsOwn, regionsOwn, sepConj_emp]
    exact bupd_intro emp
  · intro rb ab
    rw [show readCallArgVals rb 2 = [.i64 rb.x0, .i64 rb.x1] from rfl,
      show singleRegSpAllocaIR.entry = 0 from rfl, singleRegSpAlloca_monadic_eq,
      show singleRegSpAllocaIR.allocas = [16] from rfl]
    simp only [allocasToRWRegions, List.append_nil, BitVec.add_zero]
    let obs1 : List (Option (BitVec 8)) := (Arm64.leBytes64 rb.x1).map some ++ List.replicate 8 none
    have hwrite : writeRWRegions [RWRegion.uninit (ab 0) 16] (ab 0) (Arm64.leBytes64 rb.x1) =
        some [(ab 0, obs1)] := by
      simp only [writeRWRegions, RWRegion.uninit, BitVec.sub_self, BitVec.toNat_zero,
        List.length_map, AtomSep.Pure.leBytes64_length, List.length_replicate, Nat.zero_add,
        show 8 ≤ 16 by omega, decide_true, ↓reduceIte, writeOptSlice, List.take_zero,
        List.nil_append, List.drop_replicate, show 16 - 8 = 8 by omega, obs1]
    have hread : readStateMem [] [(ab 0, obs1)] (ab 0) .X64 = some (Arm64.leBytes64 rb.x1) := by
      have hlen1 : obs1.length = 16 := by simp [obs1, AtomSep.Pure.leBytes64_length]
      have htake8 : obs1.take 8 = (Arm64.leBytes64 rb.x1).map some := by
        simp [obs1, AtomSep.Pure.leBytes64_length]
      simp only [readStateMem, readRWRegions, hlen1, BitVec.sub_self, BitVec.toNat_zero,
        MemWidth.bytes, Nat.zero_add, show 8 ≤ 16 by omega, decide_true, ↓reduceIte,
        readOptSlice, List.drop_zero, htake8, readOptBytes_map_some]
    refine .writeMem hwrite (.readMem hread ?_)
    rw [AtomSep.Pure.word64OfBytesLE_leBytes64, BitVec.zero_or]
    have hmatch : AllocaRegionsMatch ab [16] [(ab 0, obs1)] :=
      ⟨rfl, by simp [obs1, AtomSep.Pure.leBytes64_length], trivial⟩
    refine .ret_reclaim hmatch ?_
    simp only [List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero,
      rwRegionsOwn, regionsOwn, abiCallPost, singleRegSpAllocaAbiSpec, sepConj_emp]
    rw [show regsOfArgs [.i64 rb.x0, .i64 rb.x1] = { x0 := rb.x0, x1 := rb.x1 } from rfl]
    exact Entails.trans (pure_intro rfl) (bupd_intro _)

/-! ## 4. `v0` FP/SIMD Entry Arg (`liftFnAtom_abi_locs_sound`) + `.ldst128Lo12` Relocation -/

/-- Assembled AArch64 `v0_arg_ldst128(v0)` (24 bytes) with `.adrpHi21` + `.ldst128Lo12`:
    `adrp x8, const_vec128; ldr q1, [x8, :lo12:const_vec128]; fmov x8, d0; fmov x9, d1;
     add x0, x8, x9; ret`. -/
@[expose] public def v0ArgLdst128Atom : CodeAtom :=
  { id := ⟨"v0_arg_ldst128", 1⟩, debugName := ".text.v0_arg_ldst128", align := 4,
    relocs := [{ offset := 0, kind := .adrpHi21, target := .sym "const_vec128" false, addend := 0 },
      { offset := 4, kind := .ldst128Lo12, target := .sym "const_vec128" false, addend := 0 }],
    bytes := [0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x01#8, 0x01#8, 0xc0#8, 0x3d#8, 0x08#8, 0x00#8,
      0x66#8, 0x9e#8, 0x29#8, 0x00#8, 0x66#8, 0x9e#8, 0x00#8, 0x01#8, 0x09#8, 0x8b#8, 0xc0#8,
      0x03#8, 0x5f#8, 0xd6#8] }

/-- ABI contract for `v0_arg_ldst128(v0)`: loads 16 bytes from the relocated `const_vec128`
    symbol via `.ldst128Lo12` and returns `d0 + low64(const_vec128)`. -/
@[expose] public def v0ArgLdst128AbiSpec (pl : LinkPlacement) (dq : Dfrac)
    (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre _ := ⌜bs.length = 16⌝ ∗ ptsTo (pl.targetBase (.sym "const_vec128" false)) dq bs
  post rb rb' :=
    ⌜rb'.x0 = rb.simd.v0.truncate 64 + (Arm64.word128OfBytesLE bs 0).truncate 64⌝ ∗
      ptsTo (pl.targetBase (.sym "const_vec128" false)) dq bs

private def v0ArgLdst128SymSigs : List (TargetRef × Nat × Nat) := [(.sym "const_vec128" false, 0, 0)]
private def v0ArgLdst128Mach : FnMachCFG :=
  { entry := 0, symSigs := v0ArgLdst128SymSigs, blocks := [{
      startOff := 0, term := some { inst := .ret (.gpr 30#5) }
      insts := [
        { inst := .adr true (.gpr 8#5) 0#64, reloc := .adrpPage 0 (.sym "const_vec128" false) 0 (.gpr 8#5) },
        { inst := .ldrSimd .Q128 1#5 (.Offset (.gpr 8#5) 0#64),
          reloc := .ldstLo12 0 (.sym "const_vec128" false) 0 .ldst128Lo12 },
        { inst := .fmovGprVec true 1#2 0#2 6#3 0#5 8#5 },
        { inst := .fmovGprVec true 1#2 0#2 6#3 1#5 9#5 },
        { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 8#5) (.gpr 9#5) .LSL 0 }] }] }

private def v0ArgLdst128Hints : FnHints :=
  { layout := emptyLay, blockIns := [mkEntryBin [(.vreg 0#5, .v128)]], retRegs := [(.gpr 0#5, .i64)] }
private def v0ArgLdst128IR : IRFn :=
  { name := "", entry := 0, params := [.v128], retTys := [.i64], allocas := []
    blocks := [{
      params := [.v128], term := .ret [0]
      ops := [.pure (.symAddr 0 0) [], .loadQ 0, .pure .fmov64FromD [2],
        .pure .fmov64FromD [1], .pure .add64 [1, 0]] }] }
private theorem v0ArgLdst128_decompiled :
    checkFnDecompiled v0ArgLdst128Atom v0ArgLdst128Mach v0ArgLdst128Hints v0ArgLdst128IR = true :=
  checkFnDecompiled_of_perBlock [([], v0ArgLdst128Atom.bytes)] [] [0]
    (by decide +kernel) (.cons (by decide +kernel) .nil) (.cons (by decide +kernel) .nil)
private theorem v0ArgLdst128_monadic_eq (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (v0 : BitVec 128) :
    evalMonadicFuel v0ArgLdst128IR symAddr ab 1 0 [.v128 v0] =
      .readMem16 (symAddr 0 + 0#64) fun bs =>
        .ret [.i64 (v0.truncate 64 + (Arm64.word128OfBytesLE bs 0).truncate 64)] := rfl

public theorem v0ArgAndLdst128Lo12_abiCallOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ CodeAtomLoaded v0ArgLdst128Atom pl)
    (dq : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr v0ArgLdst128Atom.id) ctx (v0ArgLdst128AbiSpec pl dq bs) := by
  refine liftFnAtom_abi_locs_sound v0ArgLdst128Atom v0ArgLdst128Mach v0ArgLdst128Hints
    v0ArgLdst128IR (calleeEnvEmpty pl v0ArgLdst128SymSigs) (v0ArgLdst128AbiSpec pl dq bs)
    [(.vreg 0#5, .v128)] 1 hctx v0ArgLdst128_decompiled (by decide +kernel) rfl rfl
    (by decide) rfl rfl {} calleeAbiEnv_empty ?_
  intro ab args
  match args with
  | [.v128 v0] =>
    let addr := pl.targetBase (.sym "const_vec128" false)
    have hpre : abiCallPreLocs (v0ArgLdst128AbiSpec pl dq bs) [(.vreg 0#5, .v128)] [.v128 v0] ∗
        allocasUninit ab v0ArgLdst128IR.allocas 0 ⊢
        rwRegionsOwn [] ∗ regionsOwn [⟨addr, dq, bs⟩] ∗ (⌜bs.length = 16⌝ ∗ emp) := by
      simp only [abiCallPreLocs, packEntryLocVals, Option.elim, v0ArgLdst128AbiSpec,
        v0ArgLdst128IR, allocasUninit, rwRegionsOwn, regionsOwn, sepConj_emp, emp_sepConj, addr]
      sep_perm
    refine IRReaches.conseq hpre (evalMonadicFuel_sound (fuel := 1) (tailPost := fun _ => ⌜False⌝)
      (Q := fun rv _ => abiCallPostLocs (v0ArgLdst128AbiSpec pl dq bs) [(.vreg 0#5, .v128)]
        [.v128 v0] 1 rv ∗ allocasUninit ab v0ArgLdst128IR.allocas 0) ?_
      (fun _ _ => bupd_intro _) (fun _ => pure_elim False.elim))
    rw [show v0ArgLdst128IR.entry = 0 from rfl, v0ArgLdst128_monadic_eq, BitVec.add_zero]
    refine .pure_left fun hlen => ?_
    have hsym : (calleeEnvEmpty pl v0ArgLdst128SymSigs).symAddr 0 = addr := rfl
    rw [hsym]
    have hread : readStateMem16 (sepRegionsToMem [⟨addr, dq, bs⟩]) [] addr = some bs := by
      have htake16 : bs.take 16 = bs := List.take_of_length_le (by omega)
      simp only [readStateMem16, readRWRegions16, sepRegionsToMem, List.map_cons, List.map_nil,
        readMemRegions16, BitVec.sub_self, BitVec.toNat_zero, hlen, Nat.zero_add, Nat.le_refl,
        decide_true, ↓reduceIte, AtomSep.Pure.readSlice, List.drop_zero, htake16]
    refine .readMem16 hread (.ret ?_)
    simp only [rwRegionsOwn, regionsOwn, abiCallPostLocs, v0ArgLdst128AbiSpec,
      regsOfEntryLocVals, packEntryLocVals, Option.getD, v0ArgLdst128IR, allocasUninit,
      sepConj_emp, emp_sepConj, addr]
    rw [show (({} : MachineRegs).writeVReg128 0#5 v0).simd.v0 = v0 from rfl]
    exact Entails.trans (pure_sepConj_intro_left rfl Entails.rfl) (bupd_intro _)
  | [] | [.i64 _] | [.i32 _] | [.flags _] =>
    simp only [abiCallSpecLocs, abiCallPreLocs, packEntryLocVals, Option.elim]
    exact IRReaches.pure_left False.elim
  | a :: b :: rest =>
    have hnone : packEntryLocVals {} [(.vreg 0#5, .v128)] (a :: b :: rest) = none := by cases a <;> rfl
    simp only [abiCallSpecLocs, abiCallPreLocs, hnone, Option.elim]
    exact IRReaches.pure_left False.elim

/-! ## 5. Strict 3-Axiom Pinning (`[propext, Classical.choice, Quot.sound]`) -/

/-- info: 'VDec.Testing.AtomicsFrames.scAtomicRmwCas_abiCallOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms scAtomicRmwCas_abiCallOk
/-- info: 'VDec.Testing.AtomicsFrames.llscInc_abiCallOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms llscInc_abiCallOk
/--
info: 'VDec.Testing.AtomicsFrames.singleRegSpAndEntrySpAlloca_abiCallOk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms singleRegSpAndEntrySpAlloca_abiCallOk
/-- info: 'VDec.Testing.AtomicsFrames.v0ArgAndLdst128Lo12_abiCallOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms v0ArgAndLdst128Lo12_abiCallOk

end VDec.Testing.AtomicsFrames
