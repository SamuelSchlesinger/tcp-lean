/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.VDec.Extract.MonadicRefines
import ProofLib.VDec.Transfer.MemIntrinsics
import ProofLib.VDec.Transfer.CallLoop
import ProofLib.VDec.High.LoopCtx
import ProofLib.VDec.High.LangRust
import ProofLib.VDec.High.LangCxx
import ProofLib.Sep.Tactics

/-!
# Broad-Language `MProg` & Language-Kit Regression Tests (`ProofLib.Testing.VDec.BroadLangTests`)

Positive and negative (`#guard_msgs`) regression tests exercising all six broad-language VDec
library modules and pinning strict kernel axioms (`[propext, Classical.choice, Quot.sound]` or a
subset) on every exported theorem family:
1. `ProofLib.VDec.Extract.MonadicRefines` (`doCall{0,1,2}`, `MProgTypedRefines`, `of_typedRefines`,
   `doCall{0,1}_frame_bind`).
2. `ProofLib.VDec.Transfer.MemIntrinsics` (`fillRegionM`, `copyRegionM`, `cmpRegionM`,
   `copyRegionNonOverlapRW`, `call_{memset,memcpy,memcmp,memcpy_ro_rw,memcpy_rw_rw_lt,memcmp_rw_ro,rw_slice_borrow}`).
3. `ProofLib.VDec.Transfer.CallLoop` (`whileCallLoop_ok`, `forCallCountdown_ok`,
   `withLocalAllocaM`, `ret_alloca1`, `withSretStructM`).
4. `ProofLib.VDec.High.LoopCtx` (`whileFuelCtx`, `whileStepFuelCtx`, invariant-induction rules).
5. `ProofLib.VDec.High.LangRust` (`RustSlice`, `RustMutSlice`, `RustSliceIter`, `RustResult`,
   `rustResult24Codec`, `sret24_write{Ok,Err}_collapse`).
6. `ProofLib.VDec.High.LangCxx` (`CxxVtable`, `MProgOk.vcall_slot0`, `MProgOk.vtail_slot`,
   `libcxxStringCodec`, `LibcxxStringObj.decodeSize_eq`, `libcxxVectorHeaderCodec`, `LibcxxByteVector`).
-/

section

set_option autoImplicit false

namespace VDec.Testing.BroadLang

open Arm64 AtomSep VDec.IR VDec.Lift VDec.Extract VDec.High VDec.Transfer

/-! ## 1. `MonadicRefines`: Typed Call Refinement & Frame-Only Continuation -/

private def sampleCallSym : SymId := 1

private def sampleIncSpec : IRCallSpec where
  pre := fun args => ⌜args = [.i64 41#64]⌝
  post := fun _ rv => ⌜rv = [.i64 42#64]⌝

private theorem monadicRefines_smoke {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {rw : List RWRegion} {P : SepProp}
    (hcall : callees.hasCall sampleCallSym sampleIncSpec) :
    MProgOk callees ro tailPost
      (.call sampleCallSym [.i64 41#64] 1 (fun
        | [.i64 r0] => .ret r0
        | _ => .fail))
      rw (emp ∗ P)
      (fun r _ => ⌜r = 42#64⌝ ∗ rwRegionsOwn rw ∗ regionsOwn ro ∗ P) := by
  have href : MProgTypedRefines
      ((doCall1 sampleCallSym [.i64 41#64]).bind fun r0 => .ret r0)
      (.call sampleCallSym [.i64 41#64] 1 (fun
        | [.i64 r0] => .ret r0
        | _ => .fail)) :=
    MProgTypedRefines.call1_match (fun _ => .refl _)
  refine MProgOk.of_typedRefines href ?_
  refine MProgOk.doCall1_frame_bind hcall
    (POut := fun r0 => ⌜r0 = 42#64⌝)
    ((pure_intro rfl).trans (bupd_intro _))
    (fun r0 => by
      dsimp only [sampleIncSpec]
      refine pure_elim fun h => ?_
      injection h with h1
      injection h1 with h2
      exact (pure_intro h2).trans (bupd_intro _))
    (fun _ => .ret (Entails.trans (by sep_perm) (bupd_intro _)))

/-- Regression test mirroring the `EvalMonadicFuel_mono` proof emitted by `arm64-decompile` for
    cyclic `emit_monadic` + `emit_high` modules, including the `tailCallIndirect` varg/vret
    case split. -/
private theorem evalMonadicFuel_mono_regression {fn : IRFn} {symAddr : SymId → BitVec 64}
    {allocaBase : AllocaId → BitVec 64} {f1 f2 : Nat} {bid : BlockId} {args : List Val}
    (hle : f1 ≤ f2) :
    MProgTypedRefines
      (evalMonadicFuel fn symAddr allocaBase f1 bid args)
      (evalMonadicFuel fn symAddr allocaBase f2 bid args) := by
  induction f1 generalizing f2 bid args with
  | zero => exact .fail_left _
  | succ f1 ih =>
      cases f2 with
      | zero => omega
      | succ f2 =>
          have hle' : f1 ≤ f2 := Nat.le_of_succ_le_succ hle
          rw [evalMonadicFuel_succ, evalMonadicFuel_succ]
          cases fn.blocks[bid]? with
          | none => exact .refl _
          | some blk =>
              dsimp only
              refine VDec.Extract.MProgTypedRefines.bind_congr (.refl _) fun env => ?_
              cases blk.term with
              | ret _ => exact .refl _
              | jump _ _ => exact ih hle'
              | condBr c _ _ _ _ =>
                  dsimp only
                  by_cases hc : evalCond env c = true <;> simp only [hc, ↓reduceIte] <;> exact ih hle'
              | switch scrut cases =>
                  dsimp only
                  cases lookupSwitch (envGet env scrut).as64 cases with
                  | none => exact .refl _
                  | some _ => exact ih hle'
              | tailCall _ _ => exact .refl _
              | tailCallIndirect _ _ vc vr => cases vc <;> cases vr <;> exact .refl _
              | callNoRet _ _ => exact .refl _
              | unreachable => exact .refl _

/-! ## 2. `MemIntrinsics`: `memset`, `memcpy`, & `memcmp` (Positive & Negative) -/

private theorem memIntrinsics_fill_copy_cmp_smoke
    {callees : CalleeEnv} {dst src : BitVec 64} {dq : Dfrac}
    {symSet symCpy symCmp : SymId}
    {tailPost : List Val → SepProp}
    (hset : callees.hasCall symSet (abiCallSpec 3 1 (memsetUninitAbiSpec 0)))
    (hcpy : ∀ dq' bs, callees.hasCall symCpy (abiCallSpec 3 1 (memcpyUninitAbiSpec 0 dq' bs)))
    (hcmp : ∀ dq1 dq2 b1 b2, callees.hasCall symCmp (abiCallSpec 3 1 (memcmpAbiSpec 0 dq1 dq2 b1 b2))) :
    MProgOk callees [(src, dq, [1#8, 2#8])] tailPost
      ((fillRegionM symSet dst 0#64 2#64).bind fun d =>
        (copyRegionM symCpy d src 2#64).bind fun d2 =>
          (cmpRegionM symCmp d2 d2 2#64).bind fun eq => .ret eq)
      [RWRegion.uninit dst 2] emp
      (fun r _ => ⌜r.truncate 32 = 0#32⌝ ∗
        rwRegionsOwn [RWRegion.init dst [1#8, 2#8]] ∗
        regionsOwn [(src, dq, [1#8, 2#8])] ∗ emp) := by
  have hfill : writeRWRegions [RWRegion.uninit dst 2] dst (List.replicate 2 0#8) =
      some [RWRegion.init dst [0#8, 0#8]] := by
    unfold writeRWRegions RWRegion.uninit RWRegion.init writeOptSlice
    simp
  refine MProgOk.fillRegionM_bind hset hfill ?_
  simp only [copyRegionM, doCall1, MProg.call_bind]
  refine MProgOk.call_memcpy_ro_rw (si := 0) (di := 0) (by simp) (by simp) hcpy
    (by simp) (by simp [RWRegion.init]) ?_
  have hdstEq : ([RWRegion.init dst [0#8, 0#8]].set 0
      ([RWRegion.init dst [0#8, 0#8]][0].1,
       writeOptSlice [RWRegion.init dst [0#8, 0#8]][0].2
         (dst - [RWRegion.init dst [0#8, 0#8]][0].1).toNat
         ((([(src, dq, [1#8, 2#8])][0].2.2.drop
           (src - [(src, dq, [1#8, 2#8])][0].1).toNat).take (2#64).toNat).map some))) =
      [RWRegion.init dst [1#8, 2#8]] := by
    simp [RWRegion.init, writeOptSlice]
  rw [hdstEq]
  simp only [MProg.ret_bind]
  exact MProgOk.cmpRegionM_bind hcmp
    (bs1 := [1#8, 2#8]) (bs2 := [1#8, 2#8])
    (by unfold readSliceState readSliceRW RWRegion.init readOptSlice; simp [readOptBytes])
    (by unfold readSliceState readSliceRW RWRegion.init readOptSlice; simp [readOptBytes])
    (fun _ hiff => .ret (Entails.trans (pure_sepConj_intro_left (hiff.mpr rfl) Entails.rfl)
      (bupd_intro _)))

example : copyRegionNonOverlapRW [] [RWRegion.init 0x1000#64 [1#8, 2#8, 3#8, 4#8]]
    0x1002#64 0x1000#64 2 =
    some ([1#8, 2#8], [RWRegion.init 0x1000#64 [1#8, 2#8, 1#8, 2#8]]) := by
  decide

/--
error: Tactic `decide` proved that the proposition
  (copyRegionNonOverlapRW [] [RWRegion.init 4096#64 [1#8, 2#8, 3#8, 4#8]] (4097#64) (4096#64) 2).isSome = true
is false
-/
#guard_msgs in
example : (copyRegionNonOverlapRW [] [RWRegion.init 0x1000#64 [1#8, 2#8, 3#8, 4#8]]
    0x1001#64 0x1000#64 2).isSome = true := by
  decide

/-! ## 3. `CallLoop`: Call-Containing Countdown Loop & `withSretStructM` -/

private def tickSym : SymId := 2

private def tickSpec : IRCallSpec where
  pre := fun _ => emp
  post := fun _ _ => emp

private def tickLoopRec : Nat → Nat → Unit → MProg Unit
  | 0, _, _ => .fail
  | fuel + 1, rem, () =>
      .call tickSym [] 0 (fun
        | [] => if rem = 1 then .ret () else tickLoopRec fuel (rem - 1) ()
        | _ => .fail)

private theorem callLoop_countdown_smoke {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {rw : List RWRegion}
    (htick : callees.hasCall tickSym tickSpec) :
    MProgOk callees ro tailPost (tickLoopRec 5 3 ()) rw emp
      (fun _ rw' => rwRegionsOwn rw' ∗ regionsOwn ro ∗ emp) := by
  refine MProgOk.forCallCountdown_ok
    (f := tickLoopRec)
    (iterBody := fun _ _ => (doCall0 tickSym []).bind fun () => .ret ((), ()))
    (exitCont := fun () => .ret ())
    (exitFuel := 0)
    (Inv := fun _ _ _ => emp)
    (Post := fun _ _ => emp)
    (bound := 3)
    (by
      intro fuel rem _ _ _
      simp only [tickLoopRec, Nat.add_zero, MProg.bind_assoc]
      refine MProgTypedRefines.call0_match ?_
      simp only [MProg.ret_bind]
      exact .refl _)
    (by
      intro rem _ rw' _ _
      refine (MProgOk.doCall0_frame_bind (PSub := emp) (PKeep := emp) (POut := emp) htick
        (bupd_intro _) (bupd_intro _) ?_).conseq_pre (by sep_perm)
      refine .ret ?_
      by_cases h1 : rem = 1 <;> simp only [h1, ↓reduceIte] <;>
        exact Entails.trans (by sep_perm) (bupd_intro _))
    (fun () _ => .ret (bupd_intro _))
    (by omega) (by omega) (by omega)

private def sretSym : SymId := 3

private def makeRes24Spec (outAddr a b : BitVec 64) : IRCallSpec where
  pre := fun _ => ptsToUninit outAddr 24
  post := fun _ _ => structOwn rustResult24Codec outAddr (.ok (a, b))

private theorem withSretStructM_smoke {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {ab : AllocaId → BitVec 64}
    {a b : BitVec 64} {rwCaller : List RWRegion}
    (hcall : callees.hasCall sretSym (makeRes24Spec (ab 0) a b)) :
    MProgOk callees ro tailPost
      (.call sretSym [.i64 (ab 0)] 0 (fun _ => .ret ()))
      (allocasToRWRegions ab [24] 0 ++ rwCaller) emp
      (fun _ _ => (rwRegionsOwn rwCaller ∗ regionsOwn ro ∗ emp) ∗ allocasUninit ab [24] 0) := by
  refine MProgOk.withSretStructM rustResult24Codec hcall (PostVal := fun _ v => v = .ok (a, b))
    (bupd_intro _)
    (fun _ _ => by
      dsimp only [makeRes24Spec]
      refine Entails.trans ?_ (bupd_intro _)
      exact (pure_sepConj_intro_left rfl Entails.rfl).trans
        (sepExists_intro (fun v => ⌜v = .ok (a, b)⌝ ∗ structOwn rustResult24Codec (ab 0) v)
          (.ok (a, b))))
    (fun _ v _ _ => MProgOk.ret_alloca1 (rustResult24Codec.encode_len v) (bupd_intro _))

/-! ## 4. `LoopCtx`: Context-Factored `whileFuelCtx` & `whileStepFuelCtx` -/

private structure AddCtx where
  stride : Nat
  limit : Nat

private theorem loopCtx_while_smoke :
    ∃ s', whileFuelCtx (AddCtx.mk 2 6)
        (fun ctx i => decide (i < ctx.limit))
        (fun ctx i => some (i + ctx.stride))
        7 0 = some s' ∧ s' ≤ 6 ∧ decide (s' < 6) = false := by
  refine whileFuelCtx_inv (AddCtx.mk 2 6)
    (fun ctx i => decide (i < ctx.limit))
    (fun ctx i => some (i + ctx.stride))
    (fun i => i ≤ 6 ∧ i % 2 = 0)
    (fun i => 6 - i)
    (fun t ⟨hle, hev⟩ hcond => by
      have hlt : t < 6 := by simpa using hcond
      exact ⟨t + 2, rfl, ⟨by omega, by omega⟩, by omega⟩)
    ⟨by omega, by omega⟩ |> fun ⟨s', hrun, ⟨hle, _⟩, hdone⟩ => ⟨s', hrun, hle, hdone⟩

private theorem loopCtx_whileStep_smoke :
    ∃ r, whileStepFuelCtx (AddCtx.mk 1 4)
        (fun ctx i => some (if i < ctx.limit then .cont (i + ctx.stride) else .done i))
        5 0 = some r ∧ r = 4 := by
  refine whileStepFuelCtx_inv (AddCtx.mk 1 4)
    (fun ctx i => some (if i < ctx.limit then .cont (i + ctx.stride) else .done i))
    (fun i => i ≤ 4) (fun i => 4 - i) (fun r => r = 4)
    (fun t hle => by
      by_cases hlt : t < 4
      · exact Or.inl ⟨t + 1, by simp [hlt], by omega, by omega⟩
      · exact Or.inr ⟨t, by simp [hlt], by omega⟩)
    (by omega) (by omega)

/-! ## 5. `LangRust`: `RustSlice`, `RustSliceIter`, & `rustResult24Codec` -/

private def sampleSlice : RustSlice := ⟨0x2000#64, [10#8, 20#8, 30#8]⟩

private theorem rustSlice_checkedRead_smoke :
    (if sampleSlice.len ≤ 1#64 then (none : Option (BitVec 8)) else
      (readMemRegions [sampleSlice.toReadRegion] (sampleSlice.ptr + 1#64) .B8).bind
        (fun bs => some (bs.headD 0#8))) = some 20#8 :=
  sampleSlice.checkedReadByte_collapse [] (idx := 1#64) (by decide) (by decide) some

private def remSumLoop : Nat → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)
  | 0, _, _, _ => none
  | fuel + 1, cur, rem, acc => do
      let bs ← readMemRegions [sampleSlice.toReadRegion] cur .B8
      let acc' := acc + (bs.headD 0#8).zeroExtend 64
      if rem != 1#64 then remSumLoop fuel (cur + 1#64) (rem - 1#64) acc' else some acc'

private theorem rustSliceIter_foldl_smoke :
    remSumLoop 4 sampleSlice.ptr 3#64 0#64 = some 60#64 := by
  have h := RustSliceIter.foldl_of_rem_loop sampleSlice []
    (fun acc b => acc + b.zeroExtend 64) remSumLoop (fun _ _ _ _ => rfl)
    (by decide) (k := 3) (i := 0) (by decide) (by decide) 4 (by omega) 0#64
  simpa [sampleSlice] using h

private theorem rustResult_codec_smoke (a b e : BitVec 64) :
    rustResult24Codec.decode (rustResult24Codec.encode (.ok (a, b))) = some (.ok (a, b)) ∧
    rustResult24Codec.decode (rustResult24Codec.encode (.err e)) = some (.err e) :=
  ⟨rustResult24Codec.decode_encode (.ok (a, b)), rustResult24Codec.decode_encode (.err e)⟩

/--
error: Tactic `decide` proved that the proposition
  (if sampleSlice.len ≤ 3#64 then none else some 0#8) = some 0#8
is false
-/
#guard_msgs in
example : (if sampleSlice.len ≤ 3#64 then (none : Option (BitVec 8)) else some 0#8) = some 0#8 := by
  decide

/-! ## 6. `LangCxx`: `CxxVtable`, `LibcxxStringObj`, & `LibcxxByteVector` -/

private def sampleVtable : CxxVtable :=
  ⟨0x4000#64, [0#64, 0#64, 0x5000#64, 0x5100#64, 0x5200#64]⟩

private theorem cxxVtable_readSlot_smoke :
    readMemRegions [sampleVtable.toReadRegion]
      (sampleVtable.base + BitVec.ofNat 64 slotOnZeroShared.byteOff) .X64 =
      some (Arm64.leBytes64 0x5000#64) :=
  sampleVtable.readSlot_ro [] slotOnZeroShared (by decide) (by decide)

private theorem cxxVtable_vtail_smoke {callees : CalleeEnv} {dq : Dfrac} {obj : BitVec 64}
    {spec : IRCallSpec} {tailPost : List Val → SepProp} {Q : Unit → List RWRegion → SepProp}
    (hmiss : readRWRegions [RWRegion.init obj (Arm64.leBytes64 sampleVtable.base)]
      (sampleVtable.base + BitVec.ofNat 64 slotOnZeroShared.byteOff) .X64 = .miss)
    (haddr : callees.hasCallAddr 0x5000#64 spec)
    (hpre : rwRegionsOwn [RWRegion.init obj (Arm64.leBytes64 sampleVtable.base)] ∗
      regionsOwn [sampleVtable.toSepRegion dq] ∗ emp ⊢ |==> (spec.pre [.i64 obj] ∗ emp))
    (htail : ∀ rv : List Val, spec.post [.i64 obj] rv ∗ emp ⊢ tailPost rv)
    (hsret : spec.isSret = false := by rfl) :
    MProgOk callees [sampleVtable.toSepRegion dq] tailPost
      (do
        let bs1 ← MProg.load obj .X64
        let bs2 ← MProg.load (Arm64.word64OfBytesLE bs1 0 + BitVec.ofNat 64 slotOnZeroShared.byteOff) .X64
        MProg.tailCallIndirect (Arm64.word64OfBytesLE bs2 0) [.i64 obj])
      [RWRegion.init obj (Arm64.leBytes64 sampleVtable.base)] emp Q := by
  refine VDec.High.MProgOk.vtail_slot (vt := sampleVtable) (dq := dq) (roRest := [])
    (slot := slotOnZeroShared) (by decide) (by decide) ?_ hmiss haddr hpre htail hsret
  unfold readStateMem readRWRegions RWRegion.init readOptSlice
  simp only [BitVec.sub_self, BitVec.toNat_ofNat, Nat.zero_mod, Arm64.MemWidth.bytes,
    List.length_map, AtomSep.Pure.leBytes64_length, show decide (0 + 8 ≤ 8) = true from rfl,
    ↓reduceIte, List.drop_zero, ← List.map_take, readOptBytes_map_some]
  rw [List.take_of_length_le (by simp [AtomSep.Pure.leBytes64_length])]

private theorem libcxxString_sso_long_smoke (dataPtr : BitVec 64) :
    let sShort : LibcxxStringObj := .short [0x61#8, 0x62#8] (by decide)
    let sLong : LibcxxStringObj := .long 32 (by decide) (by decide) (by decide) 25 (by decide) dataPtr
    libcxxStringCodec.decode (libcxxStringCodec.encode sShort) = some sShort ∧
    libcxxStringCodec.decode (libcxxStringCodec.encode sLong) = some sLong ∧
    sShort.size = 2 ∧ sLong.size = 25 :=
  ⟨libcxxStringCodec.decode_encode _, libcxxStringCodec.decode_encode _, rfl, rfl⟩

private def sampleByteVec : LibcxxByteVector := ⟨0x8000#64, [1#8, 2#8, 3#8], 5⟩

private theorem libcxxVector_smoke :
    libcxxVectorHeaderCodec.decode (libcxxVectorHeaderCodec.encode sampleByteVec.header) =
      some sampleByteVec.header ∧
    (sampleByteVec.header.endPtr - sampleByteVec.header.beginPtr).toNat = 3 ∧
    (sampleByteVec.header.capPtr - sampleByteVec.header.beginPtr).toNat = 8 :=
  ⟨libcxxVectorHeaderCodec.decode_encode _,
    sampleByteVec.size_eq (by decide),
    sampleByteVec.cap_eq (by decide)⟩

/--
error: Tactic `decide` proved that the proposition
  (LibcxxStringObj.decodeBytes (List.replicate 23 0#8)).isSome = true
is false
-/
#guard_msgs in
example : (LibcxxStringObj.decodeBytes (List.replicate 23 0#8)).isSome = true := by
  decide

/-! ## 7. Strict Kernel Axiom Pins (`[propext, Classical.choice, Quot.sound]`) -/

/-- info: 'VDec.Extract.MProgOk.of_typedRefines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VDec.Extract.MProgOk.of_typedRefines

/-- info: 'VDec.Extract.MProgOk.doCall0_frame_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VDec.Extract.MProgOk.doCall0_frame_bind

/-- info: 'VDec.Extract.MProgOk.doCall1_frame_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VDec.Extract.MProgOk.doCall1_frame_bind

/-- info: 'VDec.Transfer.MProgOk.call_memset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VDec.Transfer.MProgOk.call_memset

/-- info: 'VDec.Transfer.MProgOk.call_memcpy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VDec.Transfer.MProgOk.call_memcpy

/-- info: 'VDec.Transfer.MProgOk.call_memcmp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VDec.Transfer.MProgOk.call_memcmp

/-- info: 'VDec.Transfer.MProgOk.call_memcpy_ro_rw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VDec.Transfer.MProgOk.call_memcpy_ro_rw

/-- info: 'VDec.Transfer.MProgOk.call_memcpy_rw_rw_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VDec.Transfer.MProgOk.call_memcpy_rw_rw_lt

/-- info: 'VDec.Transfer.MProgOk.call_memcmp_rw_ro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VDec.Transfer.MProgOk.call_memcmp_rw_ro

/-- info: 'VDec.Transfer.MProgOk.call_rw_slice_borrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VDec.Transfer.MProgOk.call_rw_slice_borrow

/-- info: 'VDec.Transfer.MProgOk.whileCallLoop_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VDec.Transfer.MProgOk.whileCallLoop_ok

/-- info: 'VDec.Transfer.MProgOk.forCallCountdown_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VDec.Transfer.MProgOk.forCallCountdown_ok

/-- info: 'VDec.Transfer.MProgOk.call_alloca_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VDec.Transfer.MProgOk.call_alloca_out

/-- info: 'VDec.Transfer.MProgOk.call_alloca_inout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VDec.Transfer.MProgOk.call_alloca_inout

/-- info: 'VDec.Transfer.MProgOk.call_sret_struct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VDec.Transfer.MProgOk.call_sret_struct

/-- info: 'VDec.Transfer.MProgOk.withLocalAllocaM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VDec.Transfer.MProgOk.withLocalAllocaM

/-- info: 'VDec.Transfer.MProgOk.withSretStructM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VDec.Transfer.MProgOk.withSretStructM

/-- info: 'VDec.High.whileFuelCtx_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VDec.High.whileFuelCtx_inv

/-- info: 'VDec.High.whileStepFuelCtx_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VDec.High.whileStepFuelCtx_inv

/-- info: 'VDec.High.RustSlice.checkedReadByte_collapse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms VDec.High.RustSlice.checkedReadByte_collapse

/-- info: 'VDec.High.RustSliceIter.foldl_of_rem_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VDec.High.RustSliceIter.foldl_of_rem_loop

/-- info: 'VDec.High.sret24_writeOk_collapse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms VDec.High.sret24_writeOk_collapse

/-- info: 'VDec.High.MProgOk.vcall_slot0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VDec.High.MProgOk.vcall_slot0

/-- info: 'VDec.High.MProgOk.vtail_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VDec.High.MProgOk.vtail_slot

/-- info: 'VDec.High.liftFnAtom_monadic_addr1_sound_withMaxCalleeStack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VDec.High.liftFnAtom_monadic_addr1_sound_withMaxCalleeStack

/-- info: 'VDec.High.LibcxxStringObj.decodeSize_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VDec.High.LibcxxStringObj.decodeSize_eq

/-- info: 'VDec.High.LibcxxByteVector.size_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms VDec.High.LibcxxByteVector.size_eq

end VDec.Testing.BroadLang
