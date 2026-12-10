/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.VDec.Extract.GotBridge
import ProofLib.VDec.Lift.FnCert
import ProofLib.VDec.High.Norm
import ProofLib.VDec.High.NatLoops
import ProofLib.VDec.Transfer.CallLoop
import ProofLib.VDec.IR.Tactics
import ProofLib.Sep.Tactics

/-!
# VDec GOT-Slot Lifting, Sharded Certs, & High/Norm Regression Tests (`ProofLib.Testing.VDec.BatchV0762Tests`)

Kernel-checked regression tests covering:
1. End-to-end GOT-slot relocation lifting (`.gotPair`, `.adrGotPage`, `.ld64GotLo12`) certified
   via `checkFnDecompiledGot_of_perBlock` (and rejected by non-GOT `checkFnDecompiled`), lifted
   to `AbiCallOk` through `VDec.Extract.liftFnAtom_monadic_sound_got` for both non-null and weak
   undefined (`0#64`) symbol targets.
2. Balanced sharded certificate assembly via `ListForall2.append`.
3. Constant-`immr`/`imms` `.W64 .BFM` fusion (`BFI` and `BFXIL`) in `vdec_fuse`.
4. `vdec_norm` folding of `allocaBase` offsets (`BitVec.ofInt 64 0`, wrapping zero-cancel,
   literal `zeroExtend` + `add`, wrap-around `add_ult_iff_range` + `BitVec.reduceNeg`, and
   ground `MOVZ`/`MOVK` chains).
5. Post-tested counted loop bridges (`whileFuel_post_eq_forRange_affine` +
   `AffineIvNoWrap.ptr_step_bne_end_eq_decide` / `ptr_step_blt_end_eq_decide`, and
   `nat_bv64_step_bne_eq_decide`).
6. Monadic `Term.switch` TV (`dsimp (config := { zeta := false }) only; rw [eq_comm]; split`
   with `Val.as64`), explicit-`P` `HighLoop*_step_ok` outer-`ite` splitting, and
   `whileStepMCtx_succ` refinement bridging.
-/

set_option autoImplicit false

namespace VDec.Testing.BatchV0762

open Arm64 Arm64.Process Arm64.Obj AtomSep AtomSep.ObjLink
open VDec.IR VDec.Lift VDec.Extract VDec.High

/-! ## 1. GOT-Slot Relocation Lifting (`gotPair` + Split `adrGotPage` / `ld64GotLo12`) -/

private def gotWidgetAtomId : AtomId := ⟨"got_widget", 0⟩
private def weakHookA : TargetRef := .sym "widget_hook_a" true
private def weakHookB : TargetRef := .sym "widget_hook_b" true

/-- Encoded AArch64 sequence exercising both an adjacent relaxable GOT pair and a split pair:
    - `0x00`: `adrp x8, #0`          [`.adrGotPage` `widget_hook_a`]
    - `0x04`: `ldr  x8, [x8]`        [`.ld64GotLo12Nc` `widget_hook_a`]
    - `0x08`: `adrp x9, #0`          [`.adrGotPage` `widget_hook_b`]
    - `0x0c`: `nop`
    - `0x10`: `ldr  x9, [x9]`        [`.ld64GotLo12Nc` `widget_hook_b`]
    - `0x14`: `add  x0, x8, x9`
    - `0x18`: `ret` -/
private def gotWidgetBytes : List (BitVec 8) :=
  [ 0x08#8, 0x00#8, 0x00#8, 0x90#8
  , 0x08#8, 0x01#8, 0x40#8, 0xf9#8
  , 0x09#8, 0x00#8, 0x00#8, 0x90#8
  , 0x1f#8, 0x20#8, 0x03#8, 0xd5#8
  , 0x29#8, 0x01#8, 0x40#8, 0xf9#8
  , 0x00#8, 0x01#8, 0x09#8, 0x8b#8
  , 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8 ]

private def gotWidgetAtom : CodeAtom :=
  { id := gotWidgetAtomId
    debugName := ".text.got_widget"
    align := 4
    bytes := gotWidgetBytes
    relocs :=
      [ { offset := 0x00, kind := .adrGotPage, target := weakHookA, addend := 0 }
      , { offset := 0x04, kind := .ld64GotLo12Nc, target := weakHookA, addend := 0 }
      , { offset := 0x08, kind := .adrGotPage, target := weakHookB, addend := 0 }
      , { offset := 0x10, kind := .ld64GotLo12Nc, target := weakHookB, addend := 0 } ] }

private def gotWidgetBlk0 : FnMachBlock :=
  { startOff := 0
    insts :=
      [ { inst := .adr true (.gpr 8#5) 0#64, reloc := .gotPair 0 weakHookA (.gpr 8#5) }
      , { inst := .adr true (.gpr 9#5) 0#64, reloc := .adrGotPage 1 weakHookB (.gpr 9#5) }
      , { inst := .nop, reloc := .none }
      , { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 9#5) 0#64),
          reloc := .ld64GotLo12 1 weakHookB (.gpr 9#5) (.gpr 9#5) }
      , { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 8#5) (.gpr 9#5) .LSL 0,
          reloc := .none } ]
    term := some { inst := .ret (.gpr 30#5), reloc := .none } }

private def gotWidgetMachCFG : FnMachCFG :=
  { entry := 0
    blocks := [gotWidgetBlk0]
    symSigs := [(weakHookA, 0, 0), (weakHookB, 0, 0)] }

private def gotWidgetHints : FnHints :=
  { layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
    blockIns :=
      [{ spOff := 0
         symLocs := CalleeReg.all.map fun c => (.gpr c.toIdx, .savedCallee c)
         ssaLocs := []
         hasFlags := false
         dSaved := 0xff#8 }]
    retRegs := [(.gpr 0#5, .i64)] }

private def gotWidgetIR : IRFn :=
  { entry := 0
    params := []
    retTys := [.i64]
    allocas := []
    blocks :=
      [{ params := []
         ops :=
           [ .pure (.symAddr 0 0) []
           , .pure (.symAddr 1 0) []
           , .pure .add64 [1, 0] ]
         term := .ret [0] }] }

private theorem gotWidget_decompiled :
    checkFnDecompiledGot gotWidgetAtom gotWidgetMachCFG gotWidgetHints gotWidgetIR = true :=
  checkFnDecompiledGot_of_perBlock
    [([], gotWidgetBytes)] [] [0]
    (by decide +kernel)
    (.cons (by decide +kernel) .nil)
    (.cons (by decide +kernel) .nil)

/-- Non-GOT `checkFnDecompiled` rejects atoms containing GOT-slot relocations. -/
private theorem gotWidget_non_got_rejected :
    checkFnDecompiled gotWidgetAtom gotWidgetMachCFG gotWidgetHints gotWidgetIR = false := by
  decide +kernel

/-- `AbiSpec` for `gotWidgetAtom`: returns `pl.targetBase weakHookA + pl.targetBase weakHookB`
    (which equals `0#64` for any undefined weak symbol). -/
private def gotWidgetAbiSpec (pl : LinkPlacement) : AbiSpec :=
  { pre := fun _ => emp
    post := fun _ ra => ⌜ra.x0 = pl.targetBase weakHookA + pl.targetBase weakHookB⌝
    stackNeed := 0 }

private theorem gotWidgetAbiSpec_only (pl : LinkPlacement) :
    OnlyArgsRets 0 1 (gotWidgetAbiSpec pl) :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

private theorem gotWidget_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded gotWidgetAtom pl)
    (hgotA : ctx ⊢ GotSlotFrozen pl weakHookA)
    (hgotB : ctx ⊢ GotSlotFrozen pl weakHookB) :
    AbiCallOk onExit (pl.atomAddr gotWidgetAtom.id) ctx (gotWidgetAbiSpec pl) := by
  let callees : CalleeEnv :=
    calleeEnvOfList pl gotWidgetMachCFG.symSigs [fun _ => False, fun _ => False]
  have hgot : GotSlotsOk gotWidgetMachCFG pl ctx :=
    gotSlotsOk_of_all [weakHookA, weakHookB] (by decide) fun t ht => by
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact hgotA
      · rcases List.mem_cons.mp ht' with rfl | ht''
        · exact hgotB
        · cases ht''
  have hcallees :
      CalleeAbiEnv onExit gotWidgetAtom pl ctx 0 gotWidgetMachCFG.symSigs callees [] :=
    calleeAbiEnv_2 calleeEntryOk_data calleeEntryOk_data
  refine liftFnAtom_monadic_sound_got
    gotWidgetAtom gotWidgetMachCFG gotWidgetHints gotWidgetIR callees (gotWidgetAbiSpec pl) 0 1
    (fun _ => []) (fun _ => []) (fun _ => emp) (fun _ => 2)
    hcode hgot gotWidget_decompiled (by decide) rfl rfl rfl rfl
    (gotWidgetAbiSpec_only pl) hcallees ?_ ?_
  · intro _
    exact Entails.trans (by change emp ⊢ emp ∗ emp ∗ emp; sep_perm) (bupd_intro _)
  · intro rb _
    simp only [gotWidgetIR, evalMonadicFuel, evalMonadicOps, readCallArgVals,
      evalPureOp, envGet, envGetList, MProg.ret_bind, List.getElem?_cons_zero,
      allocasToRWRegions, allocasUninit, List.nil_append]
    apply MProgOk.ret
    simp only [abiCallPost, gotWidgetAbiSpec, regsOfArgs, callees, calleeEnvOfList,
      gotWidgetMachCFG, symAddrOfSigs, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Val.as64, bv_ofInt_zero, BitVec.add_zero]
    refine Entails.trans ?_ (bupd_intro _)
    exact sepPure_intro trivial (by change emp ∗ emp ∗ emp ⊢ emp; sep_perm)

/--
info: '_private.ProofLib.Testing.VDec.BatchV0762Tests.0.VDec.Testing.BatchV0762.gotWidget_abi_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms gotWidget_abi_ok

/-- Instantiate `gotWidget_abi_ok` when a weak symbol resolves to `0#64` (undefined weak). -/
private theorem gotWidget_abi_ok_weak_undef
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded gotWidgetAtom pl)
    (hgotA : ctx ⊢ GotSlotFrozen pl weakHookA)
    (hgotB : ctx ⊢ GotSlotFrozen pl weakHookB)
    (hundefA : pl.targetBase weakHookA = 0#64) :
    AbiCallOk onExit (pl.atomAddr gotWidgetAtom.id) ctx
      { pre := fun _ => emp
        post := fun _ ra => ⌜ra.x0 = pl.targetBase weakHookB⌝
        stackNeed := 0 } := by
  have h := gotWidget_abi_ok (onExit := onExit) hcode hgotA hgotB
  simpa [gotWidgetAbiSpec, hundefA, BitVec.zero_add] using h

/-! ## 2. Balanced Sharded `ListForall2.append` -/

private theorem listForall2_append_balanced :
    ListForall2 (fun (a : Nat) (b : Nat) => a + 1 = b) [1, 2, 3, 4] [2, 3, 4, 5] :=
  ListForall2.append (R := fun (a : Nat) (b : Nat) => a + 1 = b)
    (ListForall2.cons rfl (ListForall2.cons rfl .nil))
    (ListForall2.cons rfl (ListForall2.cons rfl .nil))

/-! ## 3. Fused `.W64 .BFM` (`BFI` and `BFXIL`) via `vdec_fuse` -/

private theorem fuse_w64_bfm_bfi (dst src : BitVec 64) :
    Arm64.evalBitfield .W64 .BFM dst src 56 7 =
      (dst &&& 0xffffffffffff00ff#64) ||| ((src &&& 0xff#64) <<< 8) := by
  vdec_fuse
  rfl

private theorem fuse_w64_bfm_bfxil (dst src : BitVec 64) :
    Arm64.evalBitfield .W64 .BFM dst src 8 15 =
      (dst &&& 0xffffffffffffff00#64) ||| ((src >>> 8) &&& 0xff#64) := by
  vdec_fuse
  rfl

/-! ## 4. `vdec_norm` `allocaBase`, Wrapping Offsets, `zeroExtend`, `add_ult_iff_range`, & Ground `MOVZ`/`MOVK` -/

private theorem vdec_norm_alloca_and_range (base p : BitVec 64) (x : BitVec 32) :
    (base + BitVec.ofInt 64 0) = base ∧
    ((base + BitVec.ofInt 64 4) + 18446744073709551612#64) = base ∧
    ((base + BitVec.ofInt 64 16) + 8#64) = base + 24#64 ∧
    (p + (0x8f4a#32).zeroExtend 64 + 0x10#64) = p + 0x8f5a#64 ∧
    ((x + 0xffff0230#32 < 0x20#32) ↔ (0xfdd0#32 ≤ x ∧ x < 0xfdf0#32)) ∧
    (0x0000000000002493#64 ||| 0x2492492492490000#64) = 0x2492492492492493#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (vdec_norm; try rfl)

/-! ## 5. Post-Tested `AffinePtr` & `ZeroBased` Counted Loop Bridges -/

private def samplePostStep (endPtr : BitVec 64) :
    Bool × (BitVec 64 × BitVec 64) → Option (Bool × (BitVec 64 × BitVec 64))
  | (_, (ptr, acc)) =>
      let ptr' := ptr + 4#64
      some (ptr' != endPtr, (ptr', acc + ptr))

private def samplePostPack (base : BitVec 64) (i : Nat) (acc : BitVec 64) :
    BitVec 64 × BitVec 64 :=
  (base + BitVec.ofNat 64 (4 * i), acc)

private def samplePostUnpack : BitVec 64 × BitVec 64 → BitVec 64
  | (_, acc) => acc

private def samplePostForStep (base endPtr : BitVec 64) (i : Nat) (acc : BitVec 64) :
    Option (BitVec 64) :=
  (samplePostStep endPtr (true, samplePostPack base i acc)).map (fun st => samplePostUnpack st.2)

private theorem samplePostLoop_eq_forRange
    (base endPtr : BitVec 64) (n : Nat) (init : BitVec 64)
    (hwrap : AffineIvNoWrap base 4 n) (hend : endPtr = base + BitVec.ofNat 64 (4 * n))
    (hpos : 0 < n) {fuel : Nat} (hfuel : n + 1 ≤ fuel) :
    (whileFuel Prod.fst (samplePostStep endPtr) fuel (true, samplePostPack base 0 init)).map Prod.snd =
      (forRange n (samplePostForStep base endPtr) init).map (samplePostPack base n) := by
  refine whileFuel_post_eq_forRange_affine (base := base) (stride := 4) (n := n)
    (mkState := samplePostPack base) hwrap (by decide) hpos ?_ hfuel
  intro i a hi
  simp only [samplePostForStep, samplePostStep, samplePostPack, samplePostUnpack,
    Option.map_some, hend, AffineIvNoWrap.ptr_step,
    hwrap.ptr_step_bne_end_eq_decide (by decide) hi]

private theorem nat_bv64_step_guards (i n : Nat) (hn : n < 2 ^ 64) (hi : i < n) :
    (BitVec.ofNat 64 (i + 1) != BitVec.ofNat 64 n) = decide (i + 1 < n) ∧
    decide (BitVec.ofNat 64 (i + 1) < BitVec.ofNat 64 n) = decide (i + 1 < n) :=
  ⟨nat_bv64_step_bne_eq_decide hn hi, nat_bv64_step_blt_eq_decide hn hi⟩

/-! ## 6. Monadic `Term.switch` TV, Explicit-`P` Loop `ite`, & `whileStepMCtx_succ` Bridge -/

private def sampleSwitchBlk0 : BasicBlock :=
  { params := [.i64]
    ops := []
    term := .switch 0 [(1#64, 1, [0]), (2#64, 2, [0])] }

private def sampleSwitchIR : IRFn :=
  { entry := 0
    params := [.i64]
    retTys := [.i64]
    allocas := []
    blocks :=
      [ sampleSwitchBlk0
      , { params := [.i64], ops := [], term := .ret [0] }
      , { params := [.i64], ops := [], term := .ret [0] } ] }

private def sampleSwitchStep (k1 k2 : BitVec 64 → MProg (List Val)) (p0 : BitVec 64) :
    MProg (List Val) :=
  match p0 with
  | 1#64 => k1 p0
  | 2#64 => k2 p0
  | _ => MProg.fail

private theorem sampleSwitch_tv
    (symAddr : SymId → BitVec 64) (allocaBase : AllocaId → BitVec 64)
    (fuel : Nat) (k1 k2 : BitVec 64 → MProg (List Val))
    (hk1 : ∀ q, evalMonadicFuel sampleSwitchIR symAddr allocaBase fuel 1 [.i64 q] = k1 q)
    (hk2 : ∀ q, evalMonadicFuel sampleSwitchIR symAddr allocaBase fuel 2 [.i64 q] = k2 q)
    (p0 : BitVec 64) :
    evalMonadicFuel sampleSwitchIR symAddr allocaBase (fuel + 1) 0 [.i64 p0] =
      sampleSwitchStep k1 k2 p0 := by
  rw [evalMonadicFuel_succ_blk (blk := sampleSwitchBlk0) rfl]
  delta sampleSwitchBlk0 sampleSwitchStep
  dsimp only [List.reverse, List.reverseAux]
  rw [evalMonadicOps_nil, MProg.ret_bind]
  try dsimp only
  rw [eq_comm]
  split
  · simp (config := { zetaDelta := true }) only [VDec.Extract.lookupSwitch, Val.as64, beq_iff_eq, *]; try exact (hk1 _).symm
  · simp (config := { zetaDelta := true }) only [VDec.Extract.lookupSwitch, Val.as64, beq_iff_eq, *]; try exact (hk2 _).symm
  · simp only [imp_false] at *
    simp (config := { zetaDelta := true }) only [VDec.Extract.lookupSwitch, Val.as64, beq_iff_eq, ↓reduceIte, *]

private theorem explicit_P_option_ite_step
    (c : BitVec 64) (tR fR : Option (BitVec 64))
    (ht : tR = some 1#64) (hf : fR = some 2#64) :
    ∀ ls : LoopStep (BitVec 64) (BitVec 64),
      (if c == 0#64 then some (.done 1#64) else some (.done 2#64)) = some ls →
      match ls with
      | .cont _ => False
      | .done r => (if c == 0#64 then tR else fR) = some r := by
  refine (show ∀ {p : Prop} [Decidable p] {α β : Type} {tL fL : Option α} {tR fR : β}
      (P : α → β → Prop),
      (∀ ls, tL = some ls → P ls tR) → (∀ ls, fL = some ls → P ls fR) →
      ∀ ls, (if p then tL else fL) = some ls → P ls (if p then tR else fR) from by
    intro p _ _ _ _ _ _ _ P ht' hf'; by_cases h : p <;> simp only [h, ↓reduceIte] <;> assumption)
    (fun (ls : LoopStep (BitVec 64) (BitVec 64)) (lhs : Option (BitVec 64)) =>
      match ls with | .cont _ => False | .done r => lhs = some r) ?_ ?_
  · intro ls hls; injection hls with hls; subst hls; exact ht
  · intro ls hls; injection hls with hls; subst hls; exact hf

private theorem whileStepMCtx_succ_trans_bridge
    {Ctx σ ρ : Type} (ctx : Ctx)
    (step : Ctx → σ → MProg (LoopStep σ ρ))
    (n : Nat) (s : σ) (rhs : MProg ρ)
    (href : MProgTypedRefines
      ((step ctx s).bind fun
        | .cont s' => VDec.Transfer.whileStepMCtx ctx step n s'
        | .done r => MProg.ret r)
      rhs) :
    MProgTypedRefines (VDec.Transfer.whileStepMCtx ctx step (n + 1) s) rhs := by
  simp only [VDec.Transfer.whileStepMCtx_succ]
  refine MProgTypedRefines.trans ?_ href
  refine MProgTypedRefines.bind_congr (.refl _) fun r => by
    cases r with
    | cont _ => exact .refl _
    | done _ => exact .refl _

end VDec.Testing.BatchV0762
