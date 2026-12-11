/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib

/-!
# Regression Tests for Bounded Projection, Existential Atom, & Open-List `whnf` Guards

Covers positive and negative (`#guard_msgs`) tests under tight `maxHeartbeats` (`40000`) for:
1. Safe `AbiSpec` projection reduction (`simpAbiSpecExpr`): folds closed descriptor projections
   while preserving open semireducible struct-returning model calls (`let r := model ...; r.field`)
   without symbolic `.default`-transparency `whnf` blowup.
2. Binder-aware `∃ₛ` / `∀ₛ` and open-`List` `⌜...⌝` matching in `Sep` tactics (`sep_frame`,
   tail-call `sym_call`): matches α-renamed existentials and rejects mismatched open `List`
   obligations in `O(1)` without unfolding recursive pure stream models.
3. Bounded `closeStepSideProp` on open `BitVec` (including 8/16-bit) and `List` equalities in
   `sym_ret`: discharges definitional/local equalities in `O(1)` and hands non-trivial open `List`
   obligations to the user without `whnf` explosion.
-/

public section

set_option autoImplicit false

namespace AtomSep.Testing.FrictionUpgradesWave2

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink

@[expose] def wordsToBytes (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap Arm64.leBytes32

/-! ## Shared Expensive Pure Fixtures (Explode Under Symbolic `.default` `whnf`) -/

inductive WidgetProfile where
  | alpha
  | beta
  deriving DecidableEq

structure WidgetCfg where
  rounds : Nat
  seed : BitVec 16

@[expose] def WidgetProfile.cfg : WidgetProfile → WidgetCfg
  | .alpha => { rounds := 22, seed := 7#16 }
  | .beta  => { rounds := 12, seed := 3#16 }

structure WidgetModelOut where
  tag : BitVec 64
  items : List (BitVec 16)
  bitStream : List Bool

@[expose] def widgetRoundPass (acc : List (BitVec 16)) : List (BitVec 16) :=
  acc.foldr (fun x out =>
    let y := (acc.getD x.toNat 0#16) + x + 1#16
    y :: acc.reverse.take 8 ++ out) []

@[expose] def widgetRunPasses : Nat → List (BitVec 16) → List (BitVec 16)
  | 0, xs => xs
  | n + 1, xs => widgetRunPasses n (widgetRoundPass xs ++ widgetRoundPass xs.reverse)

@[expose] def widgetBuildModel (rounds : Nat) (xs : List (BitVec 16)) : WidgetModelOut :=
  let finalItems := widgetRunPasses rounds xs
  { tag := BitVec.zeroExtend 64 (finalItems.getD 0 0#16)
    items := finalItems
    bitStream := finalItems.flatMap (fun w => [w.getLsbD 0, w.getLsbD 1, w.getLsbD 2, w.getLsbD 3]) }

@[expose] def widgetEmitBits (rounds : Nat) (xs : List (BitVec 16)) : List Bool :=
  (widgetBuildModel rounds xs).bitStream

/-! ## 1. Safe `AbiSpec` Projection Reduction in `sym_call` -/

@[expose] def widgetModelCalleeSpec (prof : WidgetProfile) (buf : BitVec 64)
    (xs : List (BitVec 16)) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ⌜rb.x0 = buf⌝ ∗ ptsToU64 buf .full 0#64
  post := fun _ rb' =>
    let r := widgetBuildModel prof.cfg.rounds xs
    ⌜rb'.x0 = r.tag⌝ ∗ ptsToU64 buf .full (BitVec.ofNat 64 r.items.length)

@[expose] def widgetModelCallerAtom : CodeAtom :=
  { id := { unit := "widget_wave2_test.o", idx := 0 }
    align := 4
    bytes := wordsToBytes [
      0xd10043ff#32, -- 0x00: sub sp, sp, #16
      0xf90003fe#32, -- 0x04: str x30, [sp]
      0x94000000#32, -- 0x08: bl  widget_model_callee
      0xf94003fe#32, -- 0x0c: ldr x30, [sp]
      0x910043ff#32, -- 0x10: add sp, sp, #16
      0xd65f03c0#32  -- 0x14: ret
    ]
    relocs := [
      { offset := 0x08, kind := .call26, target := .sym "widget_model_callee" false, addend := 0 }
    ] }

set_option maxHeartbeats 40000 in
theorem test_sym_call_preserves_open_model_projs
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (buf : BitVec 64) (xs : List (BitVec 16))
    (hcallee : AbiCallOk onExit (pl.callTarget widgetModelCallerAtom.id 0x08 (.sym "widget_model_callee" false))
      calleeCtx (widgetModelCalleeSpec .alpha buf xs)) :
    AbiCallOk onExit (pl.atomAddr widgetModelCallerAtom.id)
      (CodeAtomLoaded widgetModelCallerAtom pl ∗ calleeCtx)
      { stackNeed := 16
        pre := fun rb => ⌜rb.x0 = buf⌝ ∗ ptsToU64 buf .full 0#64
        post := fun _ rb' =>
          ⌜rb'.x0 = (widgetBuildModel 22 xs).tag⌝ ∗
            ptsToU64 buf .full (BitVec.ofNat 64 (widgetBuildModel 22 xs).items.length) } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only
  sym_open_inv as ⟨hx0⟩
  sym_stack_alloc 16
  sym_steps
  sym_call hcallee
  sym_steps
  sym_stack_free
  sym_ret

-- Negative `#guard_msgs` test: missing spatial precondition fails fast without unfolding `widgetBuildModel`
/--
error: sym_call: failed to apply contract for `TargetRef.sym "widget_model_callee"
  false` at offset 8: sym_call: spatial precondition `ptsToU64 buf Dfrac.full
  0#64` not found in `CodeAtomLoaded widgetModelCallerAtom pl ∗
  regsOwn
      { x0 := rb0.x0, x1 := rb0.x1, x2 := rb0.x2, x3 := rb0.x3, x4 := rb0.x4, x5 := rb0.x5, x6 := rb0.x6, x7 := rb0.x7,
        x8 := rb0.x8, x9 := rb0.x9, x10 := rb0.x10, x11 := rb0.x11, x12 := rb0.x12, x13 := rb0.x13, x14 := rb0.x14,
        x15 := rb0.x15, x16 := rb0.x16, x17 := rb0.x17, x18 := rb0.x18, x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21,
        x22 := rb0.x22, x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26, x27 := rb0.x27, x28 := rb0.x28,
        x29 := rb0.x29, x30 := rb0.x30, sp := rb0.sp - 16#64, pstate := rb0.pstate, fpsr := rb0.fpsr,
        simd :=
          { v0 := rb0.simd.v0, v1 := rb0.simd.v1, v2 := rb0.simd.v2, v3 := rb0.simd.v3, v4 := rb0.simd.v4,
            v5 := rb0.simd.v5, v6 := rb0.simd.v6, v7 := rb0.simd.v7, v8 := rb0.simd.v8, v9 := rb0.simd.v9,
            v10 := rb0.simd.v10, v11 := rb0.simd.v11, v12 := rb0.simd.v12, v13 := rb0.simd.v13, v14 := rb0.simd.v14,
            v15 := rb0.simd.v15, v16 := rb0.simd.v16, v17 := rb0.simd.v17, v18 := rb0.simd.v18, v19 := rb0.simd.v19,
            v20 := rb0.simd.v20, v21 := rb0.simd.v21, v22 := rb0.simd.v22, v23 := rb0.simd.v23, v24 := rb0.simd.v24,
            v25 := rb0.simd.v25, v26 := rb0.simd.v26, v27 := rb0.simd.v27, v28 := rb0.simd.v28, v29 := rb0.simd.v29,
            v30 := rb0.simd.v30, v31 := rb0.simd.v31 } } ∗
    ptsTo (rb0.sp - 16#64) Dfrac.full (leBytes64 rb0.x30) ∗
      ptsToUninit (rb0.sp - 16#64 + 8#64) 8 ∗ StackBelow (rb0.sp - 16#64) 0 ∗ calleeCtx`
-/
#guard_msgs in
set_option maxHeartbeats 40000 in
example (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (buf : BitVec 64) (xs : List (BitVec 16))
    (hcallee : AbiCallOk onExit (pl.callTarget widgetModelCallerAtom.id 0x08 (.sym "widget_model_callee" false))
      calleeCtx (widgetModelCalleeSpec .alpha buf xs)) :
    AbiCallOk onExit (pl.atomAddr widgetModelCallerAtom.id)
      (CodeAtomLoaded widgetModelCallerAtom pl ∗ calleeCtx)
      { stackNeed := 16
        pre := fun rb => ⌜rb.x0 = buf⌝
        post := fun _ _ => emp } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only
  sym_open_inv as ⟨hx0⟩
  sym_stack_alloc 16
  sym_steps
  sym_call hcallee

/-! ## 2. Existential `∃ₛ` & Open-`List` `⌜...⌝` Matching in Tail-Call `sym_call` -/

@[expose] def widgetTailStreamSpec (buf : BitVec 64) (pfx : List Bool)
    (xs : List (BitVec 16)) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ⌜rb.x0 = buf⌝ ∗ ptsToU64 buf .full 1#64
  post := fun _ _ =>
    ∃ₛ outBits : List Bool,
      ⌜outBits = pfx ++ widgetEmitBits 22 xs ∧ outBits.length ≥ pfx.length⌝ ∗
        ptsToU64 buf .full 2#64

@[expose] def widgetTailJumpAtom : CodeAtom :=
  { id := { unit := "widget_wave2_test.o", idx := 1 }
    align := 4
    bytes := wordsToBytes [
      0x14000000#32 -- 0x00: b widget_tail_stream
    ]
    relocs := [
      { offset := 0x00, kind := .jump26, target := .sym "widget_tail_stream" false, addend := 0 }
    ] }

set_option maxHeartbeats 40000 in
theorem test_tail_call_alpha_renamed_sepExists_open_list
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (buf : BitVec 64) (pfx : List Bool) (xs : List (BitVec 16))
    (hcallee : AbiCallOk onExit (pl.callTarget widgetTailJumpAtom.id 0x00 (.sym "widget_tail_stream" false))
      calleeCtx (widgetTailStreamSpec buf pfx xs)) :
    AbiCallOk onExit (pl.atomAddr widgetTailJumpAtom.id)
      (CodeAtomLoaded widgetTailJumpAtom pl ∗ calleeCtx)
      { stackNeed := 0
        pre := fun rb => ⌜rb.x0 = buf⌝ ∗ ptsToU64 buf .full 1#64
        post := fun _ _ =>
          ∃ₛ finalBits : List Bool,
            ⌜finalBits = pfx ++ widgetEmitBits 22 xs ∧ finalBits.length ≥ pfx.length⌝ ∗
              ptsToU64 buf .full 2#64 } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only
  sym_open_inv as ⟨hx0⟩
  sym_call hcallee

/-! ## 3. Bounded `closeStepSideProp` & `tryClosePureBasic` on Open `List` & Sub-Word `BitVec` Equalities -/

@[expose] def alphaNopRetAtom : CodeAtom :=
  { id := { unit := "widget_wave2_test.o", idx := 2 }
    align := 4
    bytes := wordsToBytes [
      0xd65f03c0#32 -- 0x00: ret
    ] }

@[expose] def alphaMask16 (v : BitVec 16) : BitVec 16 := v

set_option maxHeartbeats 40000 in
theorem test_sym_ret_open_list_and_bv16_fast
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (b : BitVec 16) (pfx extra : List Bool) (xs : List (BitVec 16))
    (hextra : extra = []) :
    AbiCallOk onExit (pl.atomAddr alphaNopRetAtom.id)
      (CodeAtomLoaded alphaNopRetAtom pl)
      { stackNeed := 0
        pre := fun _ => emp
        post := fun _ _ =>
          ⌜alphaMask16 b = b ∧
            pfx ++ widgetEmitBits 22 xs ++ extra = pfx ++ widgetEmitBits 22 xs⌝ } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only
  subst extra
  sym_ret

-- Negative `#guard_msgs` test: unowned spatial postcondition & non-trivial open `List` pure goal surface fast
/--
error: unsolved goals
onExit : ProcessOutcome → Prop
pl : LinkPlacement
ptr : BitVec 64
pfx : List Bool
xs : List (BitVec 16)
rb0 : MachineRegs
hsp : rb0.sp.toNat % 16 = 0
⊢ pfx = []

onExit : ProcessOutcome → Prop
pl : LinkPlacement
ptr : BitVec 64
pfx : List Bool
xs : List (BitVec 16)
rb0 : MachineRegs
hsp : rb0.sp.toNat % 16 = 0
⊢ CodeAtomLoaded alphaNopRetAtom pl ⊢ |==> ptsToU64 ptr Dfrac.full 9#64
-/
#guard_msgs in
set_option maxHeartbeats 40000 in
example (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ptr : BitVec 64) (pfx : List Bool) (xs : List (BitVec 16)) :
    AbiCallOk onExit (pl.atomAddr alphaNopRetAtom.id)
      (CodeAtomLoaded alphaNopRetAtom pl)
      { stackNeed := 0
        pre := fun _ => emp
        post := fun _ _ =>
          ptsToU64 ptr .full 9#64 ∗
            ⌜pfx ++ widgetEmitBits 22 xs = widgetEmitBits 22 xs⌝ } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only
  sym_ret

/-! ## 4. Named `ObjDataAtom.id` Preservation & Higher-Order `∃ₛ` Pattern Unification -/

@[expose] def widgetGlobalAtomId : AtomId := { unit := "widget_wave2_test.o", idx := 9 }

@[expose] def widgetGlobalAtom : ObjDataAtom :=
  { id := widgetGlobalAtomId
    kind := .writableData
    align := 8
    size := 8
    bytes := List.replicate 8 0#8 }

private theorem extract_exists_head {α : Sort _} {P R : SepProp} {Q : α → SepProp}
    (hperm : P ⊢ (∃ₛ x, Q x) ∗ R) (_hk : α → True) : P ⊢ P :=
  let _ := hperm
  Entails.rfl

set_option maxHeartbeats 40000 in
theorem test_higher_order_sepExists_and_atomId_preserved
    (pl : LinkPlacement) (v : BitVec 64) :
    ((∃ₛ flag : Bool, ⌜flag = true⌝ ∗ ptsToU64 (pl.atomAddr widgetGlobalAtom.id) .full v) ∗
      (∃ₛ bs : List (BitVec 8), ⌜bs.length = 8⌝ ∗ emp)) ⊢
    ((∃ₛ flag : Bool, ⌜flag = true⌝ ∗ ptsToU64 (pl.atomAddr widgetGlobalAtom.id) .full v) ∗
      (∃ₛ bs : List (BitVec 8), ⌜bs.length = 8⌝ ∗ emp)) := by
  refine extract_exists_head (by sep_frame; exact Entails.rfl) (fun (_ : Bool) => trivial)

/-! ## 5. Per-Conjunct `hpre` & Conditional `ite` `stackNeed` / Bound Discharge in `sym_call` -/

@[expose] def alphaCondStackCalleeSpec (mode buf : BitVec 64) (extraNeed limit : Nat) : AbiSpec where
  stackNeed := if mode = 0#64 then 0 else 32 + extraNeed
  pre := fun rb =>
    ⌜True ∧
      rb.x0 = buf ∧
      0 < limit ∧
      limit ≤ 2 ^ 36 ∧
      (if mode = 0#64 then 4 else 8) ≤ limit ∧
      rb.x1 = rb.x1⌝ ∗
    ptsToU64 buf .full 0#64
  post := fun _ _ => ptsToU64 buf .full 1#64

set_option maxHeartbeats 40000 in
theorem test_sym_call_conditional_stackNeed_and_conj_hpre
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (mode buf : BitVec 64) (extraNeed limit : Nat)
    (hlim : 8 ≤ limit) (hmax : limit ≤ 2 ^ 36)
    (hcallee : AbiCallOk onExit (pl.callTarget widgetModelCallerAtom.id 0x08 (.sym "widget_model_callee" false))
      calleeCtx (alphaCondStackCalleeSpec mode buf extraNeed limit)) :
    AbiCallOk onExit (pl.atomAddr widgetModelCallerAtom.id)
      (CodeAtomLoaded widgetModelCallerAtom pl ∗ calleeCtx)
      { stackNeed := 80 + extraNeed
        pre := fun rb => ⌜rb.x0 = buf⌝ ∗ ptsToU64 buf .full 0#64
        post := fun _ _ => ptsToU64 buf .full 1#64 } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only
  sym_open_inv as ⟨hx0⟩
  sym_stack_alloc 16
  sym_steps
  sym_call hcallee
  sym_steps
  sym_stack_free
  sym_ret

-- Negative `#guard_msgs` test: failing conjunct in multi-conjunct `hpre` pinpoints only the single failing leaf
/--
error: sym_call: failed to apply contract for `TargetRef.sym "widget_model_callee"
  false` at offset 8: sym_step: failed to discharge side obligation `hpre : (if mode = 0#64 then 4 else 8) ≤ limit`
-/
#guard_msgs in
set_option maxHeartbeats 40000 in
example (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (mode buf : BitVec 64) (extraNeed limit : Nat)
    (hpos : 0 < limit) (hmax : limit ≤ 2 ^ 36)
    (hcallee : AbiCallOk onExit (pl.callTarget widgetModelCallerAtom.id 0x08 (.sym "widget_model_callee" false))
      calleeCtx (alphaCondStackCalleeSpec mode buf extraNeed limit)) :
    AbiCallOk onExit (pl.atomAddr widgetModelCallerAtom.id)
      (CodeAtomLoaded widgetModelCallerAtom pl ∗ calleeCtx)
      { stackNeed := 80 + extraNeed
        pre := fun rb => ⌜rb.x0 = buf⌝ ∗ ptsToU64 buf .full 0#64
        post := fun _ _ => ptsToU64 buf .full 1#64 } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only
  sym_open_inv as ⟨hx0⟩
  sym_stack_alloc 16
  sym_steps
  sym_call hcallee

/-! ## 6. Wildcard `Iface.isPers` + Large Struct Offsets in `sym_call` & `_` Binders in `sym_open_inv` -/

structure WidgetDepsIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  isPers : SepPersistent Ctx
  Own : BitVec 64 → SepProp

attribute [instance] WidgetDepsIface.isPers

structure BetaDepsIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  isPers : SepPersistent Ctx

attribute [instance] BetaDepsIface.isPers

set_option maxHeartbeats 40000 in
theorem test_sym_call_large_offsets_and_iface_pers
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (wDeps : WidgetDepsIface onExit pl) (bDeps : BetaDepsIface onExit pl)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (mode buf base ownPtr : BitVec 64) (dq1 dq2 dq3 : Dfrac)
    (v1 v2 v4 : BitVec 64) (v3 : BitVec 32)
    (extraNeed limit : Nat) (hlim : 8 ≤ limit) (hmax : limit ≤ 2 ^ 36)
    (_hsn_al : (base + 62232#64).toNat % 8 = 0)
    (_h1_al : (base + 58384#64).toNat % 8 = 0)
    (hcallee : AbiCallOk onExit (pl.callTarget widgetModelCallerAtom.id 0x08 (.sym "widget_model_callee" false))
      calleeCtx (alphaCondStackCalleeSpec mode buf extraNeed limit)) :
    AbiCallOk onExit (pl.atomAddr widgetModelCallerAtom.id)
      (CodeAtomLoaded widgetModelCallerAtom pl ∗ wDeps.Ctx ∗ bDeps.Ctx ∗ calleeCtx)
      { stackNeed := 80 + extraNeed
        pre := fun rb =>
          ⌜rb.x0 = buf ∧ buf = buf⌝ ∗
          ptsToU64 buf .full 0#64 ∗
          ptsToU64 (base + 58384#64) dq1 v1 ∗
          ptsToU64 (base + 58392#64) dq2 v2 ∗
          ptsToU32 (base + 19484#64) dq3 v3 ∗
          ptsToU64 (base + 62232#64) .full v4 ∗
          wDeps.Own ownPtr
        post := fun _ _ =>
          ptsToU64 buf .full 1#64 ∗
          ptsToU64 (base + 58384#64) dq1 v1 ∗
          ptsToU64 (base + 58392#64) dq2 v2 ∗
          ptsToU32 (base + 19484#64) dq3 v3 ∗
          ptsToU64 (base + 62232#64) .full v4 ∗
          wDeps.Own ownPtr } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only
  sym_open_inv as ⟨hx0, _⟩
  sym_stack_alloc 16
  sym_steps
  sym_call hcallee
  sym_steps
  sym_stack_free
  sym_ret

/--
error: unsolved goals
base : BitVec 64
_hsn_al : (base + 62232#64).toNat % 8 = 0
n : Nat
⊢ n % 4096 = 0
-/
#guard_msgs in
set_option maxHeartbeats 40000 in
example (base : BitVec 64) (_hsn_al : (base + 62232#64).toNat % 8 = 0) (n : Nat) :
    emp ⊢ (⌜n % 4096 = 0⌝ : SepProp) := by
  sep_frame

/-! ## 7. Propositional `BitVec 64` Constant-Offset Canonicalization in `sep_perm`, `sep_frame`, `sep_rw` -/

def SubHdrPacked (hdr : BitVec 64) (a b : BitVec 8) (v : BitVec 64) : SepProp :=
  ptsToU8 hdr .full a ∗ ptsToU8 (hdr + 1#64) .full b ∗ ptsToU64 (hdr + 16#64) .full v

theorem subHdrPacked_pack (base : BitVec 64) (a b : BitVec 8) (v : BitVec 64) :
    (ptsToU8 (base + 8#64) .full a ∗
      ptsToU8 (base + 9#64) .full b ∗
      ptsToU64 (base + 24#64) .full v) ⊢
      SubHdrPacked (base + 8#64) a b v := by
  unfold SubHdrPacked
  sep_perm

theorem test_canon_offset_sep_rw_and_frame
    (base sp : BitVec 64) (a b : BitVec 8) (v w : BitVec 64) :
    (ptsToU64 ((sp - 96#64) + 16#64) .full w ∗
      ptsToU8 ((base + 8#64) + 1#64) .full b ∗
      ptsToU64 (base + 24#64 + (4096#64 + -4096#64)) .full v ∗
      ptsToU8 (base + 8#64) .full a) ⊢
      SubHdrPacked (base + 8#64) a b v ∗ ptsToU64 (sp - 80#64) .full w := by
  sep_rw [subHdrPacked_pack base a b v]
  sep_frame

/--
error: sep_perm: could not derive RHS from LHS:
  LHS: ptsToU8 (base + 8#64 + 1#64) Dfrac.full b
  RHS: ptsToU8 (base + 10#64) Dfrac.full b
-/
#guard_msgs in
example (base : BitVec 64) (b : BitVec 8) :
    ptsToU8 ((base + 8#64) + 1#64) .full b ⊢ ptsToU8 (base + 10#64) .full b := by
  sep_perm

/-! ## 8. Structure `Prop`-Field Extraction (Type Configs + Nested Substructures) -/

structure WidgetSubBounds (cap limit : Nat) : Prop where
  cap_ge : 80 ≤ cap
  lim_ge : 8 ≤ limit

structure WidgetPassCfg (vlaBase : BitVec 64) (cap limit : Nat) : Type where
  tagWord : BitVec 64
  vla_align : vlaBase.toNat % 16 = 0
  sub : WidgetSubBounds cap limit

theorem test_struct_prop_field_extraction
    (vlaBase : BitVec 64) (cap limit : Nat)
    (cfg : WidgetPassCfg vlaBase cap limit) :
    StackBelow vlaBase cap ⊢
      ⌜vlaBase.toNat % 16 = 0 ∧ 8 ≤ limit⌝ ∗ StackBelow vlaBase 64 := by
  sep_frame

/--
error: unsolved goals
vlaBase : BitVec 64
cap limit : Nat
cfg : WidgetPassCfg vlaBase cap limit
⊢ vlaBase.toNat % 32 = 0
-/
#guard_msgs in
example (vlaBase : BitVec 64) (cap limit : Nat)
    (cfg : WidgetPassCfg vlaBase cap limit) :
    emp ⊢ (⌜vlaBase.toNat % 32 = 0⌝ : SepProp) := by
  sep_frame

/-! ## 9. Ground `DataProc1` `BitVec` `simproc`s (`CLZ`, `CLS`, `REV*`) -/

theorem test_dataproc1_ground_simprocs :
    Arm64.countLeadingZeros 0x4000#64 = 49 ∧
    Arm64.countLeadingZeros 0x80#32 = 24 ∧
    Arm64.countLeadingSigns 0xffff_ffff_ffff_fffe#64 = 62 ∧
    Arm64.rev16_64 0x0102_0304_0506_0708#64 = 0x0201_0403_0605_0807#64 ∧
    Arm64.rev32_64 0x0102_0304_0506_0708#64 = 0x0403_0201_0807_0605#64 ∧
    Arm64.rev64 0x0102_0304_0506_0708#64 = 0x0807_0605_0403_0201#64 := by
  simp

-- `clz x8, x0; cmp x8, #49; b.ne 0x14; rev x0, x0; ret; mov x0, #0; ret`
@[expose] def widgetClzBranchAtom : CodeAtom :=
  { id := { unit := "widget_wave2_test.o", idx := 19 }
    align := 4
    bytes := wordsToBytes [
      0xdac01008#32, -- 0x00: clz x8, x0
      0xf100c51f#32, -- 0x04: cmp x8, #49
      0x54000061#32, -- 0x08: b.ne 0x14
      0xdac00c00#32, -- 0x0c: rev x0, x0
      0xd65f03c0#32, -- 0x10: ret
      0xd2800000#32, -- 0x14: mov x0, #0
      0xd65f03c0#32  -- 0x18: ret
    ] }

set_option maxHeartbeats 40000 in
theorem test_clz_branch_and_rev64_sym_block
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs) :
    Reaches onExit (pl.atomAddr widgetClzBranchAtom.id)
      (CodeAtomLoaded widgetClzBranchAtom pl ∗
        regsOwn { rb0 with x0 := 0x4000#64 })
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved { rb0 with x0 := 0x4000#64 } rb'⌝ ∗
          regsOwn rb' ∗ ⌜rb'.x0 = 0x0040_0000_0000_0000#64 ∧ rb'.x8 = 49#64⌝) := by
  sym_block
  sym_ret

/--
error: `simp` made no progress
-/
#guard_msgs in
example (x : BitVec 64) : Arm64.countLeadingZeros x = 0 := by
  simp

end AtomSep.Testing.FrictionUpgradesWave2
