/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Focus
import ProofLib.VDec.IR.Loop
import ProofLib.VDec.Extract.RWArray
import ProofLib.VDec.Extract.LiftMacro
import ProofLib.VDec.Extract.StateBridge
import ProofLib.Sep.Tactics

/-!
# VDec Proof Infrastructure Regression Tests (`ProofLib.Testing.VDec.Wave2InfraTests`)

End-to-end and unit regression tests exercising:
1. **`ir_call`** inside `wpOps` / `wpTerm` / `IRReaches`: void (`rc = 0`), 1-return (`with r0`),
   2-return (`with a b`), `x8` `sret`, pure-augmented pre, `Op.callIndirect`, `Term.tailCall`
   (both `allocas = []` and non-empty `allocas`), plus negative `#guard_msgs`.
2. **`ir_open_inv`**, **`ir_sep_rw`**, and **`ir_sep_apply`** directly inside `wpOps` and
   `IRReaches` (for both `⊢` and `⊢ |==>` invariants).
3. **`Focus` 32/64-bit slice-lemma unification**: `hent`-first argument order in
   `wpOps_load32_u32_slice`, `wpOps_load64_slice`, `wpOps_store32_slice`.
4. **Unambiguous `open AtomSep VDec.IR`**: `sepExists_sepConj_left` and
   `truncate32_zeroExtend64` resolve without ambiguity.
5. **Universe-polymorphic `wpOps_exists_left_frame` & `ir_exists`** over `Type 1`, plus
   `irFnOk_abiSret7` / `irFnOk_abiSret8`.
6. **Declarative `vdec_lift`** (`vdec_lift ir` and `vdec_lift monadic`) on real AArch64 `CodeAtom`s.
7. **Exact mod-16 per-alloca alignment (`AllocaBaseBoundsMod16Ok`)**: `off = 4` (`ab 0 ||| 1#64 =
   ab 0 + 1#64` with `allAllocasAligned8 = false`) and mixed `off = 8` / `off = 108` layouts.
8. **`ProofLib.VDec.Extract.RWArray`**: typed `u8`/`u16`/`u32`/`u64` `Option (BitVec 8)` slice
   algebra and pairwise `NoOvl` multi-region dispatch.
9. **Monadic & State bridge extensions**: `MProgOk.tailCall` with `|==>`, fractional `dq`
   `mprog_load_ptsTo_dq` / `mprog_load_u{8,16,32,64}_dq` + `mprog_{bupd_sub,exists_sub,pull_pure}`,
   and relational `liftFnAtom_state_sret_void_rel_sound`.
-/

set_option autoImplicit false

namespace VDec.Testing.Wave2Infra

open Arm64 Arm64.Process Arm64.Obj AtomSep AtomSep.ObjLink
open VDec.IR VDec.Lift VDec.Extract VDec.Extract.RWArray

public abbrev le32 (w : BitVec 32) : List (BitVec 8) :=
  [w.truncate 8, (w >>> 8).truncate 8, (w >>> 16).truncate 8, (w >>> 24).truncate 8]

private def calleeSavedLocs : List (Loc × SymVal) :=
  [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20),
   (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22),
   (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24),
   (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26),
   (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28),
   (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)]

/-! ## 1. `ir_call` in `wpOps`, `wpTerm`, and `IRReaches` -/

section IrCallTests

@[expose] public def w2VoidSpec (oldV : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre rb := ptsToU64 rb.x0 .full oldV
  post rb _ := ptsToU64 rb.x0 .full (rb.x1 + 1#64)

@[expose] public def w2Ret1PureSpec (n : Nat) : AbiSpec where
  stackNeed := 0
  pre rb := ⌜n < 64⌝ ∗ ptsToU64 rb.x0 .full (BitVec.ofNat 64 n)
  post rb rb' :=
    ⌜rb'.x0 = rb.x1 + BitVec.ofNat 64 n⌝ ∗ ptsToU64 rb.x0 .full (BitVec.ofNat 64 n)

@[expose] public def w2Ret2Spec (v : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre rb := ptsToU64 rb.x0 .full v
  post rb rb' :=
    (∃ₛ w : BitVec 64, ⌜rb'.x0 = w ∧ rb'.x1 = v + w⌝ ∗ ptsToU64 rb.x0 .full w)

@[expose] public def w2SretSpec (v : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre rb := ptsToUninit rb.x8 8 ∗ ptsToU64 rb.x0 .full v
  post rb _ := ptsToU64 rb.x8 .full (v ^^^ rb.x1) ∗ ptsToU64 rb.x0 .full v

@[expose] public def w2TailSpec (v : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre rb := ptsToU64 rb.x0 .full v
  post rb rb' := ⌜rb'.x0 = v + 7#64⌝ ∗ ptsToU64 rb.x0 .full (v + 7#64)

@[expose] public def w2Callees (pl : LinkPlacement) (indTarget : BitVec 64) : CalleeEnv :=
  calleeEnvOfListWithAddr pl [] [
    fun s => ∃ oldV, s = abiCallSpec 2 0 (w2VoidSpec oldV),
    fun s => ∃ n, s = abiCallSpec 2 1 (w2Ret1PureSpec n),
    fun s => ∃ v, s = abiCallSpec 1 2 (w2Ret2Spec v),
    fun s => ∃ v, s = abiCallSpecSret 2 0 (w2SretSpec v),
    fun s => ∃ v, s = abiCallSpec 1 1 (w2TailSpec v)
  ] (fun addr s => addr = indTarget ∧ ∃ oldV, s = abiCallSpecAddr 2 0 (w2VoidSpec oldV))

/-- End-to-end `ir_call` test chaining void (`rc = 0`), `x8` `sret`, 1-ret (`with r0`),
    2-ret (`with a b`), and `Op.callIndirect` inside `wpOps`. -/
public theorem ir_call_chain_test (pl : LinkPlacement) (indTarget p q sretPtr x0 v0 : BitVec 64)
    (n : Nat) (hn : n < 64) (ab : AllocaId → BitVec 64) :
    wpOps (w2Callees pl indTarget) ab
      [ .call 0 [5, 3] 0,
        .call 3 [2, 5, 3] 0,
        .call 1 [4, 3] 1,
        .call 2 [3] 2,
        .callIndirect 3 [8, 4] 0 ]
      [.i64 indTarget, .i64 (x0 + 1#64), .i64 sretPtr, .i64 x0, .i64 q, .i64 p]
      (ptsToUninit sretPtr 8 ∗ ptsToU64 q .full (BitVec.ofNat 64 n) ∗ ptsToU64 p .full v0)
      (fun env' P' =>
        wpTerm (w2Callees pl indTarget)
          (fun _ _ _ => True)
          (fun rv P =>
            P ⊢ ∃ₛ w : BitVec 64,
              ⌜rv = [Val.i64 (x0 + BitVec.ofNat 64 n), Val.i64 w,
                     Val.i64 (((x0 + 1#64) ^^^ x0) + w)]⌝ ∗
              ptsToU64 sretPtr .full w ∗ ptsToU64 p .full (x0 + 2#64) ∗
              ptsToU64 q .full (BitVec.ofNat 64 n))
          (.ret [2, 1, 0]) env' P' [] ab (fun _ _ => False)) := by
  ir_call (w2VoidSpec v0)
  ir_call (w2SretSpec (x0 + 1#64))
  ir_call (w2Ret1PureSpec n) with r0
  ir_pure_left hr0
  ir_call (w2Ret2Spec ((x0 + 1#64) ^^^ x0)) with a b
  ir_exists w
  ir_pure_left ⟨ha, hb⟩
  ir_call (w2VoidSpec (x0 + 1#64))
  apply wpOps.nil
  dsimp only [wpTerm, envGetList, envGet]
  have hx : x0 + 1#64 + 1#64 = x0 + 2#64 := by bv_omega
  rw [hx]
  refine Entails.trans ?_ (sepExists_intro _ w)
  exact pure_sepConj_intro_left (by simp [hr0, ha, hb]) (by sep_perm)

/-- `ir_call` on `Term.tailCall` inside `wpOps` with empty `allocas`. -/
public theorem ir_call_tail_nil_test (pl : LinkPlacement) (indTarget p v0 : BitVec 64)
    (ab : AllocaId → BitVec 64) :
    wpOps (w2Callees pl indTarget) ab [] [Val.i64 p] (ptsToU64 p .full v0)
      (fun env' P' =>
        wpTerm (w2Callees pl indTarget) (fun _ _ _ => True)
          (fun rv P => P ⊢ ⌜rv = [Val.i64 (v0 + 7#64)]⌝ ∗ ptsToU64 p .full (v0 + 7#64))
          (.tailCall 4 [0]) env' P' [] ab (fun _ _ => False)) := by
  ir_call (w2TailSpec v0)
  intro rv
  rcases rv with _ | ⟨r0, _ | _⟩ <;> simp only [abiCallPost, regsOfArgs, sepConj_emp]
  · exact pure_elim False.elim
  · cases r0 <;> try exact pure_elim False.elim
    exact pure_sepConj_elim_left fun hr0 => pure_sepConj_intro_left (by simp [hr0]) Entails.rfl
  · exact pure_elim False.elim

/-- `ir_call` on `Term.tailCall` inside `wpOps` with non-empty `allocas` (automatically splits
    and reclaims `allocasUninit ab [8] 0`). -/
public theorem ir_call_tail_alloca_test (pl : LinkPlacement) (indTarget p v0 : BitVec 64)
    (ab : AllocaId → BitVec 64) :
    wpOps (w2Callees pl indTarget) ab [] [Val.i64 p]
      (ptsToU64 p .full v0 ∗ allocasUninit ab [8] 0)
      (fun env' P' =>
        wpTerm (w2Callees pl indTarget) (fun _ _ _ => True) (fun _ _ => False)
          (.tailCall 4 [0]) env' P' [8] ab
          (fun rv P => P ⊢ ⌜rv = [Val.i64 (v0 + 7#64)]⌝ ∗ ptsToU64 p .full (v0 + 7#64))) := by
  ir_call (w2TailSpec v0)
  intro rv
  rcases rv with _ | ⟨r0, _ | _⟩ <;> simp only [abiCallPost, regsOfArgs, sepConj_emp]
  · exact pure_elim False.elim
  · cases r0 <;> try exact pure_elim False.elim
    exact pure_sepConj_elim_left fun hr0 => pure_sepConj_intro_left (by simp [hr0]) Entails.rfl
  · exact pure_elim False.elim

/--
error: ir_call: failed to frame precondition
-/
#guard_msgs (substring := true) in
example (pl : LinkPlacement) (indTarget p q v0 : BitVec 64) (ab : AllocaId → BitVec 64) :
    wpOps (w2Callees pl indTarget) ab
      [.call 0 [1, 0] 0] [Val.i64 1#64, Val.i64 p] (ptsToU64 q .full v0)
      (fun _ _ => True) := by
  ir_call (w2VoidSpec v0)

end IrCallTests

/-! ## 2. `ir_open_inv`, `ir_sep_rw`, and `ir_sep_apply` in `wpOps` / `IRReaches` -/

section IrOpenInvTests

@[expose] public def pairInv (p s : BitVec 64) : SepProp :=
  ∃ₛ a : BitVec 64, ∃ₛ b : BitVec 64, ⌜a + b = s⌝ ∗ ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b

public theorem pairInv_open (p s : BitVec 64) :
    pairInv p s ⊢ ∃ₛ a : BitVec 64, ∃ₛ b : BitVec 64,
      ⌜a + b = s⌝ ∗ ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b := Entails.rfl

public theorem pairInv_close (p a b : BitVec 64) :
    ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b ⊢ pairInv p (a + b) :=
  Entails.trans (pure_sepConj_intro_left (rfl : a + b = a + b) Entails.rfl)
    (Entails.trans
      (sepExists_intro (fun b' => ⌜a + b' = a + b⌝ ∗ ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b') b)
      (sepExists_intro (fun a' => ∃ₛ b', ⌜a' + b' = a + b⌝ ∗ ptsToU64 p .full a' ∗ ptsToU64 (p + 8#64) .full b') a))

public theorem pairInv_open_bupd (p s : BitVec 64) :
    pairInv p s ⊢ |==> (∃ₛ a : BitVec 64, ∃ₛ b : BitVec 64,
      ⌜a + b = s⌝ ∗ ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) :=
  bupd_intro _

/-- Open a custom struct invariant inside `wpOps` with `ir_open_inv ... as [a, b, hsum]`,
    execute load/add/store via `ir_steps`, and close via `ir_sep_apply`! -/
public theorem ir_open_inv_wpOps_test (callees : CalleeEnv) (p s : BitVec 64) (R : SepProp)
    (ab : AllocaId → BitVec 64) :
    wpOps callees ab
      [ .load .X64 false true 0,
        .pure (.const64 1#64) [],
        .pure .add64 [1, 0],
        .store .X64 3 0,
        .pure (.const64 8#64) [],
        .pure .add64 [4, 0],
        .load .X64 false true 0,
        .pure .add64 [3, 0] ]
      [Val.i64 p] (R ∗ pairInv p s)
      (fun env' P' =>
        wpTerm callees (fun _ _ _ => True)
          (fun rv P => P ⊢ ⌜rv = [Val.i64 (s + 1#64)]⌝ ∗ pairInv p (s + 1#64) ∗ R)
          (.ret [0]) env' P' [] ab (fun _ _ => False)) := by
  ir_open_inv (pairInv_open p s) as [a, b, hsum]
  ir_steps
  ir_sep_apply (pairInv_close p (a + 1#64) b)
  have hsum' : a + 1#64 + b = s + 1#64 := by rw [← hsum]; bv_omega
  rw [hsum']
  exact pure_sepConj_intro_left rfl Entails.rfl

/-- `ir_open_inv` with a `⊢ |==>` lemma and `ir_sep_rw` directly inside `IRReaches`. -/
public theorem ir_open_inv_bupd_reaches_test (callees : CalleeEnv) (p s : BitVec 64) (R : SepProp)
    (ab : AllocaId → BitVec 64) :
    let fn : IRFn := {
      name := "", entry := 0, params := [.i64], retTys := [.i64], allocas := []
      blocks := [{ params := [.i64], ops := [], term := .ret [0] }]
    }
    IRReaches fn callees ab
      (fun rv => ⌜rv = [Val.i64 p]⌝ ∗ pairInv p s ∗ R)
      0 [Val.i64 p] (R ∗ pairInv p s) := by
  intro fn
  ir_open_inv (pairInv_open_bupd p s) as [a, b, hsum]
  ir_sep_rw [pairInv_close p a b]
  rw [hsum]
  ir_enter
  exact pure_sepConj_intro_left rfl Entails.rfl

/-- `ir_open_inv ... as ⟨a, b, hsum⟩` destructures multiple unpacked existential/pure binders
    via tuple `rcasesPat`. -/
public theorem ir_open_inv_tuple_pat_test (callees : CalleeEnv) (p s : BitVec 64) (R : SepProp)
    (ab : AllocaId → BitVec 64) :
    let fn : IRFn := {
      name := "", entry := 0, params := [.i64], retTys := [.i64], allocas := []
      blocks := [{ params := [.i64], ops := [], term := .ret [0] }]
    }
    IRReaches fn callees ab
      (fun rv => ⌜rv = [Val.i64 p]⌝ ∗ pairInv p s ∗ R)
      0 [Val.i64 p] (R ∗ pairInv p s) := by
  intro fn
  ir_open_inv (pairInv_open p s) as ⟨a, b, hsum⟩
  ir_sep_apply (pairInv_close p a b)
  rw [hsum]
  ir_enter
  exact pure_sepConj_intro_left rfl Entails.rfl

/--
error: ir_open_inv: pattern has 2 component(s), expected at least 3
-/
#guard_msgs (substring := true) in
example (callees : CalleeEnv) (p s : BitVec 64) (R : SepProp) (ab : AllocaId → BitVec 64) :
    wpOps callees ab [] [] (R ∗ pairInv p s) (fun _ _ => True) := by
  ir_open_inv (pairInv_open p s) as ⟨a, b⟩

end IrOpenInvTests

/-! ## 3. `Focus` Slice Unification, Unambiguous Names, & Universe-Polymorphic `ir_exists` -/

section FocusAndHygieneTests

/-- `wpOps_load32_u32_slice` puts `hent` BEFORE `haddr`/`hbnd`/`hslice`, so `?fullBs` unifies
    cleanly without manual `(fullBs := ...)`! -/
public theorem focus_slice_unification_test (callees : CalleeEnv) (base : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8)) (hlen : bs.length = 16) (ab : AllocaId → BitVec 64) :
    wpOps callees ab
      [ .pure (.const64 4#64) [],
        .pure .add64 [1, 0],
        .load .W32 false false 0 ]
      [Val.i64 base] (ptsTo base dq bs)
      (fun env' P' =>
        wpTerm callees (fun _ _ _ => True)
          (fun rv P => P ⊢ ⌜rv = [Val.i32 (Arm64.word32OfBytesLE bs 4)]⌝ ∗
            ptsTo base dq bs)
          (.ret [0]) env' P' [] ab (fun _ _ => False)) := by
  ir_pure
  refine wpOps_load32_u32_slice (base := base) (off := 4)
    (v := Arm64.word32OfBytesLE bs 4)
    (Entails.of_eq (sepConj_emp _).symm) (by simp) (by omega)
    (AtomSep.Pure.leBytes32_word32OfBytesLE (by omega)).symm ?_
  apply wpOps.nil
  dsimp only [wpTerm, envGetList, envGet]
  exact pure_sepConj_intro_left rfl (by sep_perm)

/-- `wpOps_store32_slice` also puts `hent` first so `?fullBs` unifies cleanly. -/
public theorem focus_store32_unification_test (callees : CalleeEnv) (base : BitVec 64)
    (v : BitVec 32) (bs : List (BitVec 8)) (hlen : bs.length = 8) (ab : AllocaId → BitVec 64) :
    wpOps callees ab
      [ .pure (.const64 4#64) [],
        .pure .add64 [2, 0],
        .store .W32 0 2 ]
      [Val.i32 v, Val.i64 base] (ptsTo base .full bs)
      (fun env' P' =>
        wpTerm callees (fun _ _ _ => True)
          (fun _ P => P ⊢ ptsTo base .full (AtomSep.Pure.writeSlice bs 4 (Arm64.leBytes32 v)))
          (.ret []) env' P' [] ab (fun _ _ => False)) := by
  ir_pure
  refine wpOps_store32_slice (base := base) (off := 4)
    (oldV := Arm64.word32OfBytesLE bs 4) (newV := v)
    (Entails.of_eq (sepConj_emp _).symm) (by simp) (by simp) (by omega)
    (AtomSep.Pure.leBytes32_word32OfBytesLE (by omega)).symm rfl ?_
  apply wpOps.nil
  dsimp only [wpTerm, envGetList, envGet]
  sep_perm

/-- With both `AtomSep` and `VDec.IR` open, bare `sepExists_sepConj_left` and bare
    `truncate32_zeroExtend64` resolve unambiguously (while `VDec.IR.*` remain qualified). -/
public theorem bug43_unambiguous_names_test (x : BitVec 32) (P : Nat → SepProp) (Q : SepProp) :
    (BitVec.zeroExtend 64 x).truncate 32 = x ∧
    ((∃ₛ n : Nat, P n) ∗ Q = ∃ₛ n : Nat, P n ∗ Q) ∧
    (BitVec.zeroExtend 64 x).truncate 32 = x :=
  ⟨truncate32_zeroExtend64 x, sepExists_sepConj_left P Q, VDec.IR.truncate32_zeroExtend64 x⟩

/-- `wpOps_exists_left_frame` and `ir_exists` are universe-polymorphic
    (`{α : Sort _}`), working on `Type 1` existentials without manual universe lifts. -/
public theorem univ_poly_exists_test (callees : CalleeEnv) (R : SepProp)
    (ab : AllocaId → BitVec 64) :
    wpOps callees ab [] [] (R ∗ (∃ₛ _ : (Type → Prop), emp))
      (fun env' P' =>
        wpTerm callees (fun _ _ _ => True) (fun _ P => P ⊢ R)
          (.ret []) env' P' [] ab (fun _ _ => False)) := by
  refine wpOps.conseq (Entails.of_eq (sepConj_comm _ _)) (wpOps_exists_left_frame fun _ => ?_)
  apply wpOps.nil
  dsimp only [wpTerm, envGetList, envGet]
  sep_perm

public theorem univ_poly_ir_exists_reaches_test (callees : CalleeEnv) (R : SepProp)
    (ab : AllocaId → BitVec 64) :
    let fn : IRFn := {
      name := "", entry := 0, params := [], retTys := [], allocas := []
      blocks := [{ params := [], ops := [], term := .ret [] }]
    }
    IRReaches fn callees ab (fun _ => R) 0 [] (R ∗ (∃ₛ _ : (Type → Prop), emp)) := by
  intro fn
  ir_exists _pred
  ir_enter
  sep_perm

/-- `irFnOk_abiSret7` and `irFnOk_abiSret8` exist and typecheck. -/
public theorem abiSret78_smoke_test (fn : IRFn) (callees : CalleeEnv) (spec : AbiSpec)
    (h7 : ∀ ab (sret a0 a1 a2 a3 a4 a5 a6 : BitVec 64),
      IRReaches fn callees ab
        (fun rv => abiCallPostSret spec
          [Val.i64 sret, Val.i64 a0, Val.i64 a1, Val.i64 a2, Val.i64 a3, Val.i64 a4, Val.i64 a5, Val.i64 a6] 0 rv ∗
          allocasUninit ab fn.allocas 0)
        fn.entry
        [Val.i64 sret, Val.i64 a0, Val.i64 a1, Val.i64 a2, Val.i64 a3, Val.i64 a4, Val.i64 a5, Val.i64 a6]
        (spec.pre { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6, x8 := sret } ∗
          allocasUninit ab fn.allocas 0)
        (match fn.allocas with
        | [] => fun rv => abiCallPostSret spec
            [Val.i64 sret, Val.i64 a0, Val.i64 a1, Val.i64 a2, Val.i64 a3, Val.i64 a4, Val.i64 a5, Val.i64 a6] 0 rv ∗
            allocasUninit ab [] 0
        | _ => abiCallPostSret spec
            [Val.i64 sret, Val.i64 a0, Val.i64 a1, Val.i64 a2, Val.i64 a3, Val.i64 a4, Val.i64 a5, Val.i64 a6] 0)) :
    IRFnOk fn callees (abiCallSpecSret 7 0 spec) :=
  irFnOk_abiSret7 h7

end FocusAndHygieneTests

/-! ## 4. Declarative `vdec_lift` (`ir` & `monadic`) + Mod-16 Per-Alloca Alignment -/

section VdecLiftAndMod16Tests

/-- Real AArch64 `add x0, x0, x1; ret` atom. -/
@[expose] public def addAtom : CodeAtom := {
  id := { unit := "w2", idx := 1 }, debugName := ".text.w2_add"
  bytes := le32 0x8b010000#32 ++ le32 0xd65f03c0#32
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
  blocks := [{
    params := [.i64, .i64]
    ops := [.pure .add64 [1, 0]]
    term := .ret [0]
  }]
}

private theorem add_decompiled : checkFnDecompiled addAtom addCFG addHints addIR = true := by
  decide +kernel

@[expose] public def addSpec : AbiSpec where
  stackNeed := 0
  pre _ := emp
  post rb rb' := ⌜rb'.x0 = rb.x0 + rb.x1⌝

/-- `vdec_lift ir` lifts a real `CodeAtom` to `AbiCallOk` in ~4 lines with zero manual
    `CalleeAbiEnv` / `liftFnAtom_abi_sound` / `irFnOk_abi2` boilerplate! -/
public theorem vdec_lift_ir_test (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (hctx : ctx ⊢ CodeAtomLoaded addAtom pl) :
    AbiCallOk onExit (pl.atomAddr addAtom.id) ctx addSpec := by
  vdec_lift ir addAtom addCFG addHints addIR (2, 1) (decompiled := add_decompiled)
  intro ab x0 x1
  apply irReaches_noAllocas rfl
  ir_enter; ir_steps; ir_abi_simp
  exact pure_intro rfl

/-- `vdec_lift monadic` lifts the same `CodeAtom` through `evalMonadicFuel` in ~4 lines! -/
public theorem vdec_lift_monadic_test (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (hctx : ctx ⊢ CodeAtomLoaded addAtom pl) :
    AbiCallOk onExit (pl.atomAddr addAtom.id) ctx addSpec := by
  vdec_lift monadic addAtom addCFG addHints addIR (2, 1)
    (fuel := fun _ => 4, decompiled := add_decompiled)
  intro rb ab
  simp [evalMonadicFuel, addIR, evalMonadicOps, evalPureOp, envGetList, envGet,
    addSpec, abiCallPost, Val.as64, regsOfArgs]
  exact mprog_ret_frame (pure_intro rfl)

private theorem addMonadic_eq (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (x0 x1 : BitVec 64) :
    evalMonadicFuel addIR symAddr ab 4 0 [Val.i64 x0, Val.i64 x1] =
      MProg.ret [Val.i64 (x0 + x1)] := by
  simp [evalMonadicFuel, addIR, evalMonadicOps, evalPureOp, envGetList, envGet, Val.as64]

/-- `vdec_lift monadic` normalizes `readCallArgVals*` and applies explicit `eq := ...` on `mainG`
    even when `hpre` requires manual discharge (e.g., custom `frame := ...`). -/
public theorem vdec_lift_monadic_nontrivial_hpre_and_eq_test (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded addAtom pl) :
    AbiCallOk onExit (pl.atomAddr addAtom.id) ctx addSpec := by
  vdec_lift monadic addAtom addCFG addHints addIR (2, 1)
    (frame := fun _ => ⌜True⌝ ∗ emp, fuel := fun _ => 4,
     decompiled := add_decompiled, eq := addMonadic_eq)
  · -- First subgoal: non-trivial `hpre` remains open for the caller.
    intro rb
    simp only [addSpec, rwRegionsOwn, regionsOwn, emp_sepConj]
    exact Entails.trans (pure_sepConj_intro_left trivial Entails.rfl) (bupd_intro _)
  · -- Second subgoal: `readCallArgVals_2` AND `eq := addMonadic_eq` already fired!
    intro rb ab
    simp only [addSpec, abiCallPost, regsOfArgs]
    exact mprog_ret_frame (pure_elim fun _ => pure_intro rfl)

/--
error: vdec_lift ir: option `eq` is only supported by `vdec_lift monadic`
-/
#guard_msgs (substring := true) in
example (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded addAtom pl) :
    AbiCallOk onExit (pl.atomAddr addAtom.id) ctx addSpec := by
  vdec_lift ir addAtom addCFG addHints addIR (2, 1)
    (decompiled := add_decompiled, eq := addMonadic_eq)

/--
error: `simp` made no progress
-/
#guard_msgs (substring := true) in
example (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded addAtom pl) :
    AbiCallOk onExit (pl.atomAddr addAtom.id) ctx addSpec := by
  vdec_lift monadic addAtom addCFG addHints addIR (2, 1)
    (fuel := fun _ => 4, decompiled := add_decompiled, eq := Nat.add_zero)

/-- Real AArch64 atom with a 4-byte-aligned (NOT 8-byte-aligned!) stack alloca at `sp + 4`
    (`allAllocasAligned8 = false`) using `orr x9, x8, #1` (`ab 0 ||| 1#64 = ab 0 + 1#64`)!
    Instructions:
    - `0x00`: `sub sp, sp, #16`    (`0xd10043ff`)
    - `0x04`: `add x8, sp, #4`     (`0x910013e8`)
    - `0x08`: `orr x9, x8, #1`     (`0xb2400109`)
    - `0x0c`: `strb w0, [x9]`      (`0x39000120`)
    - `0x10`: `ldrb w0, [x8, #1]`  (`0x39400500`)
    - `0x14`: `add sp, sp, #16`    (`0x910043ff`)
    - `0x18`: `ret`                (`0xd65f03c0`) -/
@[expose] public def off4Atom : CodeAtom := {
  id := { unit := "w2", idx := 2 }, debugName := ".text.w2_off4_orr1"
  bytes :=
    le32 0xd10043ff#32 ++ le32 0x910013e8#32 ++ le32 0xb2400109#32 ++
    le32 0x39000120#32 ++ le32 0x39400500#32 ++ le32 0x910043ff#32 ++ le32 0xd65f03c0#32
  relocs := []
}

private def off4CFG : FnMachCFG := {
  entry := 0, symSigs := []
  blocks := [{
    startOff := 0
    insts := [
      { inst := .addSubImm .W64 .SUB .sp .sp 16#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) .sp 4#12 false },
      { inst := .logicalImm .W64 .ORR (.gpr 9#5) (.gpr 8#5) 1#64 },
      { inst := .str .B8 (.gpr 0#5) (.Offset (.gpr 9#5) 0#64) },
      { inst := .ldr .W32 .B8 false (.gpr 0#5) (.Offset (.gpr 8#5) 1#64) },
      { inst := .addSubImm .W64 .ADD .sp .sp 16#12 false }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def off4Hints : FnHints := {
  layout := {
    frameSize := 16, maxCalleeStack := 0
    regions := [.pad 0 4, .alloca 0 4 12]
  }
  blockIns := [{ spOff := 0, symLocs := calleeSavedLocs, ssaLocs := abiEntryLocs 1 }]
  retRegs := abiRetRegs 1
}

private def off4IR : IRFn := {
  name := "", entry := 0, params := [.i64], retTys := [.i64], allocas := [12]
  blocks := [{
    params := [.i64]
    ops := [
      .pure (.allocaAddr 0 0) [],
      .pure (.const64 1#64) [],
      .pure .or64 [1, 0],
      .pure .trunc64to32 [3],
      .store .B8 1 0,
      .pure (.allocaAddr 0 0) [],
      .pure (.const64 1#64) [],
      .pure .add64 [1, 0],
      .load .B8 false false 0,
      .pure .zext32to64 [0]
    ]
    term := .ret [0]
  }]
}

private theorem off4_decompiled : checkFnDecompiled off4Atom off4CFG off4Hints off4IR = true := by
  decide +kernel

private theorem off4_not_aligned8 : off4Hints.layout.allAllocasAligned8 = false := by decide

@[expose] public def off4Spec : AbiSpec where
  stackNeed := 16
  pre _ := emp
  post rb rb' := ⌜rb'.x0 = BitVec.zeroExtend 64 (rb.x0.truncate 8)⌝

/-- End-to-end `off = 4` alloca (`allAllocasAligned8 = false`) lifted via
    `vdec_lift ir ... (alloca_mod16, ...)` proves `ab 0 ||| 1#64 = ab 0 + 1#64` cleanly! -/
public theorem alloca_mod16_off4_orr1_test (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (hctx : ctx ⊢ CodeAtomLoaded off4Atom pl) :
    AbiCallOk onExit (pl.atomAddr off4Atom.id) ctx off4Spec := by
  vdec_lift ir off4Atom off4CFG off4Hints off4IR (1, 1)
    (alloca_mod16, decompiled := off4_decompiled)
  intro ab x0 hab
  have horr : ab 0 ||| 1#64 = ab 0 + 1#64 :=
    hab.or_one_eq_add_one (i := 0) (off := 4) (by decide) (by decide)
  dsimp only [off4IR, allocasUninit]
  ir_enter
  ir_alloca_split (ab 0) [1, 1, 10]
  ir_pure
  ir_step_mem
  ir_pure
  ir_step_mem
  ir_alloca_reclaim (ab 0) [1, 1, 10]
  ir_pure
  ir_abi_simp
  have hretEq : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (BitVec.truncate 8 x0)) =
      BitVec.zeroExtend 64 (BitVec.truncate 8 x0) := by bv_omega
  simp only [off4Spec, hretEq]
  exact pure_sepConj_intro_left trivial (by sep_perm)

/-- Mixed `off = 8` / `off = 108` frame layout (`allAllocasAligned8 = false`): `allocaBaseOf_mod16`
    proves BOTH `(ab 0).toNat % 8 = 0` AND `(ab 1).toNat % 4 = 0` (and `ab 1 ||| 3#64 = ab 1 + 3#64`)
    simultaneously! -/
public theorem alloca_mod16_mixed_8_108_test (sp0 : BitVec 64) (hspAlign : sp0.toNat % 16 = 0)
    (hspGe : 128 ≤ sp0.toNat) :
    let layout : FrameLayout := {
      frameSize := 128, maxCalleeStack := 0
      regions := [.pad 0 8, .alloca 0 8 48, .pad 56 48, .pad 104 4, .alloca 1 108 4, .pad 112 16]
    }
    let ab := allocaBaseOf layout sp0
    layout.allAllocasAligned8 = false ∧
    (ab 0).toNat % 8 = 0 ∧
    (ab 1).toNat % 4 = 0 ∧
    ab 1 ||| 3#64 = ab 1 + 3#64 := by
  intro layout ab
  have hmod : AllocaBaseMod16Ok layout.allocaOffs ab :=
    allocaBaseOf_mod16 (lay := layout) (sp0 := sp0) (by decide) hspGe hspAlign
  exact ⟨by decide,
    hmod.align8 (i := 0) (off := 8) (by decide) (by decide),
    hmod.align4 (i := 1) (off := 108) (by decide) (by decide),
    hmod.or_mask_eq_add (i := 1) (off := 108) (p := 2) (m := 3) (by decide) (by omega)
      (by decide) (by omega)⟩

end VdecLiftAndMod16Tests

/-! ## 5. `ProofLib.VDec.Extract.RWArray` Multi-Region Typed `Option (BitVec 8)` Helpers -/

section RWArrayTests

/-- Typed `u8`/`u16`/`u32`/`u64` read-after-write same & disjoint-index round-trips on a
    partially-initialized `List (Option (BitVec 8))` buffer. -/
public theorem rwarray_typed_roundtrip_test (v8 : BitVec 8) (v16 : BitVec 16)
    (v32a v32b : BitVec 32) (v64 : BitVec 64) :
    let obs0 : List (Option (BitVec 8)) := List.replicate 32 none
    let obs1 := writeOptU32 obs0 0 v32a
    let obs2 := writeOptU32 obs1 4 v32b
    let obs3 := writeOptU16 obs2 8 v16
    let obs4 := writeOptU8 obs3 10 v8
    let obs5 := writeOptU64 obs4 16 v64
    readOptU32 obs5 0 = some v32a ∧
    readOptU32 obs5 4 = some v32b ∧
    readOptU16 obs5 8 = some v16 ∧
    readOptU8 obs5 10 = some v8 ∧
    readOptU64 obs5 16 = some v64 := by
  intro obs0 obs1 obs2 obs3 obs4 obs5
  have hl0 : obs0.length = 32 := by simp [obs0]
  have hl1 : obs1.length = 32 := by simp [obs1, hl0]
  have hl2 : obs2.length = 32 := by simp [obs2, hl1]
  have hl3 : obs3.length = 32 := by simp [obs3, hl2]
  have hl4 : obs4.length = 32 := by simp [obs4, hl3]
  have h5_0 : readOptSlice obs5 0 4 = readOptSlice obs2 0 4 := by
    rw [show obs5 = writeOptU64 obs4 16 v64 from rfl, writeOptU64,
        readOptSlice_writeOptSlice_disjoint (by simp [hl4, Arm64.leBytes64]) (Or.inl (by omega)),
        show obs4 = writeOptU8 obs3 10 v8 from rfl, writeOptU8,
        readOptSlice_writeOptSlice_disjoint (by simp [hl3]) (Or.inl (by omega)),
        show obs3 = writeOptU16 obs2 8 v16 from rfl, writeOptU16,
        readOptSlice_writeOptSlice_disjoint (by simp [hl2, Arm64.leBytes16]) (Or.inl (by omega))]
  have h5_4 : readOptSlice obs5 4 4 = readOptSlice obs2 4 4 := by
    rw [show obs5 = writeOptU64 obs4 16 v64 from rfl, writeOptU64,
        readOptSlice_writeOptSlice_disjoint (by simp [hl4, Arm64.leBytes64]) (Or.inl (by omega)),
        show obs4 = writeOptU8 obs3 10 v8 from rfl, writeOptU8,
        readOptSlice_writeOptSlice_disjoint (by simp [hl3]) (Or.inl (by omega)),
        show obs3 = writeOptU16 obs2 8 v16 from rfl, writeOptU16,
        readOptSlice_writeOptSlice_disjoint (by simp [hl2, Arm64.leBytes16]) (Or.inl (by omega))]
  have h5_8 : readOptSlice obs5 8 2 = readOptSlice obs3 8 2 := by
    rw [show obs5 = writeOptU64 obs4 16 v64 from rfl, writeOptU64,
        readOptSlice_writeOptSlice_disjoint (by simp [hl4, Arm64.leBytes64]) (Or.inl (by omega)),
        show obs4 = writeOptU8 obs3 10 v8 from rfl, writeOptU8,
        readOptSlice_writeOptSlice_disjoint (by simp [hl3]) (Or.inl (by omega))]
  have h5_10 : readOptSlice obs5 10 1 = readOptSlice obs4 10 1 := by
    rw [show obs5 = writeOptU64 obs4 16 v64 from rfl, writeOptU64,
        readOptSlice_writeOptSlice_disjoint (by simp [hl4, Arm64.leBytes64]) (Or.inl (by omega))]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold readOptU32; rw [h5_0]
    change readOptU32 (writeOptU32 obs1 4 v32b) 0 = some v32a
    rw [readOptU32_writeOptU32_idx_ne (i := 1) (j := 0) (by omega) (by omega)]
    exact readOptU32_writeOptU32_same (by omega)
  · unfold readOptU32; rw [h5_4]
    exact readOptU32_writeOptU32_same (by omega)
  · unfold readOptU16; rw [h5_8]
    exact readOptU16_writeOptU16_same (by omega)
  · unfold readOptU8; rw [h5_10]
    exact readOptU8_writeOptU8_same (by omega)
  · exact readOptU64_writeOptU64_same (by omega)

/-- Pairwise `NoOvl` 3-region dispatch: reading and writing the 3rd partially-initialized RW
    region skips regions 0 and 1 in one step each, and `readStateMem_hit_u32_head` reads typed
    `u32` directly from a partially-initialized head region. -/
public theorem rwarray_multi_region_noOvl_test (ro : List ReadRegion)
    (b0 b1 b2 : BitVec 64)
    (obs0 obs1 obs2 : List (Option (BitVec 8)))
    (h02 : NoOvl b0 obs0.length b2 obs2.length)
    (h12 : NoOvl b1 obs1.length b2 obs2.length)
    (hbnd2 : 4 + 4 ≤ obs2.length) (v : BitVec 32) :
    let rw1 := [(b0, obs0), (b1, obs1), (b2, writeOptU32 obs2 4 v)]
    writeRWRegions [(b0, obs0), (b1, obs1), (b2, obs2)] (b2 + 4#64) (Arm64.leBytes32 v) =
      some rw1 ∧
    readRWRegions rw1 (b2 + 4#64) .W32 = .hit (Arm64.leBytes32 v) ∧
    readStateMem ro [(b2, writeOptU32 obs2 4 v)] (b2 + 4#64) .W32 = some (Arm64.leBytes32 v) := by
  intro rw1
  have hlen2 : (writeOptU32 obs2 4 v).length = obs2.length := writeOptU32_length hbnd2
  have h02' : NoOvl b0 obs0.length b2 (writeOptU32 obs2 4 v).length := by rwa [hlen2]
  have h12' : NoOvl b1 obs1.length b2 (writeOptU32 obs2 4 v).length := by rwa [hlen2]
  have hbnd2' : 4 + 4 ≤ (writeOptU32 obs2 4 v).length := by omega
  have hread2 : readOptU32 (writeOptU32 obs2 4 v) 4 = some v := readOptU32_writeOptU32_same hbnd2
  have hreadBytes := readOptBytes_of_readOptU32 hbnd2' hread2
  refine ⟨?_, ?_, ?_⟩
  · exact writeRWRegions_hit_2 (off := 4) h02 h12 (by simp [Arm64.leBytes32])
      (by simpa [Arm64.leBytes32] using hbnd2)
  · exact readRWRegions_hit_2 (off := 4) (w := .W32) h02' h12' hbnd2' hreadBytes
  · exact readStateMem_hit_u32_head ro (off := 4) (by decide) hbnd2' hread2

end RWArrayTests

/-! ## 6. Monadic & State Bridge Extensions -/

section MonadicAndStateBridgeTests

/-- `MProgOk.tailCall` accepts a real `|==>` update in `hret` (weakening a `.full`
    buffer to `ptsToUninit` on tail-return). -/
public theorem tailCall_bupd_test (pl : LinkPlacement) (indTarget p q v0 w0 : BitVec 64) :
    MProgOk (α := Unit) (w2Callees pl indTarget) []
      (fun rv => ⌜rv = [Val.i64 (v0 + 7#64)]⌝ ∗ ptsToU64 p .full (v0 + 7#64) ∗ ptsToUninit q 8)
      (MProg.tailCall 4 [Val.i64 p])
      [] (ptsToU64 p .full v0 ∗ ptsToU64 q .full w0)
      (fun _ _ => ⌜False⌝) none := by
  refine MProgOk.tailCall (spec := abiCallSpec 1 1 (w2TailSpec v0)) (R := ptsToU64 q .full w0)
    (by simp [w2Callees, calleeEnvOfListWithAddr, calleePredAt]; exact ⟨v0, rfl⟩)
    (by
      simp only [tailPreWith, abiCallSpec, abiCallPre, packArgsAux, Option.elim,
        MachineRegs.writeReg64, MachineRegs.writeGpr, w2TailSpec,
        rwRegionsOwn, regionsOwn]
      exact Entails.trans (by sep_perm) (bupd_intro _))
    ?_
  intro rv
  rcases rv with _ | ⟨r0, _ | _⟩
  · simp only [abiCallSpec, abiCallPost, w2TailSpec]
    exact pure_sepConj_elim_left False.elim
  · cases r0 with
    | i64 r0 =>
        simp only [abiCallSpec, abiCallPost, w2TailSpec, regsOfArgs]
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
        refine pure_sepConj_elim_left fun hr0 => ?_
        have hdrop : ptsToU64 q .full w0 ⊢ |==> ptsToUninit q 8 := by
          have h := ptsTo_uninit_of_full q (Arm64.leBytes64 w0)
          simpa [ptsToU64, AtomSep.Pure.leBytes64_length] using h
        refine Entails.trans (sepConj_mono Entails.rfl hdrop) ?_
        refine Entails.trans (bupd_frame_l _ _) ?_
        exact bupd_mono (pure_sepConj_intro_left (by simp [hr0]) (by sep_perm))
    | _ =>
        simp only [abiCallSpec, abiCallPost, w2TailSpec]
        exact pure_sepConj_elim_left False.elim
  · simp only [abiCallSpec, abiCallPost, w2TailSpec]
    exact pure_sepConj_elim_left False.elim

/-- Fractional `dq` `mprog_load_ptsTo_dq` and `mprog_load_u{8,16,32,64}_dq` with
    `ro = []` and `rw = []`, plus `mprog_bupd_sub`, `mprog_exists_sub`, and `mprog_pull_pure`. -/
public theorem mprog_fractional_dq_and_sub_test (callees : CalleeEnv)
    (p8 p16 p32 p64 : BitVec 64) (dq : Dfrac)
    (v8 : BitVec 8) (v16 : BitVec 16) (v32 : BitVec 32) (v64 : BitVec 64) :
    MProgOk callees [] (fun _ => ⌜False⌝)
      (do
        let b8 ← MProg.load p8 .B8
        let b16 ← MProg.load p16 .H16
        let b32 ← MProg.load p32 .W32
        let b64 ← MProg.load p64 .X64
        MProg.ret [Val.i64 (BitVec.zeroExtend 64 (b8.headD 0#8) +
                            BitVec.zeroExtend 64 (Arm64.word16OfBytesLE b16 0) +
                            BitVec.zeroExtend 64 (Arm64.word32OfBytesLE b32 0) +
                            Arm64.word64OfBytesLE b64 0)])
      []
      ((∃ₛ tag : Nat, ⌜tag = 42⌝ ∗ ptsToU8 p8 dq v8) ∗
       ptsToU16 p16 dq v16 ∗ ptsToU32 p32 dq v32 ∗ ptsToU64 p64 dq v64)
      (fun rv _ =>
        ⌜rv = [Val.i64 (BitVec.zeroExtend 64 v8 + BitVec.zeroExtend 64 v16 +
                        BitVec.zeroExtend 64 v32 + v64)]⌝ ∗
        ptsToU8 p8 dq v8 ∗ ptsToU16 p16 dq v16 ∗ ptsToU32 p32 dq v32 ∗ ptsToU64 p64 dq v64)
      none := by
  refine mprog_exists_sub Entails.rfl fun tag => ?_
  refine mprog_pull_pure (Entails.of_eq (sepConj_assoc _ _ _)) fun _htag => ?_
  refine mprog_bupd_sub Entails.rfl (bupd_intro (ptsToU8 p8 dq v8)) ?_
  refine mprog_load_u8_dq (addr := p8) (dq := dq) (b := v8) (by sep_perm) ?_
  refine mprog_load_u16_dq (addr := p16) (dq := dq) (v := v16) (by sep_perm) ?_
  refine mprog_load_u32_dq (addr := p32) (dq := dq) (v := v32) (by sep_perm) ?_
  refine mprog_load_u64_dq (addr := p64) (dq := dq) (v := v64) (by sep_perm) ?_
  refine MProgOk.ret ?_
  simp only [List.headD, AtomSep.Pure.word16OfBytesLE_leBytes16,
    AtomSep.Pure.word32OfBytesLE_leBytes32, AtomSep.Pure.word64OfBytesLE_leBytes64,
    rwRegionsOwn, regionsOwn]
  exact Entails.trans (pure_sepConj_intro_left trivial (by sep_perm)) (bupd_intro _)

/-- Real AArch64 `str x0, [x8]; ret` (`x8` `sret` void mutator). -/
@[expose] public def sretStoreAtom : CodeAtom := {
  id := { unit := "w2", idx := 3 }, debugName := ".text.w2_sret_store"
  bytes := le32 0xf9000100#32 ++ le32 0xd65f03c0#32
  relocs := []
}

private def sretStoreCFG : FnMachCFG := {
  entry := 0, symSigs := []
  blocks := [{
    startOff := 0
    insts := [{ inst := .str .X64 (.gpr 0#5) (.Offset (.gpr 8#5) 0#64) }]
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
    ops := [.store .X64 1 0]
    term := .ret []
  }]
}

private theorem sretStore_decompiled :
    checkFnDecompiled sretStoreAtom sretStoreCFG sretStoreHints sretStoreIR = true := by
  decide +kernel

/-- End-to-end `liftFnAtom_state_sret_void_rel_sound` on a real AArch64 `sret` atom. -/
public theorem liftFnAtom_state_sret_void_rel_test (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded sretStoreAtom pl) :
    AbiCallOk onExit (pl.atomAddr sretStoreAtom.id) ctx
      (stateVoidRelAbiSpec 0 (fun _ => True) (fun _ => [])
        (fun rb => [RWRegion.uninit rb.x8 8])
        (fun rb rw' => ∃ v, v = rb.x0 ∧ rw' = [RWRegion.init rb.x8 (Arm64.leBytes64 v)])) := by
  refine liftFnAtom_state_sret_void_rel_sound
    sretStoreAtom sretStoreCFG sretStoreHints sretStoreIR 1
    (fun _ => True) (fun _ => [])
    (fun rb => [RWRegion.uninit rb.x8 8])
    (fun rb rw' => ∃ v, v = rb.x0 ∧ rw' = [RWRegion.init rb.x8 (Arm64.leBytes64 v)])
    (fun _ => 4)
    hctx sretStore_decompiled (by decide) rfl rfl rfl {} ?_
  intro rb _
  refine ⟨[RWRegion.init rb.x8 (Arm64.leBytes64 rb.x0)], ?_, ⟨rb.x0, rfl, rfl⟩⟩
  simp [evalStateFuel, sretStoreIR, evalStateOps, readCallArgValsSret, readCallArgVals,
    encodeStoreVal, writeRWRegions, RWRegion.uninit, RWRegion.init, writeOptSlice,
    Arm64.leBytes64, Val.as64, MachineRegs.readReg64, MachineRegs.readGpr]

end MonadicAndStateBridgeTests

-- Strict 3-axiom pins on headline regression theorems.
/--
info: 'VDec.Testing.Wave2Infra.ir_call_chain_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ir_call_chain_test

/--
info: 'VDec.Testing.Wave2Infra.ir_open_inv_wpOps_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ir_open_inv_wpOps_test

/--
info: 'VDec.Testing.Wave2Infra.vdec_lift_ir_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms vdec_lift_ir_test

/--
info: 'VDec.Testing.Wave2Infra.alloca_mod16_off4_orr1_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms alloca_mod16_off4_orr1_test

/--
info: 'VDec.Testing.Wave2Infra.mprog_fractional_dq_and_sub_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms mprog_fractional_dq_and_sub_test

/--
info: 'VDec.Testing.Wave2Infra.liftFnAtom_state_sret_void_rel_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftFnAtom_state_sret_void_rel_test

end VDec.Testing.Wave2Infra
